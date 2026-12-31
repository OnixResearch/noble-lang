//! Verus-verified `#![no_std]` Standalone Witness Checker Verification Core for `.npkg` v1/v2,
//! `.npkg` v3 Dispatch/Policy Gates, and Option B Export Policy Gates (`noble-pcc-elf-core`).
//!
//! Shifts `noble-witness-check`'s core decision rules, strict JSON field extractors, admission-
//! policy AST bytecode parser, CLI flag allowlist parser, canonical symbol-receipt-bundle BLAKE3
//! hashing, and triple-kernel quorum policies left into Verus SMT proofs:
//! - `.npkg` section alignment, metadata JSON verification, LMS pubkey JSON extraction, single-ELF
//!   flags, slice symbol span bounds & raw-payload zero-gap coverage, approval identity binding,
//!   canonical symbol-receipt-bundle BLAKE3 hashing & keyless bundle validation, and auth/replay
//!   policy admission ([`verify_witness_npkg_policy`] -> [`VerifiedWitnessNpkgPolicy`]).
//! - `.npkg` v3 standalone verifier dispatch prechecks, non-dev-key LMS custody, approval sig JSON
//!   extraction, full `#![no_std]` admission-policy & iterative AST bytecode parser, safe `NLD1`
//!   path-component validation, and pinned-spec / host-ISA / base-closure / `con-ron` quorum rules
//!   ([`verify_witness_npkg_v3_gate`] -> [`VerifiedWitnessNpkgV3Gate`]).
//! - Option B standalone CLI flag parser, prechecks, LMS manifest identity & base-closure binding,
//!   artifact byte-definition reference binding, target-theorem AST parity, and triple-kernel
//!   8 MiB `nanoda_bin` + `leanchecker-paranoid` quorum validation
//!   ([`verify_witness_option_b_gate`] -> [`VerifiedWitnessOptionBGate`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or `#[cfg_attr(verus_keep_ghost, verus_verify)]`
//! — zero `assume`/`admit`/`external_body`, zero `unsafe`, zero `#[allow]`, zero `..` wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{parse_elf64_header, read_u32_le, ELF64_PHENTSIZE, PF_X, PT_GNU_STACK};
use crate::npkg_header_core::NPKG_MAGIC_V3;
use crate::tcb_parsers::npkg_v3_parse_core::{
    reject_legacy_v1_v2_npkg, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use crate::tcb_parsers::option_b_dag_core::ByteListLayout;
use crate::tcb_parsers::strict_json_core::{
    parse_strict_u64_decimal, scan_json_int_token, scan_json_string_end, skip_json_ws,
    validate_strict_json_document, StrictJsonCoreError, STRICT_JSON_MAX_DEPTH,
};
use crate::tcb_parsers::witness_backstop_core::{is_valid_lowercase_hex64, slices_equal};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::witness_backstop_core::{spec_bytes_eq, spec_is_lowercase_hex64};
use crate::text_early_cutoff::Blake3HasherNoStd;

/// Canonical `.npkg` section alignment in bytes (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_SECTION_ALIGN: u64 = 8u64;

/// Canonical `.npkg` fixed header size in bytes (`512`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_NPKG_HEADER_SIZE: u64 = 512u64;

/// Maximum permitted exported symbols in a single `.npkg` container (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_NPKG_MAX_SYMBOLS: u64 = 4096u64;

/// `.npkg` header flag bit: container carries an executable `.text` section (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FLAG_HAS_EXEC_TEXT: u32 = 1u32 << 0;

/// `.npkg` header flag bit: container carries an embedded witness section (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FLAG_HAS_WITNESS: u32 = 1u32 << 1;

/// `.npkg` header flag bit: container carries an embedded approval section (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FLAG_HAS_APPROVAL: u32 = 1u32 << 2;

/// `.npkg` header flag bit: container payload is a static ELF64 `ET_EXEC` (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FLAG_ELF_EXEC: u32 = 1u32 << 3;

/// `.npkg` header flag bit: container payload is a dynamic ELF64 `ET_DYN` `.so` (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FLAG_ELF_DYN: u32 = 1u32 << 4;

/// `.npkg` v1/v2 known header flags mask (`0x3f`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const KNOWN_FLAGS_MASK: u32 = 0x3fu32;

/// Mandatory strict 8 MiB `nanoda_bin` stack size for release triple-kernel replay (`8_388_608`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608u64;

/// Default independent-kernel replay timeout in milliseconds (`600_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_DEFAULT_OPTB_TIMEOUT_MS: u64 = 600_000u64;

/// Maximum base NDJSON size accepted by standalone `.npkg` v3 verification (`64 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BASE_NDJSON_BYTES: u64 = 64u64 * 1024u64 * 1024u64;

/// Maximum JSON AST nesting depth for `.npkg` v3 admission-policy expected statements (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_MAX_V3_AST_DEPTH: usize = 128usize;

/// Auth-mode discriminant: LMS public-key authentication (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_AUTH_KIND_LMS_PUBKEY: u8 = 1u8;

/// Auth-mode discriminant: keyless pinned-spec zero-key authentication (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY: u8 = 2u8;

/// Auth-mode discriminant: combined LMS public-key + pinned-spec authentication (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC: u8 = 3u8;

/// `.npkg` v3 auth verdict discriminant: LMS or HSS signature verified (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AUTH_VERDICT_LMS_OR_HSS: u8 = 1u8;

/// `.npkg` v3 auth verdict discriminant: unauthenticated or keyless BLAKE3 pin (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AUTH_VERDICT_UNAUTH_OR_KEYLESS_PIN: u8 = 2u8;

/// `.npkg` v3 auth verdict discriminant: other / unsupported (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AUTH_VERDICT_OTHER: u8 = 0u8;

/// `.npkg` v3 JSON AST node tag: `const` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_CONST: u8 = 1u8;

/// `.npkg` v3 JSON AST node tag: `nat` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_NAT: u8 = 2u8;

/// `.npkg` v3 JSON AST node tag: `str` (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_STR: u8 = 3u8;

/// `.npkg` v3 JSON AST node tag: `bvar` (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_BVAR: u8 = 4u8;

/// `.npkg` v3 JSON AST node tag: `sort` (`5`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_SORT: u8 = 5u8;

/// `.npkg` v3 JSON AST node tag: `app` (`6`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_APP: u8 = 6u8;

/// `.npkg` v3 JSON AST node tag: `lam` (`7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_LAM: u8 = 7u8;

/// `.npkg` v3 JSON AST node tag: `forall` (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_AST_TAG_FORALL: u8 = 8u8;

/// Canonical `.npkg` standalone witness output schema.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_WITNESS_SCHEMA: &'static str = "noble-witness-check-npkg/v1";

/// Canonical status for authenticated but statically unreplayed `.npkg` packages.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_STATIC_UNREPLAYED_STATUS: &'static str = "authenticated_unreplayed";

/// Canonical auth mode string: LMS public key only.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_AUTH_MODE_LMS_PUBKEY: &'static str = "lms_pubkey";

/// Canonical auth mode string: pinned spec ID zero-key mode.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY: &'static str = "pinned_spec_id_zero_key";

/// Canonical auth mode string: combined LMS public key + pinned spec ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC: &'static str = "lms_pubkey+pinned_spec_id";

/// Canonical symbol receipt bundle schema string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &'static str = "noble-symbol-receipt-bundle/v1";

/// Canonical symbol receipt bundle digest domain prefix.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &'static str =
    "noble-symbol-receipt-bundle-digest/v1";

/// Canonical `.npkg` v3 standalone witness output schema.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_WITNESS_SCHEMA: &'static str = "noble-witness-check-npkg-v3/v1";

/// Canonical `.npkg` v3 spec-verified status string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_SPEC_VERIFIED_STATUS: &'static str = "spec_verified";

/// Canonical `.npkg` v3 statement-bound-only unadmitted status string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_REPLAYED_STATEMENT_ONLY_STATUS: &'static str =
    "replayed_statement_bound_unadmitted";

/// Canonical `.npkg` v3 unbound unadmitted status string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_REPLAYED_UNBOUND_STATUS: &'static str = "replayed_unbound_unadmitted";

/// Canonical `.npkg` v3 admission-policy JSON schema string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ADMISSION_POLICY_SCHEMA: &'static str = "noble-npkg-v3-admission-policy/v1";

/// Canonical `.npkg` v3 base-closure mismatch error code string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_BASE_CLOSURE_MISMATCH: &'static str = "E_NPKG_V3_BASE_CLOSURE_MISMATCH";

/// Canonical Option B live-replayed statement status string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_OPTB_STATEMENT_REPLAYED_STATUS: &'static str = "statement_replayed";

/// Canonical Option B offline format-validated status string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_OPTB_OFFLINE_STATUS: &'static str = "format_validated_unreplayed";

/// Canonical Option B triple-kernel live-replayed verification mode string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_OPTB_LIVE_MODE: &'static str = "triple_kernel_live_replayed";

/// Canonical Option B unreplayed export-DAG verification mode string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_OPTB_UNREPLAYED_MODE: &'static str = "export_dag_checked_unreplayed";

/// Canonical byte array for [`SYMBOL_RECEIPT_BUNDLE_SCHEMA`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_BUNDLE_SCHEMA_BYTES: [u8; 30] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8,
    0x2du8, 0x72u8, 0x65u8, 0x63u8, 0x65u8, 0x69u8, 0x70u8, 0x74u8, 0x2du8, 0x62u8, 0x75u8, 0x6eu8,
    0x64u8, 0x6cu8, 0x65u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Canonical byte array for [`SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_BUNDLE_DOMAIN_BYTES: [u8; 37] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8,
    0x2du8, 0x72u8, 0x65u8, 0x63u8, 0x65u8, 0x69u8, 0x70u8, 0x74u8, 0x2du8, 0x62u8, 0x75u8, 0x6eu8,
    0x64u8, 0x6cu8, 0x65u8, 0x2du8, 0x64u8, 0x69u8, 0x67u8, 0x65u8, 0x73u8, 0x74u8, 0x2fu8, 0x76u8,
    0x31u8,
];

/// Canonical byte array for keyless bundle signature kind (`"none"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_SIG_KIND_NONE_BYTES: [u8; 4] = [0x6eu8, 0x6fu8, 0x6eu8, 0x65u8];

/// Canonical byte array for [`NPKG_V3_ADMISSION_POLICY_SCHEMA`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_V3_POLICY_SCHEMA_BYTES: [u8; 33] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6eu8, 0x70u8, 0x6bu8, 0x67u8, 0x2du8, 0x76u8,
    0x33u8, 0x2du8, 0x61u8, 0x64u8, 0x6du8, 0x69u8, 0x73u8, 0x73u8, 0x69u8, 0x6fu8, 0x6eu8, 0x2du8,
    0x70u8, 0x6fu8, 0x6cu8, 0x69u8, 0x63u8, 0x79u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Canonical byte array for strict release triple-kernel trust model.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_RELEASE_TRUST_MODEL_BYTES: [u8; 57] = [
    0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x34u8, 0x2eu8, 0x33u8, 0x35u8, 0x2bu8, 0x6eu8, 0x61u8, 0x6eu8,
    0x6fu8, 0x64u8, 0x61u8, 0x2du8, 0x38u8, 0x4du8, 0x42u8, 0x2bu8, 0x63u8, 0x6fu8, 0x6eu8, 0x2du8,
    0x72u8, 0x6fu8, 0x6eu8, 0x2du8, 0x76u8, 0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8, 0x64u8,
    0x2bu8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x63u8, 0x68u8, 0x65u8, 0x63u8, 0x6bu8, 0x65u8, 0x72u8,
    0x2du8, 0x70u8, 0x61u8, 0x72u8, 0x61u8, 0x6eu8, 0x6fu8, 0x69u8, 0x64u8,
];

/// Closed fail-closed error enum for standalone witness verification (`npkg.rs`, `npkg_v3.rs`,
/// `option_b.rs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreWitnessVerifyError {
    UnalignedSection,
    UnsupportedElfKind,
    ExecTextMismatch,
    IsaSliceNotFound,
    TargetIsaRequired,
    UnknownIsa,
    SymtabMismatch,
    BadSymbol,
    TooManySymbols,
    UnverifiedExecBytes,
    IdentityMismatch,
    ArtifactHashMismatch,
    LiveReplayRequired,
    AuthRequired,
    DuplicateJsonKey,
    InvalidMetadata,
    MetadataIdMismatch,
    InvalidPubkeyJson,
    ApprovalInvalid,
    ApprovalMissing,
    Usage,
    SymbolReceiptSchema,
    SymbolReceiptMissing,
    SymbolReceiptSigUnsupported,
    SymbolReceiptTampered,
    SymbolReceiptParse,
    SymbolReceiptUnverified,
    SymbolReceiptMismatch,
    PinnedStmtMissing,
    PinnedStmtMismatch,
    ForbiddenAxiom,
    PinnedPolicyMismatch,
    DevKeyForbidden,
    InvalidPathComponent,
    PolicyInvalid,
    PolicyBufferTooSmall,
    BaseClosureMismatch,
    ConRonRejected,
    InvalidHex,
    OptbManifestMismatch,
    OptbBindingMismatch,
    OptbExportInvalid,
    OptbArtifactDefUnreferenced,
    OptbMissingArtifactByteDef,
    OptbReplayPolicy,
    OptbSpecVerificationRequired,
    ElfHeaderInvalid,
    ElfExecStackForbidden,
    WitnessInvalid,
    SymbolReceiptDuplicate,
    DuplicateSymbol,
    LegacyUnreplayedRetired,
    UnreplayedForbiddenByDefault,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreWitnessVerifyError {
    /// Maps every closed [`CoreWitnessVerifyError`] variant to its exact canonical
    /// `noble-witness-check` denial code string.
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == CoreWitnessVerifyError::LiveReplayRequired
                    ==> res == "E_WITNESS_LIVE_REPLAY_REQUIRED",
                self == CoreWitnessVerifyError::DevKeyForbidden
                    ==> res == "E_RELEASE_DEV_KEY_FORBIDDEN",
                self == CoreWitnessVerifyError::BaseClosureMismatch
                    ==> res == "E_NPKG_V3_BASE_CLOSURE_MISMATCH",
                self == CoreWitnessVerifyError::OptbManifestMismatch
                    ==> res == "E_RELEASE_OPTB_MANIFEST_MISMATCH",
                self == CoreWitnessVerifyError::OptbReplayPolicy
                    ==> res == "E_OPTB_REPLAY_POLICY",
                self == CoreWitnessVerifyError::OptbSpecVerificationRequired
                    ==> res == "E_OPTB_SPEC_VERIFICATION_REQUIRED",
                self == CoreWitnessVerifyError::DuplicateJsonKey
                    ==> res == "E_WITNESS_DUPLICATE_JSON_KEY",
                self == CoreWitnessVerifyError::Usage ==> res == "E_USAGE",
        )
    )]
    pub const fn witness_error_code(self) -> &'static str {
        match self {
            CoreWitnessVerifyError::UnalignedSection => "E_NPKG_UNALIGNED_SECTION",
            CoreWitnessVerifyError::UnsupportedElfKind => "E_NPKG_UNSUPPORTED_ELF_KIND",
            CoreWitnessVerifyError::ExecTextMismatch => "E_NPKG_EXEC_TEXT_MISMATCH",
            CoreWitnessVerifyError::IsaSliceNotFound => "E_NPKG_ISA_SLICE_NOT_FOUND",
            CoreWitnessVerifyError::TargetIsaRequired => "E_NPKG_TARGET_ISA_REQUIRED",
            CoreWitnessVerifyError::UnknownIsa => "E_NPKG_UNKNOWN_ISA",
            CoreWitnessVerifyError::SymtabMismatch => "E_NPKG_SYMTAB_MISMATCH",
            CoreWitnessVerifyError::BadSymbol => "E_NPKG_BAD_SYMBOL",
            CoreWitnessVerifyError::TooManySymbols => "E_NPKG_TOO_MANY_SYMBOLS",
            CoreWitnessVerifyError::UnverifiedExecBytes => "E_WITNESS_UNVERIFIED_EXEC_BYTES",
            CoreWitnessVerifyError::IdentityMismatch => "E_NPKG_IDENTITY_MISMATCH",
            CoreWitnessVerifyError::ArtifactHashMismatch => "E_NPKG_ARTIFACT_HASH_MISMATCH",
            CoreWitnessVerifyError::LiveReplayRequired => "E_WITNESS_LIVE_REPLAY_REQUIRED",
            CoreWitnessVerifyError::AuthRequired => "E_NPKG_AUTH_REQUIRED",
            CoreWitnessVerifyError::DuplicateJsonKey => "E_WITNESS_DUPLICATE_JSON_KEY",
            CoreWitnessVerifyError::InvalidMetadata => "E_NPKG_INVALID_METADATA",
            CoreWitnessVerifyError::MetadataIdMismatch => "E_NPKG_METADATA_ID_MISMATCH",
            CoreWitnessVerifyError::InvalidPubkeyJson => "E_WITNESS_INVALID_PUBKEY_JSON",
            CoreWitnessVerifyError::ApprovalInvalid => "E_NPKG_APPROVAL_INVALID",
            CoreWitnessVerifyError::ApprovalMissing => "E_NPKG_APPROVAL_MISSING",
            CoreWitnessVerifyError::Usage => "E_USAGE",
            CoreWitnessVerifyError::SymbolReceiptSchema => "E_WITNESS_SYMBOL_RECEIPT_SCHEMA",
            CoreWitnessVerifyError::SymbolReceiptMissing => "E_WITNESS_SYMBOL_RECEIPT_MISSING",
            CoreWitnessVerifyError::SymbolReceiptSigUnsupported => {
                "E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED"
            }
            CoreWitnessVerifyError::SymbolReceiptTampered => "E_WITNESS_SYMBOL_RECEIPT_TAMPERED",
            CoreWitnessVerifyError::SymbolReceiptParse => "E_WITNESS_SYMBOL_RECEIPT_PARSE",
            CoreWitnessVerifyError::SymbolReceiptUnverified => {
                "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED"
            }
            CoreWitnessVerifyError::SymbolReceiptMismatch => "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
            CoreWitnessVerifyError::PinnedStmtMissing => "E_NPKG_PINNED_STMT_MISSING",
            CoreWitnessVerifyError::PinnedStmtMismatch => "E_NPKG_PINNED_STMT_MISMATCH",
            CoreWitnessVerifyError::ForbiddenAxiom => "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
            CoreWitnessVerifyError::PinnedPolicyMismatch => "E_NPKG_PINNED_SPEC_MISMATCH",
            CoreWitnessVerifyError::DevKeyForbidden => "E_RELEASE_DEV_KEY_FORBIDDEN",
            CoreWitnessVerifyError::InvalidPathComponent => "E_WITNESS_INVALID_PATH_COMPONENT",
            CoreWitnessVerifyError::PolicyInvalid
            | CoreWitnessVerifyError::PolicyBufferTooSmall => "E_POLICY_INVALID",
            CoreWitnessVerifyError::BaseClosureMismatch => "E_NPKG_V3_BASE_CLOSURE_MISMATCH",
            CoreWitnessVerifyError::ConRonRejected => "E_CON_RON_BACKSTOP_REJECTED",
            CoreWitnessVerifyError::InvalidHex => "E_WITNESS_INVALID_HEX",
            CoreWitnessVerifyError::OptbManifestMismatch => "E_RELEASE_OPTB_MANIFEST_MISMATCH",
            CoreWitnessVerifyError::OptbBindingMismatch => "E_OPTB_BINDING_MISMATCH",
            CoreWitnessVerifyError::OptbExportInvalid => "E_OPTB_EXPORT_INVALID",
            CoreWitnessVerifyError::OptbArtifactDefUnreferenced => {
                "E_OPTB_ARTIFACT_DEF_UNREFERENCED"
            }
            CoreWitnessVerifyError::OptbMissingArtifactByteDef => {
                "E_OPTB_MISSING_ARTIFACT_BYTE_DEF"
            }
            CoreWitnessVerifyError::OptbReplayPolicy => "E_OPTB_REPLAY_POLICY",
            CoreWitnessVerifyError::OptbSpecVerificationRequired => {
                "E_OPTB_SPEC_VERIFICATION_REQUIRED"
            }
            CoreWitnessVerifyError::ElfHeaderInvalid => "E_WITNESS_ELF_HEADER",
            CoreWitnessVerifyError::ElfExecStackForbidden => "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN",
            CoreWitnessVerifyError::WitnessInvalid => "E_NPKG_WITNESS_INVALID",
            CoreWitnessVerifyError::SymbolReceiptDuplicate => "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE",
            CoreWitnessVerifyError::DuplicateSymbol => "E_NPKG_DUPLICATE_SYMBOL",
            CoreWitnessVerifyError::LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED,
            CoreWitnessVerifyError::UnreplayedForbiddenByDefault => {
                E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT
            }
        }
    }
}

/// Verified CLI argument parse output for `noble-witness-check verify-option-b-export`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptbCliParsed {
    pub req: [usize; 8],
    pub opt: [Option<usize>; 9],
    pub live_replay: bool,
    pub artifact_chunked: bool,
    pub require_spec_verified: bool,
    pub artifact_len: usize,
    pub timeout_ms: u64,
}

/// Post-order (RPN) bytecode operation emitted by [`parse_v3_admission_policy_json`] for
/// iterative stack-safe materialization of `OptionBNoStdExprAst`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V3AstOp {
    Const(usize, usize),
    Nat(usize, usize),
    Str(usize, usize),
    BVar(u64),
    Sort(u64),
    App,
    Lam,
    Forall,
}

/// Parsed keyless symbol-receipt entry returned by [`parse_keyless_bundle_json`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreKeylessSymEntry {
    pub name: (usize, usize),
    pub spec_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_b3: [u8; 32],
    pub stmt_b3: [u8; 32],
    pub claim_id: [u8; 32],
    pub receipt_b3: (usize, usize),
    pub receipt_json: (usize, usize),
    pub raw_fields: [(usize, usize); 8],
    pub ind: bool,
    pub sig_empty: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreKeylessSymEntry {
    /// Returns a zeroed placeholder slot for caller-owned `#![no_std]` output buffers.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            name: (0usize, 0usize),
            spec_id: [0u8; 32],
            abi_id: [0u8; 32],
            artifact_b3: [0u8; 32],
            stmt_b3: [0u8; 32],
            claim_id: [0u8; 32],
            receipt_b3: (0usize, 0usize),
            receipt_json: (0usize, 0usize),
            raw_fields: [(0usize, 0usize); 8],
            ind: false,
            sig_empty: true,
        }
    }
}

/// Summary returned by [`parse_keyless_bundle_json`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreParsedKeylessBundle {
    pub bundle_digest: [u8; 32],
    pub sym_count: usize,
}

/// Parsed symbol entry spans from a `noble-npkg-v3-admission-policy/v1` JSON document.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V3PolicySymEntry {
    pub isa: (usize, usize),
    pub symbol: (usize, usize),
    pub stmt_ops: Option<(usize, usize)>,
    pub spec_id: Option<[u8; 32]>,
    pub code_def: Option<(usize, usize)>,
    pub code_layout: Option<ByteListLayout>,
    pub meaning_closure: Option<[u8; 32]>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl V3PolicySymEntry {
    /// Returns a zeroed placeholder slot for caller-owned `#![no_std]` output buffers.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            isa: (0usize, 0usize),
            symbol: (0usize, 0usize),
            stmt_ops: None,
            spec_id: None,
            code_def: None,
            code_layout: None,
            meaning_closure: None,
        }
    }
}

/// Parsed `certified_bound` section from a `noble-npkg-v3-admission-policy/v1` JSON document.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V3PolicyBoundEntry {
    pub model: &'static str,
    pub steps_const: u64,
    pub theorem_ref: (usize, usize),
    pub exec_fn: (usize, usize),
    pub peak_stack_fn: (usize, usize),
}

/// Summary returned by [`parse_v3_admission_policy_json`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V3PolicyParsed {
    pub sym_count: usize,
    pub op_count: usize,
    pub bound: Option<V3PolicyBoundEntry>,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_witness_npkg_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy;
/// let _forged = VerifiedWitnessNpkgPolicy {
///     auth_mode_code: 1,
///     live_replay_required: false,
///     symbol_count: 1,
///     exec_text_len: 64,
///     uncovered_text_bytes: 0,
///     static_unreplayed: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy;
/// fn leak(w: VerifiedWitnessNpkgPolicy) -> bool {
///     let VerifiedWitnessNpkgPolicy {
///         auth_mode_code: _,
///         live_replay_required: _,
///         symbol_count: _,
///         exec_text_len: _,
///         uncovered_text_bytes: _,
///         static_unreplayed,
///     } = w;
///     static_unreplayed
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWitnessNpkgPolicy {
    auth_mode_code: u8,
    live_replay_required: bool,
    symbol_count: u64,
    exec_text_len: u64,
    uncovered_text_bytes: u64,
    static_unreplayed: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWitnessNpkgPolicy {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_policy_auth_mode_code(*self))
    )]
    pub const fn auth_mode_code(&self) -> u8 {
        self.auth_mode_code
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_policy_live_replay_required(*self))
    )]
    pub const fn live_replay_required(&self) -> bool {
        self.live_replay_required
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_policy_symbol_count(*self))
    )]
    pub const fn symbol_count(&self) -> u64 {
        self.symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_policy_exec_text_len(*self))
    )]
    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_policy_uncovered_text_bytes(*self))
    )]
    pub const fn uncovered_text_bytes(&self) -> u64 {
        self.uncovered_text_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_policy_static_unreplayed(*self))
    )]
    pub const fn static_unreplayed(&self) -> bool {
        self.static_unreplayed
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                (spec_npkg_policy_auth_mode_code(*self) == NPKG_AUTH_KIND_LMS_PUBKEY
                    ==> res == NPKG_AUTH_MODE_LMS_PUBKEY)
                && (spec_npkg_policy_auth_mode_code(*self) == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
                    ==> res == NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY)
                && (spec_npkg_policy_auth_mode_code(*self) == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
                    ==> res == NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC),
        )
    )]
    pub const fn auth_mode_str(&self) -> &'static str {
        auth_mode_code_to_str(self.auth_mode_code)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == NPKG_STATIC_UNREPLAYED_STATUS)
    )]
    pub const fn status_str(&self) -> &'static str {
        NPKG_STATIC_UNREPLAYED_STATUS
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_witness_npkg_v3_gate`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate;
/// let _forged = VerifiedWitnessNpkgV3Gate {
///     auth_mode_code: 1,
///     release_mode: true,
///     dev_key_rejected: true,
///     statement_bound: true,
///     code_bound: true,
///     independent_kernel_verified: true,
///     exported_symbol_count: 1,
///     verified_symbol_count: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate;
/// fn leak(w: VerifiedWitnessNpkgV3Gate) -> bool {
///     let VerifiedWitnessNpkgV3Gate {
///         auth_mode_code: _,
///         release_mode: _,
///         dev_key_rejected,
///         statement_bound: _,
///         code_bound: _,
///         independent_kernel_verified: _,
///         exported_symbol_count: _,
///         verified_symbol_count: _,
///     } = w;
///     dev_key_rejected
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWitnessNpkgV3Gate {
    auth_mode_code: u8,
    release_mode: bool,
    dev_key_rejected: bool,
    statement_bound: bool,
    code_bound: bool,
    independent_kernel_verified: bool,
    exported_symbol_count: u64,
    verified_symbol_count: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWitnessNpkgV3Gate {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_auth_mode_code(*self))
    )]
    pub const fn auth_mode_code(&self) -> u8 {
        self.auth_mode_code
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_release_mode(*self))
    )]
    pub const fn release_mode(&self) -> bool {
        self.release_mode
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_dev_key_rejected(*self))
    )]
    pub const fn dev_key_rejected(&self) -> bool {
        self.dev_key_rejected
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_statement_bound(*self))
    )]
    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_code_bound(*self))
    )]
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_independent_kernel_verified(*self))
    )]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_exported_symbol_count(*self))
    )]
    pub const fn exported_symbol_count(&self) -> u64 {
        self.exported_symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_v3_gate_verified_symbol_count(*self))
    )]
    pub const fn verified_symbol_count(&self) -> u64 {
        self.verified_symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                (spec_v3_gate_auth_mode_code(*self) == NPKG_AUTH_KIND_LMS_PUBKEY
                    ==> res == NPKG_AUTH_MODE_LMS_PUBKEY)
                && (spec_v3_gate_auth_mode_code(*self) == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
                    ==> res == NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY)
                && (spec_v3_gate_auth_mode_code(*self) == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
                    ==> res == NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC),
        )
    )]
    pub const fn auth_mode_str(&self) -> &'static str {
        auth_mode_code_to_str(self.auth_mode_code)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res == (spec_v3_gate_statement_bound(*self) && spec_v3_gate_code_bound(*self)),
        )
    )]
    pub const fn spec_verified(&self) -> bool {
        self.statement_bound && self.code_bound
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_witness_option_b_gate`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate;
/// let _forged = VerifiedWitnessOptionBGate {
///     manifest_ids_matched: true,
///     base_closure_matched: true,
///     theorem_ast_matched: true,
///     artifact_def_bound: true,
///     live_replayed: true,
///     triple_kernel_quorum: true,
///     nanoda_stack_size_bytes: 8_388_608,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate;
/// fn leak(w: VerifiedWitnessOptionBGate) -> bool {
///     let VerifiedWitnessOptionBGate {
///         manifest_ids_matched: _,
///         base_closure_matched: _,
///         theorem_ast_matched: _,
///         artifact_def_bound: _,
///         live_replayed: _,
///         triple_kernel_quorum,
///         nanoda_stack_size_bytes: _,
///     } = w;
///     triple_kernel_quorum
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWitnessOptionBGate {
    manifest_ids_matched: bool,
    base_closure_matched: bool,
    theorem_ast_matched: bool,
    artifact_def_bound: bool,
    live_replayed: bool,
    triple_kernel_quorum: bool,
    nanoda_stack_size_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWitnessOptionBGate {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_manifest_ids_matched(*self))
    )]
    pub const fn manifest_ids_matched(&self) -> bool {
        self.manifest_ids_matched
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_base_closure_matched(*self))
    )]
    pub const fn base_closure_matched(&self) -> bool {
        self.base_closure_matched
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_theorem_ast_matched(*self))
    )]
    pub const fn theorem_ast_matched(&self) -> bool {
        self.theorem_ast_matched
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_artifact_def_bound(*self))
    )]
    pub const fn artifact_def_bound(&self) -> bool {
        self.artifact_def_bound
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_live_replayed(*self))
    )]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_triple_kernel_quorum(*self))
    )]
    pub const fn triple_kernel_quorum(&self) -> bool {
        self.triple_kernel_quorum
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_optb_gate_nanoda_stack_size_bytes(*self))
    )]
    pub const fn nanoda_stack_size_bytes(&self) -> u64 {
        self.nanoda_stack_size_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                (spec_optb_gate_live_replayed(*self)
                    ==> res == WITNESS_OPTB_STATEMENT_REPLAYED_STATUS)
                && (!spec_optb_gate_live_replayed(*self) ==> res == WITNESS_OPTB_OFFLINE_STATUS),
        )
    )]
    pub const fn status_str(&self) -> &'static str {
        if self.live_replayed {
            WITNESS_OPTB_STATEMENT_REPLAYED_STATUS
        } else {
            WITNESS_OPTB_OFFLINE_STATUS
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                (spec_optb_gate_live_replayed(*self) ==> res == WITNESS_OPTB_LIVE_MODE)
                && (!spec_optb_gate_live_replayed(*self) ==> res == WITNESS_OPTB_UNREPLAYED_MODE),
        )
    )]
    pub const fn verification_mode_str(&self) -> &'static str {
        if self.live_replayed {
            WITNESS_OPTB_LIVE_MODE
        } else {
            WITNESS_OPTB_UNREPLAYED_MODE
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_npkg_policy_auth_mode_code(w: VerifiedWitnessNpkgPolicy) -> u8 {
    w.auth_mode_code
}

pub closed spec fn spec_npkg_policy_live_replay_required(w: VerifiedWitnessNpkgPolicy) -> bool {
    w.live_replay_required
}

pub closed spec fn spec_npkg_policy_symbol_count(w: VerifiedWitnessNpkgPolicy) -> u64 {
    w.symbol_count
}

pub closed spec fn spec_npkg_policy_exec_text_len(w: VerifiedWitnessNpkgPolicy) -> u64 {
    w.exec_text_len
}

pub closed spec fn spec_npkg_policy_uncovered_text_bytes(w: VerifiedWitnessNpkgPolicy) -> u64 {
    w.uncovered_text_bytes
}

pub closed spec fn spec_npkg_policy_static_unreplayed(w: VerifiedWitnessNpkgPolicy) -> bool {
    w.static_unreplayed
}

pub closed spec fn spec_v3_gate_auth_mode_code(w: VerifiedWitnessNpkgV3Gate) -> u8 {
    w.auth_mode_code
}

pub closed spec fn spec_v3_gate_release_mode(w: VerifiedWitnessNpkgV3Gate) -> bool {
    w.release_mode
}

pub closed spec fn spec_v3_gate_dev_key_rejected(w: VerifiedWitnessNpkgV3Gate) -> bool {
    w.dev_key_rejected
}

pub closed spec fn spec_v3_gate_statement_bound(w: VerifiedWitnessNpkgV3Gate) -> bool {
    w.statement_bound
}

pub closed spec fn spec_v3_gate_code_bound(w: VerifiedWitnessNpkgV3Gate) -> bool {
    w.code_bound
}

pub closed spec fn spec_v3_gate_independent_kernel_verified(w: VerifiedWitnessNpkgV3Gate) -> bool {
    w.independent_kernel_verified
}

pub closed spec fn spec_v3_gate_exported_symbol_count(w: VerifiedWitnessNpkgV3Gate) -> u64 {
    w.exported_symbol_count
}

pub closed spec fn spec_v3_gate_verified_symbol_count(w: VerifiedWitnessNpkgV3Gate) -> u64 {
    w.verified_symbol_count
}

pub closed spec fn spec_optb_gate_manifest_ids_matched(w: VerifiedWitnessOptionBGate) -> bool {
    w.manifest_ids_matched
}

pub closed spec fn spec_optb_gate_base_closure_matched(w: VerifiedWitnessOptionBGate) -> bool {
    w.base_closure_matched
}

pub closed spec fn spec_optb_gate_theorem_ast_matched(w: VerifiedWitnessOptionBGate) -> bool {
    w.theorem_ast_matched
}

pub closed spec fn spec_optb_gate_artifact_def_bound(w: VerifiedWitnessOptionBGate) -> bool {
    w.artifact_def_bound
}

pub closed spec fn spec_optb_gate_live_replayed(w: VerifiedWitnessOptionBGate) -> bool {
    w.live_replayed
}

pub closed spec fn spec_optb_gate_triple_kernel_quorum(w: VerifiedWitnessOptionBGate) -> bool {
    w.triple_kernel_quorum
}

pub closed spec fn spec_optb_gate_nanoda_stack_size_bytes(w: VerifiedWitnessOptionBGate) -> u64 {
    w.nanoda_stack_size_bytes
}

/// Pure spec predicate for a valid `.npkg` auth-mode discriminant (`1`, `2`, or `3`).
pub open spec fn spec_valid_auth_mode_code(code: u8) -> bool {
    code == NPKG_AUTH_KIND_LMS_PUBKEY
        || code == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
        || code == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
}

/// Pure spec predicate for a valid safe `NLD1` path-component byte.
pub open spec fn spec_is_safe_path_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x41u8 <= b && b <= 0x5Au8)
        || (0x61u8 <= b && b <= 0x7Au8)
        || b == 0x2Eu8
        || b == 0x5Fu8
        || b == 0x2Du8
}

/// Pure spec predicate for a safe `NLD1` path component (non-empty, no `.`/`..` traversal,
/// strictly ASCII `[A-Za-z0-9._-]`).
pub open spec fn spec_safe_nld1_path_component(bytes: Seq<u8>) -> bool {
    bytes.len() >= 1
        && !(bytes.len() == 1 && bytes[0] == 0x2Eu8)
        && (forall|i: int| 0 <= i < bytes.len() ==> spec_is_safe_path_byte(#[trigger] bytes[i]))
        && (forall|i: int|
            0 <= i && i + 1 < bytes.len()
                ==> !(#[trigger] bytes[i] == 0x2Eu8 && bytes[i + 1] == 0x2Eu8))
}

/// Pure spec predicate for `.npkg` static witness policy validity.
pub open spec fn spec_witness_npkg_policy_valid(
    auth_mode_code: u8,
    live_replay_required: bool,
    approval_bound: bool,
    pinned_policy_ok: bool,
    has_witness_bundle: bool,
    bundle_complete_and_verified: bool,
    symbol_count: u64,
    exec_text_len: u64,
    uncovered_text_bytes: u64,
) -> bool {
    spec_valid_auth_mode_code(auth_mode_code)
        && !live_replay_required
        && symbol_count >= 1u64
        && symbol_count <= WITNESS_NPKG_MAX_SYMBOLS
        && uncovered_text_bytes <= exec_text_len
        && (auth_mode_code == NPKG_AUTH_KIND_LMS_PUBKEY ==> approval_bound)
        && (auth_mode_code == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
            ==> pinned_policy_ok && (!has_witness_bundle || bundle_complete_and_verified))
        && (auth_mode_code == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
            ==> approval_bound && pinned_policy_ok)
}

/// Pure spec predicate for `.npkg` v3 standalone gate validity.
pub open spec fn spec_witness_npkg_v3_gate_valid(
    release_mode: bool,
    has_pubkey: bool,
    is_dev_key: bool,
    target_isa_present: bool,
    target_isa_valid: bool,
    has_pinned_spec: bool,
    is_fat_multi_isa: bool,
    base_closure_pin_present: bool,
    base_closure_pin_matched: bool,
    exported_symbol_count: u64,
    auth_verdict_kind: u8,
    require_con_ron: bool,
    con_ron_passed: bool,
) -> bool {
    !(release_mode && has_pubkey && is_dev_key)
        && (!target_isa_present || target_isa_valid)
        && (target_isa_present || !(has_pinned_spec && is_fat_multi_isa))
        && (!base_closure_pin_present || base_closure_pin_matched)
        && exported_symbol_count >= 1u64
        && exported_symbol_count <= WITNESS_NPKG_MAX_SYMBOLS
        && (!require_con_ron || con_ron_passed)
        && (auth_verdict_kind == V3_AUTH_VERDICT_LMS_OR_HSS
            || (auth_verdict_kind == V3_AUTH_VERDICT_UNAUTH_OR_KEYLESS_PIN && has_pinned_spec))
}

/// Pure spec predicate for Option B standalone witness gate validity.
pub open spec fn spec_witness_option_b_gate_valid(
    manifest_ids_matched: bool,
    base_closure_matched: bool,
    theorem_ast_matched: bool,
    artifact_def_referenced: bool,
    artifact_def_matched: bool,
    live_replayed: bool,
    trust_model_bytes: Seq<u8>,
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_passed: bool,
    require_spec_verified: bool,
) -> bool {
    manifest_ids_matched
        && base_closure_matched
        && theorem_ast_matched
        && artifact_def_referenced
        && artifact_def_matched
        && (!live_replayed
            || (spec_bytes_eq(trust_model_bytes, WITNESS_RELEASE_TRUST_MODEL_BYTES@)
                && nanoda_stack_size_bytes == WITNESS_RELEASE_NANODA_STACK_BYTES
                && leanchecker_paranoid_passed))
        && !require_spec_verified
}

/// Universal refutation: static `.npkg` policy rejects live-replay demands, invalid auth modes,
/// empty/oversized symbol tables, uncovered-byte overflow, or missing approval/pin bindings.
pub proof fn lemma_npkg_policy_violations_rejected(
    auth_mode_code: u8,
    live_replay_required: bool,
    approval_bound: bool,
    pinned_policy_ok: bool,
    has_witness_bundle: bool,
    bundle_complete_and_verified: bool,
    symbol_count: u64,
    exec_text_len: u64,
    uncovered_text_bytes: u64,
)
    requires
        !spec_valid_auth_mode_code(auth_mode_code)
            || live_replay_required
            || symbol_count == 0u64
            || symbol_count > WITNESS_NPKG_MAX_SYMBOLS
            || uncovered_text_bytes > exec_text_len
            || (auth_mode_code == NPKG_AUTH_KIND_LMS_PUBKEY && !approval_bound)
            || (auth_mode_code == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY && !pinned_policy_ok)
            || (auth_mode_code == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
                && (!approval_bound || !pinned_policy_ok)),
    ensures
        !spec_witness_npkg_policy_valid(
            auth_mode_code,
            live_replay_required,
            approval_bound,
            pinned_policy_ok,
            has_witness_bundle,
            bundle_complete_and_verified,
            symbol_count,
            exec_text_len,
            uncovered_text_bytes,
        ),
{
}

/// Universal refutation: `.npkg` v3 gate rejects production dev-keys, invalid/missing fat ISA,
/// base-closure mismatches, unauthenticated unpinned runs, or failed `con-ron` backstop.
pub proof fn lemma_npkg_v3_gate_violations_rejected(
    release_mode: bool,
    has_pubkey: bool,
    is_dev_key: bool,
    target_isa_present: bool,
    target_isa_valid: bool,
    has_pinned_spec: bool,
    is_fat_multi_isa: bool,
    base_closure_pin_present: bool,
    base_closure_pin_matched: bool,
    exported_symbol_count: u64,
    auth_verdict_kind: u8,
    require_con_ron: bool,
    con_ron_passed: bool,
)
    requires
        (release_mode && has_pubkey && is_dev_key)
            || (target_isa_present && !target_isa_valid)
            || (!target_isa_present && has_pinned_spec && is_fat_multi_isa)
            || (base_closure_pin_present && !base_closure_pin_matched)
            || exported_symbol_count == 0u64
            || exported_symbol_count > WITNESS_NPKG_MAX_SYMBOLS
            || (require_con_ron && !con_ron_passed)
            || (auth_verdict_kind != V3_AUTH_VERDICT_LMS_OR_HSS
                && !(auth_verdict_kind == V3_AUTH_VERDICT_UNAUTH_OR_KEYLESS_PIN
                    && has_pinned_spec)),
    ensures
        !spec_witness_npkg_v3_gate_valid(
            release_mode,
            has_pubkey,
            is_dev_key,
            target_isa_present,
            target_isa_valid,
            has_pinned_spec,
            is_fat_multi_isa,
            base_closure_pin_present,
            base_closure_pin_matched,
            exported_symbol_count,
            auth_verdict_kind,
            require_con_ron,
            con_ron_passed,
        ),
{
}

/// Universal refutation: Option B standalone gate rejects manifest/base/AST mismatches,
/// missing or unreferenced artifact byte-defs, weak triple-kernel quorum, or `require_spec_verified`.
pub proof fn lemma_option_b_gate_violations_rejected(
    manifest_ids_matched: bool,
    base_closure_matched: bool,
    theorem_ast_matched: bool,
    artifact_def_referenced: bool,
    artifact_def_matched: bool,
    live_replayed: bool,
    trust_model_bytes: Seq<u8>,
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_passed: bool,
    require_spec_verified: bool,
)
    requires
        !manifest_ids_matched
            || !base_closure_matched
            || !theorem_ast_matched
            || !artifact_def_referenced
            || !artifact_def_matched
            || (live_replayed
                && (!spec_bytes_eq(trust_model_bytes, WITNESS_RELEASE_TRUST_MODEL_BYTES@)
                    || nanoda_stack_size_bytes != WITNESS_RELEASE_NANODA_STACK_BYTES
                    || !leanchecker_paranoid_passed))
            || require_spec_verified,
    ensures
        !spec_witness_option_b_gate_valid(
            manifest_ids_matched,
            base_closure_matched,
            theorem_ast_matched,
            artifact_def_referenced,
            artifact_def_matched,
            live_replayed,
            trust_model_bytes,
            nanoda_stack_size_bytes,
            leanchecker_paranoid_passed,
            require_spec_verified,
        ),
{
}

/// Universal refutation: empty components, path separators (`/` or `\`), `.`, or `..` sequences
/// NEVER satisfy [`spec_safe_nld1_path_component`].
pub proof fn lemma_safe_nld1_path_traversal_rejected(bytes: Seq<u8>)
    requires
        bytes.len() == 0
            || (bytes.len() == 1 && bytes[0] == 0x2Eu8)
            || (exists|i: int|
                0 <= i < bytes.len() && (#[trigger] bytes[i] == 0x2Fu8 || bytes[i] == 0x5Cu8))
            || (exists|i: int|
                0 <= i && i + 1 < bytes.len()
                    && #[trigger] bytes[i] == 0x2Eu8
                    && bytes[i + 1] == 0x2Eu8),
    ensures
        !spec_safe_nld1_path_component(bytes),
{
}

} // verus!

/// Maps an internal auth-mode discriminant (`1..=3`) to its canonical auth-mode string.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (code == NPKG_AUTH_KIND_LMS_PUBKEY ==> res == NPKG_AUTH_MODE_LMS_PUBKEY)
            && (code == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
                ==> res == NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY)
            && (code == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
                ==> res == NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC),
    )
)]
pub const fn auth_mode_code_to_str(code: u8) -> &'static str {
    match code {
        NPKG_AUTH_KIND_LMS_PUBKEY => NPKG_AUTH_MODE_LMS_PUBKEY,
        NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY => NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
        _ => NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC,
    }
}

/// Encodes a `u64` into little-endian 8 bytes without relying on `std`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn u64_to_le_bytes_nostd(v: u64) -> [u8; 8] {
    [
        (v & 0xffu64) as u8,
        ((v >> 8u64) & 0xffu64) as u8,
        ((v >> 16u64) & 0xffu64) as u8,
        ((v >> 24u64) & 0xffu64) as u8,
        ((v >> 32u64) & 0xffu64) as u8,
        ((v >> 40u64) & 0xffu64) as u8,
        ((v >> 48u64) & 0xffu64) as u8,
        ((v >> 56u64) & 0xffu64) as u8,
    ]
}

/// Converts a 4-bit nibble (`0..16`) to its lowercase ASCII hex byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn lower_hex_nibble(n: u8) -> u8 {
    let lo = n % 16u8;
    if lo < 10u8 {
        0x30u8 + lo
    } else {
        0x61u8 + (lo - 10u8)
    }
}

/// Verus-verified check that a 64-byte ASCII slice equals the lowercase hex encoding of `digest`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res ==> ascii_hex@.len() == 64)
)]
pub fn bytes_eq_hex32(ascii_hex: &[u8], digest: &[u8; 32]) -> bool {
    if ascii_hex.len() != 64usize {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                ascii_hex@.len() == 64,
                0 <= i <= 32,
            decreases 32 - i,
        )
    )]
    while i < 32usize {
        let b = digest[i];
        let hi = lower_hex_nibble(b >> 4u8);
        let lo = lower_hex_nibble(b & 0x0fu8);
        if ascii_hex[i * 2usize] != hi || ascii_hex[i * 2usize + 1usize] != lo {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Verus-verified ASCII whitespace trimming returning `(trim_start, trim_end)` within `bytes[s..e]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            s <= e && e <= bytes@.len(),
        ensures
            s <= res.0 && res.0 <= res.1 && res.1 <= e,
    )
)]
pub fn trim_ascii_ws_span(bytes: &[u8], s: usize, e: usize) -> (usize, usize) {
    let mut lo: usize = s;
    let mut hi: usize = e;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= lo <= hi <= e <= bytes@.len(),
            decreases hi - lo,
        )
    )]
    while lo < hi {
        let b = bytes[lo];
        if b == 0x20u8 || b == 0x09u8 || b == 0x0Au8 || b == 0x0Du8 {
            lo = lo + 1;
        } else {
            break;
        }
    }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= lo <= hi <= e <= bytes@.len(),
            decreases hi - lo,
        )
    )]
    while hi > lo {
        let b = bytes[hi - 1usize];
        if b == 0x20u8 || b == 0x09u8 || b == 0x0Au8 || b == 0x0Du8 {
            hi = hi - 1;
        } else {
            break;
        }
    }
    (lo, hi)
}

/// Scans past a single JSON value starting at `start` (skipping nested `{}`/`[]` up to depth 256).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= bytes@.len(),
        ensures
            match res {
                Ok(end) => start < end && end <= bytes@.len(),
                Err(_) => true,
            },
    )
)]
fn scan_json_value_end(
    bytes: &[u8],
    start: usize,
    syn_err: CoreWitnessVerifyError,
) -> Result<usize, CoreWitnessVerifyError> {
    if start >= bytes.len() {
        return Err(syn_err);
    }
    let first = bytes[start];
    if first == 0x22u8 {
        return match scan_json_string_end(bytes, start) {
            Ok(end) => Ok(end),
            Err(_) => Err(syn_err),
        };
    }
    if first == 0x7Bu8 || first == 0x5Bu8 {
        let mut i: usize = start + 1usize;
        let mut depth: usize = 1usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start < i <= bytes@.len(),
                    depth >= 1,
                decreases bytes@.len() - i,
            )
        )]
        while i < bytes.len() {
            let b = bytes[i];
            if b == 0x22u8 {
                let next = match scan_json_string_end(bytes, i) {
                    Ok(end) => end,
                    Err(_) => return Err(syn_err),
                };
                i = next;
            } else if b == 0x7Bu8 || b == 0x5Bu8 {
                if depth >= 256usize {
                    return Err(syn_err);
                }
                depth = depth + 1;
                i = i + 1;
            } else if b == 0x7Du8 || b == 0x5Du8 {
                depth = depth - 1;
                i = i + 1;
                if depth == 0usize {
                    return Ok(i);
                }
            } else {
                i = i + 1;
            }
        }
        return Err(syn_err);
    }
    if (0x30u8 <= first && first <= 0x39u8) || first == 0x2Du8 {
        return match scan_json_int_token(bytes, start) {
            Ok((end, _)) => Ok(end),
            Err(_) => Err(syn_err),
        };
    }
    if bytes.len() - start >= 4usize {
        let (_, t) = bytes.split_at(start);
        let (tok4, _) = t.split_at(4usize);
        if slices_equal(tok4, &[0x74u8, 0x72u8, 0x75u8, 0x65u8])
            || slices_equal(tok4, &[0x6eu8, 0x75u8, 0x6cu8, 0x6cu8])
        {
            return Ok(start + 4usize);
        }
    }
    if bytes.len() - start >= 5usize {
        let (_, t) = bytes.split_at(start);
        let (tok5, _) = t.split_at(5usize);
        if slices_equal(tok5, &[0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8]) {
            return Ok(start + 5usize);
        }
    }
    Err(syn_err)
}

/// Validates a strict JSON object document and returns the position right after `{`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(after_brace) => after_brace <= bytes@.len(),
                Err(_) => true,
            },
    )
)]
fn validate_strict_json_object_root(
    bytes: &[u8],
    syn_err: CoreWitnessVerifyError,
) -> Result<usize, CoreWitnessVerifyError> {
    match validate_strict_json_document(bytes, STRICT_JSON_MAX_DEPTH) {
        Ok(()) => {}
        Err(StrictJsonCoreError::DuplicateKey) => {
            return Err(CoreWitnessVerifyError::DuplicateJsonKey);
        }
        Err(_) => return Err(syn_err),
    }
    let pos = skip_json_ws(bytes, 0usize);
    if pos >= bytes.len() || bytes[pos] != 0x7Bu8 {
        return Err(syn_err);
    }
    Ok(pos + 1usize)
}

/// Converts a lowercase ASCII hex byte (`'0'..'9' | 'a'..'f'`) to its 4-bit nibble (`0..16`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures match res { Some(v) => v < 16u8, None => true })
)]
const fn decode_lower_hex_nibble(b: u8) -> Option<u8> {
    if 0x30u8 <= b && b <= 0x39u8 {
        Some(b - 0x30u8)
    } else if 0x61u8 <= b && b <= 0x66u8 {
        Some(b - 0x61u8 + 10u8)
    } else {
        None
    }
}

/// Verus-verified strict 64-character lowercase hex decoder into `[u8; 32]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => ascii_hex@.len() == 64 && spec_is_lowercase_hex64(ascii_hex@),
                Err(e) => e == err,
            },
    )
)]
pub fn decode_hex32_nostd(
    ascii_hex: &[u8],
    err: CoreWitnessVerifyError,
) -> Result<[u8; 32], CoreWitnessVerifyError> {
    if !is_valid_lowercase_hex64(ascii_hex) {
        return Err(err);
    }
    let mut out: [u8; 32] = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                ascii_hex@.len() == 64,
                spec_is_lowercase_hex64(ascii_hex@),
                0 <= i <= 32,
            decreases 32 - i,
        )
    )]
    while i < 32usize {
        let hi = match decode_lower_hex_nibble(ascii_hex[i * 2usize]) {
            Some(v) => v,
            None => return Err(err),
        };
        let lo = match decode_lower_hex_nibble(ascii_hex[i * 2usize + 1usize]) {
            Some(v) => v,
            None => return Err(err),
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1;
    }
    Ok(out)
}

/// Verus-verified ELF64 header parse & non-executable `PT_GNU_STACK` audit for `.npkg` payloads.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => true,
                Err(e) =>
                    e == CoreWitnessVerifyError::ElfHeaderInvalid
                    || e == CoreWitnessVerifyError::ElfExecStackForbidden,
            },
    )
)]
pub fn verify_npkg_elf_header_and_nx_stack(bytes: &[u8]) -> Result<(), CoreWitnessVerifyError> {
    let ehdr = match parse_elf64_header(bytes) {
        Ok(h) => h,
        Err(_) => return Err(CoreWitnessVerifyError::ElfHeaderInvalid),
    };
    let phoff_u64 = ehdr.e_phoff;
    let phnum = ehdr.e_phnum as usize;
    let phent = ELF64_PHENTSIZE as usize;
    if phoff_u64 > (bytes.len() as u64) {
        return Ok(());
    }
    let phoff = phoff_u64 as usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= phnum,
                phoff <= bytes@.len(),
                phent == 56usize,
            decreases phnum - i,
        )
    )]
    while i < phnum {
        let rel = match i.checked_mul(phent) {
            Some(v) => v,
            None => break,
        };
        let off = match phoff.checked_add(rel) {
            Some(v) => v,
            None => break,
        };
        if bytes.len() < phent || off > bytes.len() - phent {
            break;
        }
        let p_type = match read_u32_le(bytes, off) {
            Some(v) => v,
            None => break,
        };
        let p_flags = match read_u32_le(bytes, off + 4usize) {
            Some(v) => v,
            None => break,
        };
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0u32 {
            return Err(CoreWitnessVerifyError::ElfExecStackForbidden);
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified lexicographic byte-slice comparison (`a < b`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= min_len,
                min_len <= a@.len(),
                min_len <= b@.len(),
            decreases min_len - i,
        )
    )]
    while i < min_len {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i = i + 1;
    }
    a.len() < b.len()
}

/// Verus-verified check that a JSON string token `bytes[s..e]` is a plain unescaped string,
/// returning its inner `(s + 1, e - 1)` content span.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            s <= e && e <= bytes@.len(),
        ensures
            match res {
                Ok((a, b)) => s < a && a <= b && b < e && b <= bytes@.len(),
                Err(_) => true,
            },
    )
)]
fn plain_json_str_inner(
    bytes: &[u8],
    s: usize,
    e: usize,
    err: CoreWitnessVerifyError,
) -> Result<(usize, usize), CoreWitnessVerifyError> {
    if e - s < 2usize || bytes[s] != 0x22u8 || bytes[e - 1usize] != 0x22u8 {
        return Err(err);
    }
    let a: usize = s + 1usize;
    let b: usize = e - 1usize;
    let mut i: usize = a;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                a <= i <= b <= bytes@.len(),
            decreases b - i,
        )
    )]
    while i < b {
        if bytes[i] == 0x5Cu8 {
            return Err(err);
        }
        i = i + 1;
    }
    Ok((a, b))
}

/// Verus-verified check for a JSON `"null"` literal token at `bytes[s..e]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(requires s <= e && e <= bytes@.len())
)]
fn is_json_null_span(bytes: &[u8], s: usize, e: usize) -> bool {
    if e - s != 4usize {
        return false;
    }
    let (_, t) = bytes.split_at(s);
    let (tok, _) = t.split_at(4usize);
    slices_equal(tok, &[0x6eu8, 0x75u8, 0x6cu8, 0x6cu8])
}

/// Verus-verified `#![no_std]` `.npkg` metadata JSON parser and identity verifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_npkg_metadata_json(
    raw: &[u8],
    sp0: &[u8; 32],
    ct0: &[u8; 32],
    ab0: &[u8; 32],
) -> Result<Option<u64>, CoreWitnessVerifyError> {
    let im = CoreWitnessVerifyError::InvalidMetadata;
    let mm = CoreWitnessVerifyError::MetadataIdMismatch;
    let after_brace = match validate_strict_json_object_root(raw, im) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos: usize = skip_json_ws(raw, after_brace);
    let mut sp_val: Option<(usize, usize)> = None;
    let mut ct_val: Option<(usize, usize)> = None;
    let mut ab_val: Option<(usize, usize)> = None;
    let mut tv_val: Option<(usize, usize)> = None;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    pos <= raw@.len(),
                    match sp_val { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                    match ct_val { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                    match ab_val { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                    match tv_val { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(im),
            };
            let (_, kt) = raw.split_at(ks + 1usize);
            let (key, _) = kt.split_at(ke - ks - 2usize);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(im);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve = match scan_json_value_end(raw, vs, im) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if slices_equal(key, &[0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x5fu8, 0x69u8, 0x64u8]) {
                sp_val = Some((vs, ve));
            } else if slices_equal(
                key,
                &[
                    0x63u8, 0x6fu8, 0x6eu8, 0x74u8, 0x72u8, 0x61u8, 0x63u8, 0x74u8, 0x5fu8, 0x69u8,
                    0x64u8,
                ],
            ) {
                ct_val = Some((vs, ve));
            } else if slices_equal(key, &[0x61u8, 0x62u8, 0x69u8, 0x5fu8, 0x69u8, 0x64u8]) {
                ab_val = Some((vs, ve));
            } else if slices_equal(
                key,
                &[
                    0x74u8, 0x65u8, 0x78u8, 0x74u8, 0x5fu8, 0x76u8, 0x61u8, 0x64u8, 0x64u8, 0x72u8,
                ],
            ) {
                tv_val = Some((vs, ve));
            }
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(im);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(im);
            }
        }
    }

    let (sps, spe) = match sp_val {
        Some(p) => match plain_json_str_inner(raw, p.0, p.1, im) {
            Ok(q) => q,
            Err(e) => return Err(e),
        },
        None => return Err(im),
    };
    let (_, sp_t) = raw.split_at(sps);
    let (sp_s, _) = sp_t.split_at(spe - sps);
    if !bytes_eq_hex32(sp_s, sp0) {
        return Err(mm);
    }

    let (cts, cte) = match ct_val {
        Some(p) => match plain_json_str_inner(raw, p.0, p.1, im) {
            Ok(q) => q,
            Err(e) => return Err(e),
        },
        None => return Err(im),
    };
    let (_, ct_t) = raw.split_at(cts);
    let (ct_s, _) = ct_t.split_at(cte - cts);
    if !bytes_eq_hex32(ct_s, ct0) {
        return Err(mm);
    }

    let (abs, abe) = match ab_val {
        Some(p) => match plain_json_str_inner(raw, p.0, p.1, im) {
            Ok(q) => q,
            Err(e) => return Err(e),
        },
        None => return Err(im),
    };
    let (_, ab_t) = raw.split_at(abs);
    let (ab_s, _) = ab_t.split_at(abe - abs);
    if !bytes_eq_hex32(ab_s, ab0) {
        return Err(mm);
    }

    match tv_val {
        None => Ok(None),
        Some((tvs, tve)) => {
            if is_json_null_span(raw, tvs, tve) {
                Ok(None)
            } else {
                let (_, tv_t) = raw.split_at(tvs);
                let (tv_s, _) = tv_t.split_at(tve - tvs);
                match parse_strict_u64_decimal(tv_s) {
                    Ok(v) => Ok(Some(v)),
                    Err(_) => Err(im),
                }
            }
        }
    }
}

/// Verus-verified `#![no_std]` LMS public-key JSON field extractor.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((a, b)) => a <= b && b <= raw@.len(),
                Err(_) => true,
            },
    )
)]
pub fn extract_lms_pubkey_hex_from_json(
    raw: &[u8],
) -> Result<(usize, usize), CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::InvalidPubkeyJson;
    let obj_start = match validate_strict_json_object_root(raw, pe) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos: usize = skip_json_ws(raw, obj_start);
    let mut found: Option<(usize, usize)> = None;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    pos <= raw@.len(),
                    match found { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (_, kt) = raw.split_at(ks + 1usize);
            let (key, _) = kt.split_at(ke - ks - 2usize);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(pe);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve = match scan_json_value_end(raw, vs, pe) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let is_pk_key = slices_equal(
                key,
                &[
                    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x70u8, 0x75u8, 0x62u8, 0x6bu8, 0x65u8, 0x79u8,
                    0x5fu8, 0x68u8, 0x65u8, 0x78u8,
                ],
            ) || slices_equal(
                key,
                &[0x70u8, 0x75u8, 0x62u8, 0x6bu8, 0x65u8, 0x79u8, 0x5fu8, 0x68u8, 0x65u8, 0x78u8],
            ) || slices_equal(
                key,
                &[
                    0x70u8, 0x75u8, 0x62u8, 0x6cu8, 0x69u8, 0x63u8, 0x5fu8, 0x6bu8, 0x65u8, 0x79u8,
                    0x5fu8, 0x68u8, 0x65u8, 0x78u8,
                ],
            );
            if is_pk_key {
                let (a0, b0) = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (a, b) = trim_ascii_ws_span(raw, a0, b0);
                if let Some((pa, pb)) = found {
                    let (_, t1) = raw.split_at(pa);
                    let (s1, _) = t1.split_at(pb - pa);
                    let (_, t2) = raw.split_at(a);
                    let (s2, _) = t2.split_at(b - a);
                    if !slices_equal(s1, s2) {
                        return Err(pe);
                    }
                }
                found = Some((a, b));
            }
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(pe);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(pe);
            }
        }
    }

    match found {
        Some(span) => Ok(span),
        None => Err(pe),
    }
}

/// Verus-verified `#![no_std]` `.npkg` v3 approval JSON signature-hex extractor.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((a, b)) => a <= b && b <= raw@.len(),
                Err(_) => true,
            },
    )
)]
pub fn extract_v3_approval_sig_hex_from_json(
    raw: &[u8],
) -> Result<(usize, usize), CoreWitnessVerifyError> {
    let ae = CoreWitnessVerifyError::ApprovalInvalid;
    let obj_start = match validate_strict_json_object_root(raw, ae) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos: usize = skip_json_ws(raw, obj_start);
    let mut sig_primary: Option<(usize, usize)> = None;
    let mut sig_fallback: Option<(usize, usize)> = None;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    pos <= raw@.len(),
                    match sig_primary { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                    match sig_fallback { Some((a, b)) => a <= b && b <= raw@.len(), None => true },
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(ae),
            };
            let (_, kt) = raw.split_at(ks + 1usize);
            let (key, _) = kt.split_at(ke - ks - 2usize);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(ae);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve = match scan_json_value_end(raw, vs, ae) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if slices_equal(
                key,
                &[
                    0x73u8, 0x69u8, 0x67u8, 0x6eu8, 0x61u8, 0x74u8, 0x75u8, 0x72u8, 0x65u8, 0x5fu8,
                    0x68u8, 0x65u8, 0x78u8,
                ],
            ) {
                if let Ok(p) = plain_json_str_inner(raw, vs, ve, ae) {
                    sig_primary = Some(p);
                }
            } else if slices_equal(
                key,
                &[
                    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x73u8, 0x69u8, 0x67u8, 0x6eu8, 0x61u8, 0x74u8,
                    0x75u8, 0x72u8, 0x65u8, 0x5fu8, 0x68u8, 0x65u8, 0x78u8,
                ],
            ) {
                if let Ok(p) = plain_json_str_inner(raw, vs, ve, ae) {
                    sig_fallback = Some(p);
                }
            }
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(ae);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(ae);
            }
        }
    }

    match sig_primary {
        Some(p) => Ok(p),
        None => match sig_fallback {
            Some(p) => Ok(p),
            None => Err(ae),
        },
    }
}

/// Iterative `#![no_std]` JSON AST bytecode compiler for `noble-npkg-v3-admission-policy/v1`
/// `expected_statement` objects (zero recursion, bounded nesting depth `<= 128`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= bytes@.len(),
            op_top <= old(ops_out)@.len(),
        ensures
            final(ops_out)@.len() == old(ops_out)@.len(),
            match res {
                Ok((end, new_top)) =>
                    start < end && end <= bytes@.len() && op_top < new_top && new_top <= old(ops_out)@.len(),
                Err(_) => true,
            },
    )
)]
fn parse_v3_ast_json_ops(
    bytes: &[u8],
    start: usize,
    ops_out: &mut [V3AstOp],
    op_top: usize,
) -> Result<(usize, usize), CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::PolicyInvalid;
    let mut stack_tag: [u8; 129] = [0u8; 129];
    let mut stack_seen_left: [bool; 129] = [false; 129];
    let mut depth: usize = 0usize;
    let mut pos: usize = skip_json_ws(bytes, start);
    let mut top: usize = op_top;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                start <= pos <= bytes@.len(),
                depth <= WITNESS_MAX_V3_AST_DEPTH,
                ops_out@.len() == old(ops_out)@.len(),
                op_top <= top <= ops_out@.len(),
            decreases bytes@.len() - pos,
        )
    )]
    loop {
        let _iter_start: usize = pos;
        if pos >= bytes.len() || bytes[pos] != 0x7Bu8 {
            return Err(pe);
        }
        let ks = skip_json_ws(bytes, pos + 1usize);
        let ke = match scan_json_string_end(bytes, ks) {
            Ok(v) => v,
            Err(_) => return Err(pe),
        };
        let (ka, kb) = match plain_json_str_inner(bytes, ks, ke, pe) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, kt) = bytes.split_at(ka);
        let (tag_bytes, _) = kt.split_at(kb - ka);
        let tag = match classify_v3_ast_tag(tag_bytes, depth) {
            Ok(t) => t,
            Err(e) => return Err(e),
        };
        pos = skip_json_ws(bytes, ke);
        if pos >= bytes.len() || bytes[pos] != 0x3Au8 {
            return Err(pe);
        }
        pos = skip_json_ws(bytes, pos + 1usize);

        if tag == V3_AST_TAG_APP || tag == V3_AST_TAG_LAM || tag == V3_AST_TAG_FORALL {
            if pos >= bytes.len() || bytes[pos] != 0x5Bu8 {
                return Err(pe);
            }
            if depth >= WITNESS_MAX_V3_AST_DEPTH {
                return Err(pe);
            }
            stack_tag[depth] = tag;
            stack_seen_left[depth] = false;
            depth = depth + 1;
            pos = skip_json_ws(bytes, pos + 1usize);
            continue;
        }

        let op: V3AstOp = if tag == V3_AST_TAG_BVAR || tag == V3_AST_TAG_SORT {
            let (ne, is_neg) = match scan_json_int_token(bytes, pos) {
                Ok(p) => p,
                Err(_) => return Err(pe),
            };
            if is_neg {
                return Err(pe);
            }
            let (_, nt) = bytes.split_at(pos);
            let (ns, _) = nt.split_at(ne - pos);
            let val = match parse_strict_u64_decimal(ns) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            pos = ne;
            if tag == V3_AST_TAG_BVAR {
                V3AstOp::BVar(val)
            } else {
                V3AstOp::Sort(val)
            }
        } else {
            let ve = match scan_json_string_end(bytes, pos) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (va, vb) = match plain_json_str_inner(bytes, pos, ve, pe) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = ve;
            if tag == V3_AST_TAG_CONST {
                V3AstOp::Const(va, vb)
            } else if tag == V3_AST_TAG_NAT {
                V3AstOp::Nat(va, vb)
            } else {
                V3AstOp::Str(va, vb)
            }
        };

        if top >= ops_out.len() {
            return Err(CoreWitnessVerifyError::PolicyBufferTooSmall);
        }
        ops_out[top] = op;
        top = top + 1;

        pos = skip_json_ws(bytes, pos);
        if pos >= bytes.len() || bytes[pos] != 0x7Du8 {
            return Err(pe);
        }
        pos = pos + 1usize;

        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start <= _iter_start < pos <= bytes@.len(),
                    depth <= WITNESS_MAX_V3_AST_DEPTH,
                    ops_out@.len() == old(ops_out)@.len(),
                    op_top < top <= ops_out@.len(),
                decreases depth,
            )
        )]
        loop {
            if depth == 0usize {
                return Ok((pos, top));
            }
            let p_idx = depth - 1usize;
            pos = skip_json_ws(bytes, pos);
            if !stack_seen_left[p_idx] {
                if pos >= bytes.len() || bytes[pos] != 0x2Cu8 {
                    return Err(pe);
                }
                stack_seen_left[p_idx] = true;
                pos = skip_json_ws(bytes, pos + 1usize);
                break;
            }
            if pos >= bytes.len() || bytes[pos] != 0x5Du8 {
                return Err(pe);
            }
            pos = skip_json_ws(bytes, pos + 1usize);
            if pos >= bytes.len() || bytes[pos] != 0x7Du8 {
                return Err(pe);
            }
            pos = pos + 1usize;
            if top >= ops_out.len() {
                return Err(CoreWitnessVerifyError::PolicyBufferTooSmall);
            }
            let ptag = stack_tag[p_idx];
            ops_out[top] = if ptag == V3_AST_TAG_APP {
                V3AstOp::App
            } else if ptag == V3_AST_TAG_LAM {
                V3AstOp::Lam
            } else {
                V3AstOp::Forall
            };
            top = top + 1;
            depth = p_idx;
        }
    }
}

/// Parses one object in the `symbols` array of a `noble-npkg-v3-admission-policy/v1` JSON file.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= raw@.len(),
            op_top <= old(ops_out)@.len(),
        ensures
            final(ops_out)@.len() == old(ops_out)@.len(),
            match res {
                Ok((end, _ent, new_top)) =>
                    start < end && end <= raw@.len() && op_top <= new_top && new_top <= old(ops_out)@.len(),
                Err(_) => true,
            },
    )
)]
fn parse_v3_policy_symbol_obj(
    raw: &[u8],
    start: usize,
    ops_out: &mut [V3AstOp],
    op_top: usize,
) -> Result<(usize, V3PolicySymEntry, usize), CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::PolicyInvalid;
    if start >= raw.len() || raw[start] != 0x7Bu8 {
        return Err(pe);
    }
    let mut pos: usize = skip_json_ws(raw, start + 1usize);
    let mut seen: u16 = 0u16;
    let mut ent = V3PolicySymEntry::empty();
    let mut has_isa = false;
    let mut has_sym = false;
    let mut top = op_top;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start < pos <= raw@.len(),
                    ops_out@.len() == old(ops_out)@.len(),
                    op_top <= top <= ops_out@.len(),
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (ka, kb) = match plain_json_str_inner(raw, ks, ke, pe) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, kt) = raw.split_at(ka);
            let (key, _) = kt.split_at(kb - ka);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(pe);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;

            let mut bit: u16 = 0u16;
            let ve: usize;
            if slices_equal(key, &[0x69u8, 0x73u8, 0x61u8]) {
                bit = 1u16 << 0;
                ve = match scan_json_string_end(raw, vs) {
                    Ok(v) => v,
                    Err(_) => return Err(pe),
                };
                ent.isa = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                has_isa = true;
            } else if slices_equal(key, &[0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8]) {
                bit = 1u16 << 1;
                ve = match scan_json_string_end(raw, vs) {
                    Ok(v) => v,
                    Err(_) => return Err(pe),
                };
                ent.symbol = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                has_sym = true;
            } else if slices_equal(
                key,
                &[
                    0x65u8, 0x78u8, 0x70u8, 0x65u8, 0x63u8, 0x74u8, 0x65u8, 0x64u8, 0x5fu8, 0x73u8,
                    0x74u8, 0x61u8, 0x74u8, 0x65u8, 0x6du8, 0x65u8, 0x6eu8, 0x74u8,
                ],
            ) {
                bit = 1u16 << 2;
                if vs < raw.len() && raw[vs] == 0x6eu8 {
                    ve = match scan_json_value_end(raw, vs, pe) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if !is_json_null_span(raw, vs, ve) {
                        return Err(pe);
                    }
                } else {
                    let s0 = top;
                    let (end_p, ntop) = match parse_v3_ast_json_ops(raw, vs, ops_out, top) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    ve = end_p;
                    top = ntop;
                    ent.stmt_ops = Some((s0, top));
                }
            } else if slices_equal(key, &[0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x5fu8, 0x69u8, 0x64u8])
            {
                bit = 1u16 << 3;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if !is_json_null_span(raw, vs, ve) {
                    let (a, b) = match plain_json_str_inner(raw, vs, ve, pe) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    let (_, t) = raw.split_at(a);
                    let (hx, _) = t.split_at(b - a);
                    let d = match decode_hex32_nostd(hx, pe) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    ent.spec_id = Some(d);
                }
            } else if slices_equal(
                key,
                &[0x63u8, 0x6fu8, 0x64u8, 0x65u8, 0x5fu8, 0x64u8, 0x65u8, 0x66u8],
            ) {
                bit = 1u16 << 4;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if !is_json_null_span(raw, vs, ve) {
                    ent.code_def = Some(match plain_json_str_inner(raw, vs, ve, pe) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    });
                }
            } else if slices_equal(
                key,
                &[
                    0x63u8, 0x6fu8, 0x64u8, 0x65u8, 0x5fu8, 0x6cu8, 0x61u8, 0x79u8, 0x6fu8, 0x75u8,
                    0x74u8,
                ],
            ) {
                bit = 1u16 << 5;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if !is_json_null_span(raw, vs, ve) {
                    let (a, b) = match plain_json_str_inner(raw, vs, ve, pe) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    let (_, t) = raw.split_at(a);
                    let (ls, _) = t.split_at(b - a);
                    ent.code_layout = Some(match classify_v3_code_layout(ls) {
                        Ok(c) => c,
                        Err(e) => return Err(e),
                    });
                }
            } else if slices_equal(
                key,
                &[
                    0x6du8, 0x65u8, 0x61u8, 0x6eu8, 0x69u8, 0x6eu8, 0x67u8, 0x5fu8, 0x63u8, 0x6cu8,
                    0x6fu8, 0x73u8, 0x75u8, 0x72u8, 0x65u8, 0x5fu8, 0x62u8, 0x6cu8, 0x61u8, 0x6bu8,
                    0x65u8, 0x33u8,
                ],
            ) {
                bit = 1u16 << 6;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if !is_json_null_span(raw, vs, ve) {
                    let (a, b) = match plain_json_str_inner(raw, vs, ve, pe) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    let (_, t) = raw.split_at(a);
                    let (hx, _) = t.split_at(b - a);
                    let d = match decode_hex32_nostd(hx, pe) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    ent.meaning_closure = Some(d);
                }
            } else {
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
            }

            if bit != 0u16 {
                if (seen & bit) != 0u16 {
                    return Err(pe);
                }
                seen = seen | bit;
            }
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(pe);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(pe);
            }
        }
    }
    if pos >= raw.len() || raw[pos] != 0x7Du8 || !has_isa || !has_sym {
        return Err(pe);
    }
    Ok((pos + 1usize, ent, top))
}

/// Parses the optional `certified_bound` object of a `noble-npkg-v3-admission-policy/v1` JSON file.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= raw@.len(),
        ensures
            match res {
                Ok((end, _)) => start < end && end <= raw@.len(),
                Err(_) => true,
            },
    )
)]
fn parse_v3_policy_bound_obj(
    raw: &[u8],
    start: usize,
) -> Result<(usize, V3PolicyBoundEntry), CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::PolicyInvalid;
    if start >= raw.len() || raw[start] != 0x7Bu8 {
        return Err(pe);
    }
    let mut pos: usize = skip_json_ws(raw, start + 1usize);
    let mut seen: u8 = 0u8;
    let mut model: &'static str = "";
    let mut steps_const: u64 = 0u64;
    let mut theorem_ref: (usize, usize) = (0usize, 0usize);
    let mut exec_fn: (usize, usize) = (0usize, 0usize);
    let mut peak_stack_fn: (usize, usize) = (0usize, 0usize);

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start < pos <= raw@.len(),
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (ka, kb) = match plain_json_str_inner(raw, ks, ke, pe) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, kt) = raw.split_at(ka);
            let (key, _) = kt.split_at(kb - ka);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(pe);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve = match scan_json_value_end(raw, vs, pe) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let mut bit: u8 = 0u8;
            if slices_equal(
                key,
                &[
                    0x65u8, 0x78u8, 0x65u8, 0x63u8, 0x75u8, 0x74u8, 0x69u8, 0x6fu8, 0x6eu8, 0x5fu8,
                    0x6du8, 0x6fu8, 0x64u8, 0x65u8, 0x6cu8,
                ],
            ) {
                bit = 1u8 << 0;
                let (a, b) = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (_, t) = raw.split_at(a);
                let (ms, _) = t.split_at(b - a);
                model = match classify_v3_execution_model(ms) {
                    Ok(m) => m,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x74u8, 0x68u8, 0x65u8, 0x6fu8, 0x72u8, 0x65u8, 0x6du8, 0x5fu8, 0x72u8, 0x65u8,
                    0x66u8,
                ],
            ) {
                bit = 1u8 << 1;
                theorem_ref = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[0x65u8, 0x78u8, 0x65u8, 0x63u8, 0x5fu8, 0x66u8, 0x6eu8],
            ) {
                bit = 1u8 << 2;
                exec_fn = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x70u8, 0x65u8, 0x61u8, 0x6bu8, 0x5fu8, 0x73u8, 0x74u8, 0x61u8, 0x63u8, 0x6bu8,
                    0x5fu8, 0x66u8, 0x6eu8,
                ],
            ) {
                bit = 1u8 << 3;
                peak_stack_fn = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x73u8, 0x74u8, 0x65u8, 0x70u8, 0x73u8, 0x5fu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8,
                    0x74u8,
                ],
            ) {
                bit = 1u8 << 4;
                let (_, t) = raw.split_at(vs);
                let (ns, _) = t.split_at(ve - vs);
                steps_const = match parse_strict_u64_decimal(ns) {
                    Ok(v) => v,
                    Err(_) => return Err(pe),
                };
            }
            if bit != 0u8 {
                if (seen & bit) != 0u8 {
                    return Err(pe);
                }
                seen = seen | bit;
            }
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(pe);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(pe);
            }
        }
    }
    if pos >= raw.len() || raw[pos] != 0x7Du8 || seen != 0x1fu8 {
        return Err(pe);
    }
    Ok((
        pos + 1usize,
        V3PolicyBoundEntry {
            model,
            steps_const,
            theorem_ref,
            exec_fn,
            peak_stack_fn,
        },
    ))
}

/// Verus-verified `#![no_std]` parser for `noble-npkg-v3-admission-policy/v1` JSON documents
/// including iterative AST bytecode compilation (`depth <= 128`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(syms_out)@.len() == old(syms_out)@.len(),
            final(ops_out)@.len() == old(ops_out)@.len(),
            match res {
                Ok(p) => p.sym_count <= old(syms_out)@.len() && p.op_count <= old(ops_out)@.len(),
                Err(_) => true,
            },
    )
)]
pub fn parse_v3_admission_policy_json(
    raw: &[u8],
    syms_out: &mut [V3PolicySymEntry],
    ops_out: &mut [V3AstOp],
) -> Result<V3PolicyParsed, CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::PolicyInvalid;
    let mut pos: usize = skip_json_ws(raw, 0usize);
    if pos >= raw.len() || raw[pos] != 0x7Bu8 {
        return Err(pe);
    }
    pos = skip_json_ws(raw, pos + 1usize);
    let mut seen: u8 = 0u8;
    let mut sym_count: usize = 0usize;
    let mut op_count: usize = 0usize;
    let mut bound: Option<V3PolicyBoundEntry> = None;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    pos <= raw@.len(),
                    syms_out@.len() == old(syms_out)@.len(),
                    ops_out@.len() == old(ops_out)@.len(),
                    sym_count <= syms_out@.len(),
                    op_count <= ops_out@.len(),
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (ka, kb) = match plain_json_str_inner(raw, ks, ke, pe) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, kt) = raw.split_at(ka);
            let (key, _) = kt.split_at(kb - ka);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(pe);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve: usize;
            let mut bit: u8 = 0u8;
            if slices_equal(key, &[0x73u8, 0x63u8, 0x68u8, 0x65u8, 0x6du8, 0x61u8]) {
                bit = 1u8 << 0;
                ve = match scan_json_string_end(raw, vs) {
                    Ok(v) => v,
                    Err(_) => return Err(pe),
                };
                let (a, b) = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (_, t) = raw.split_at(a);
                let (sc, _) = t.split_at(b - a);
                match classify_v3_policy_schema(sc) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            } else if slices_equal(
                key,
                &[0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8, 0x73u8],
            ) {
                bit = 1u8 << 1;
                if vs >= raw.len() || raw[vs] != 0x5Bu8 {
                    return Err(pe);
                }
                let mut ap = skip_json_ws(raw, vs + 1usize);
                if ap < raw.len() && raw[ap] != 0x5Du8 {
                    #[cfg_attr(
                        verus_keep_ghost,
                        verus_spec(
                            invariant
                                vs < ap <= raw@.len(),
                                syms_out@.len() == old(syms_out)@.len(),
                                ops_out@.len() == old(ops_out)@.len(),
                                sym_count <= syms_out@.len(),
                                op_count <= ops_out@.len(),
                            decreases raw@.len() - ap,
                        )
                    )]
                    while ap < raw.len() {
                        let (end_o, ent, ntop) =
                            match parse_v3_policy_symbol_obj(raw, ap, ops_out, op_count) {
                                Ok(t) => t,
                                Err(e) => return Err(e),
                            };
                        if sym_count >= syms_out.len() {
                            return Err(CoreWitnessVerifyError::PolicyBufferTooSmall);
                        }
                        syms_out[sym_count] = ent;
                        sym_count = sym_count + 1;
                        op_count = ntop;
                        ap = skip_json_ws(raw, end_o);
                        if ap >= raw.len() {
                            return Err(pe);
                        }
                        if raw[ap] == 0x2Cu8 {
                            ap = skip_json_ws(raw, ap + 1usize);
                        } else if raw[ap] == 0x5Du8 {
                            break;
                        } else {
                            return Err(pe);
                        }
                    }
                }
                if ap >= raw.len() || raw[ap] != 0x5Du8 {
                    return Err(pe);
                }
                ve = ap + 1usize;
            } else if slices_equal(
                key,
                &[
                    0x63u8, 0x65u8, 0x72u8, 0x74u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8, 0x64u8, 0x5fu8,
                    0x62u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
                ],
            ) {
                bit = 1u8 << 2;
                if vs < raw.len() && raw[vs] == 0x6eu8 {
                    ve = match scan_json_value_end(raw, vs, pe) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if !is_json_null_span(raw, vs, ve) {
                        return Err(pe);
                    }
                } else {
                    let (end_b, b_ent) = match parse_v3_policy_bound_obj(raw, vs) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    ve = end_b;
                    bound = Some(b_ent);
                }
            } else {
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
            }
            if bit != 0u8 {
                if (seen & bit) != 0u8 {
                    return Err(pe);
                }
                seen = seen | bit;
            }
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(pe);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(pe);
            }
        }
    }
    if pos >= raw.len() || raw[pos] != 0x7Du8 || (seen & 0x03u8) != 0x03u8 {
        return Err(pe);
    }
    let eof = skip_json_ws(raw, pos + 1usize);
    if eof != raw.len() {
        return Err(pe);
    }
    Ok(V3PolicyParsed {
        sym_count,
        op_count,
        bound,
    })
}

/// Parses an ASCII unsigned decimal `u64` (allowing leading zeros like Rust `u64::from_str`)
/// with strict overflow checking.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => true,
                Err(e) => e == CoreWitnessVerifyError::Usage,
            },
    )
)]
fn parse_cli_u64(raw: &[u8]) -> Result<u64, CoreWitnessVerifyError> {
    let (s, e) = trim_ascii_ws_span(raw, 0usize, raw.len());
    if s >= e {
        return Err(CoreWitnessVerifyError::Usage);
    }
    let mut acc: u64 = 0u64;
    let mut i: usize = s;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= i <= e <= raw@.len(),
            decreases e - i,
        )
    )]
    while i < e {
        let b = raw[i];
        if b < 0x30u8 || b > 0x39u8 {
            return Err(CoreWitnessVerifyError::Usage);
        }
        let d: u64 = (b - 0x30u8) as u64;
        if acc > 1_844_674_407_370_955_161u64
            || (acc == 1_844_674_407_370_955_161u64 && d > 5u64)
        {
            return Err(CoreWitnessVerifyError::Usage);
        }
        acc = acc * 10u64 + d;
        i = i + 1;
    }
    Ok(acc)
}

/// Classifies a CLI token against the closed 17-entry value-flag allowlist for
/// `noble-witness-check verify-option-b-export`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures match res { Some(idx) => idx < 17, None => true })
)]
fn match_optb_value_flag(tok: &[u8]) -> Option<usize> {
    if slices_equal(tok, &[0x2du8, 0x2du8, 0x6eu8, 0x64u8, 0x6au8, 0x73u8, 0x6fu8, 0x6eu8]) {
        return Some(0usize);
    }
    if slices_equal(
        tok,
        &[0x2du8, 0x2du8, 0x6du8, 0x61u8, 0x6eu8, 0x69u8, 0x66u8, 0x65u8, 0x73u8, 0x74u8],
    ) {
        return Some(1usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x70u8, 0x75u8, 0x62u8, 0x6bu8, 0x65u8,
            0x79u8, 0x2du8, 0x68u8, 0x65u8, 0x78u8,
        ],
    ) {
        return Some(2usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x74u8, 0x61u8, 0x72u8, 0x67u8, 0x65u8, 0x74u8, 0x2du8, 0x74u8, 0x68u8,
            0x65u8, 0x6fu8, 0x72u8, 0x65u8, 0x6du8,
        ],
    ) {
        return Some(3usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x61u8, 0x72u8, 0x74u8, 0x69u8, 0x66u8, 0x61u8, 0x63u8, 0x74u8, 0x2du8,
            0x64u8, 0x65u8, 0x66u8,
        ],
    ) {
        return Some(4usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x61u8, 0x72u8, 0x74u8, 0x69u8, 0x66u8, 0x61u8, 0x63u8, 0x74u8, 0x2du8,
            0x6cu8, 0x65u8, 0x6eu8,
        ],
    ) {
        return Some(5usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x63u8, 0x61u8, 0x6eu8, 0x64u8, 0x69u8, 0x64u8, 0x61u8, 0x74u8, 0x65u8,
            0x2du8, 0x73u8, 0x73u8, 0x61u8, 0x2du8, 0x62u8, 0x6cu8, 0x61u8, 0x6bu8, 0x65u8, 0x33u8,
        ],
    ) {
        return Some(6usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x61u8, 0x72u8, 0x74u8, 0x69u8, 0x66u8, 0x61u8, 0x63u8, 0x74u8, 0x2du8,
            0x62u8, 0x6cu8, 0x61u8, 0x6bu8, 0x65u8, 0x33u8,
        ],
    ) {
        return Some(7usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x65u8, 0x78u8, 0x70u8, 0x65u8, 0x63u8, 0x74u8, 0x65u8, 0x64u8, 0x2du8,
            0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x2du8, 0x6du8, 0x65u8, 0x72u8, 0x6bu8, 0x6cu8, 0x65u8,
        ],
    ) {
        return Some(8usize);
    }
    if slices_equal(tok, &[0x2du8, 0x2du8, 0x73u8, 0x73u8, 0x61u8]) {
        return Some(9usize);
    }
    if slices_equal(
        tok,
        &[0x2du8, 0x2du8, 0x70u8, 0x72u8, 0x6fu8, 0x67u8, 0x2du8, 0x64u8, 0x65u8, 0x66u8],
    ) {
        return Some(10usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x65u8, 0x6eu8, 0x74u8, 0x72u8, 0x79u8, 0x2du8, 0x70u8, 0x72u8, 0x65u8,
            0x2du8, 0x64u8, 0x65u8, 0x66u8,
        ],
    ) {
        return Some(11usize);
    }
    if slices_equal(
        tok,
        &[0x2du8, 0x2du8, 0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x2du8, 0x64u8, 0x65u8, 0x66u8],
    ) {
        return Some(12usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x2du8, 0x61u8, 0x73u8, 0x74u8, 0x2du8,
            0x62u8, 0x6cu8, 0x61u8, 0x6bu8, 0x65u8, 0x33u8,
        ],
    ) {
        return Some(13usize);
    }
    if slices_equal(
        tok,
        &[0x2du8, 0x2du8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2du8, 0x62u8, 0x69u8, 0x6eu8],
    ) {
        return Some(14usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x74u8, 0x69u8, 0x6du8, 0x65u8, 0x6fu8, 0x75u8, 0x74u8, 0x2du8, 0x6du8,
            0x73u8,
        ],
    ) {
        return Some(15usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x6eu8, 0x6fu8, 0x6eu8, 0x76u8, 0x61u8, 0x63u8, 0x75u8, 0x6fu8, 0x75u8,
            0x73u8, 0x2du8, 0x74u8, 0x68u8, 0x65u8, 0x6fu8, 0x72u8, 0x65u8, 0x6du8,
        ],
    ) {
        return Some(16usize);
    }
    None
}

/// Classifies a CLI token against the closed 3-entry boolean-flag allowlist for
/// `noble-witness-check verify-option-b-export`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures match res { Some(idx) => idx < 3, None => true })
)]
fn match_optb_bool_flag(tok: &[u8]) -> Option<usize> {
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x6cu8, 0x69u8, 0x76u8, 0x65u8, 0x2du8, 0x72u8, 0x65u8, 0x70u8, 0x6cu8,
            0x61u8, 0x79u8,
        ],
    ) {
        return Some(0usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x61u8, 0x72u8, 0x74u8, 0x69u8, 0x66u8, 0x61u8, 0x63u8, 0x74u8, 0x2du8,
            0x63u8, 0x68u8, 0x75u8, 0x6eu8, 0x6bu8, 0x65u8, 0x64u8,
        ],
    ) {
        return Some(1usize);
    }
    if slices_equal(
        tok,
        &[
            0x2du8, 0x2du8, 0x72u8, 0x65u8, 0x71u8, 0x75u8, 0x69u8, 0x72u8, 0x65u8, 0x2du8, 0x73u8,
            0x70u8, 0x65u8, 0x63u8, 0x2du8, 0x76u8, 0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8,
            0x64u8,
        ],
    ) {
        return Some(2usize);
    }
    None
}

/// Verus-verified `#![no_std]` CLI parser for `noble-witness-check verify-option-b-export`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(p) =>
                    (forall|k: int| 0 <= k < 8 ==> (#[trigger] p.req[k]) < args@.len())
                    && (forall|k: int|
                        0 <= k < 9
                            ==> match #[trigger] p.opt[k] {
                                Some(idx) => idx < args@.len(),
                                None => true,
                            }),
                Err(e) => e == CoreWitnessVerifyError::Usage,
            },
    )
)]
pub fn parse_optb_cli_args(args: &[&[u8]]) -> Result<OptbCliParsed, CoreWitnessVerifyError> {
    let mut vals: [Option<usize>; 17] = [None; 17];
    let mut bools: [bool; 3] = [false; 3];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= args@.len(),
                forall|k: int|
                    0 <= k < 17
                        ==> match #[trigger] vals[k] {
                            Some(idx) => idx < args@.len(),
                            None => true,
                        },
            decreases args@.len() - i,
        )
    )]
    while i < args.len() {
        let tok = args[i];
        if let Some(vi) = match_optb_value_flag(tok) {
            if i + 1usize >= args.len() || vals[vi].is_some() {
                return Err(CoreWitnessVerifyError::Usage);
            }
            let v = args[i + 1usize];
            let (ts, te) = trim_ascii_ws_span(v, 0usize, v.len());
            if ts >= te || (v.len() >= 2usize && v[0usize] == 0x2Du8 && v[1usize] == 0x2Du8) {
                return Err(CoreWitnessVerifyError::Usage);
            }
            vals[vi] = Some(i + 1usize);
            i = i + 2usize;
        } else if let Some(bi) = match_optb_bool_flag(tok) {
            if bools[bi] {
                return Err(CoreWitnessVerifyError::Usage);
            }
            bools[bi] = true;
            i = i + 1usize;
        } else {
            return Err(CoreWitnessVerifyError::Usage);
        }
    }
    let mut req: [usize; 8] = [0usize; 8];
    let mut r: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= r <= 8,
                forall|k: int|
                    0 <= k < 17
                        ==> match #[trigger] vals[k] {
                            Some(idx) => idx < args@.len(),
                            None => true,
                        },
                forall|k: int| 0 <= k < r as int ==> (#[trigger] req[k]) < args@.len(),
            decreases 8 - r,
        )
    )]
    while r < 8usize {
        match vals[r] {
            Some(idx) => {
                req[r] = idx;
            }
            None => return Err(CoreWitnessVerifyError::Usage),
        }
        r = r + 1;
    }
    let mut opt: [Option<usize>; 9] = [None; 9];
    let mut oi: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= oi <= 9,
                forall|k: int|
                    0 <= k < 17
                        ==> match #[trigger] vals[k] {
                            Some(idx) => idx < args@.len(),
                            None => true,
                        },
                forall|k: int|
                    0 <= k < oi as int
                        ==> match #[trigger] opt[k] {
                            Some(idx) => idx < args@.len(),
                            None => true,
                        },
            decreases 9 - oi,
        )
    )]
    while oi < 9usize {
        opt[oi] = vals[8usize + oi];
        oi = oi + 1;
    }
    let alen_u64 = match parse_cli_u64(args[req[5usize]]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if alen_u64 > (usize::MAX as u64) {
        return Err(CoreWitnessVerifyError::Usage);
    }
    let artifact_len: usize = alen_u64 as usize;
    let timeout_ms: u64 = match opt[7usize] {
        Some(idx) => match parse_cli_u64(args[idx]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        },
        None => WITNESS_DEFAULT_OPTB_TIMEOUT_MS,
    };
    Ok(OptbCliParsed {
        req,
        opt,
        live_replay: bools[0usize],
        artifact_chunked: bools[1usize],
        require_spec_verified: bools[2usize],
        artifact_len,
        timeout_ms,
    })
}

/// Absorbs a canonical length-prefixed, NUL-terminated byte slice into a [`Blake3HasherNoStd`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_len_prefixed_field(h: &mut Blake3HasherNoStd, field: &[u8]) {
    let len_le = u64_to_le_bytes_nostd(field.len() as u64);
    let nul: [u8; 1] = [0u8];
    h.update(&len_le);
    h.update(field);
    h.update(&nul);
}

/// Computes the exact canonical `noble-symbol-receipt-bundle-digest/v1` BLAKE3-256 digest in
/// pure `#![no_std]`, sorting `entries` in-place by `symbol_name` bytes before hashing.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(_res => ensures final(entries)@.len() == old(entries)@.len())
)]
pub fn compute_symbol_receipt_bundle_digest(
    hdr5: [&[u8]; 5],
    entries: &mut [([&[u8]; 8], bool)],
) -> [u8; 32] {
    let mut si: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                entries@.len() == old(entries)@.len(),
                entries@.len() == 0 || (1 <= si <= entries@.len()),
            decreases if si < entries@.len() { entries@.len() - si } else { 0 },
        )
    )]
    while si < entries.len() {
        let cur = entries[si];
        let mut j: usize = si;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    entries@.len() == old(entries)@.len(),
                    0 <= j <= si < entries@.len(),
                decreases j,
            )
        )]
        while j > 0usize {
            let prev = entries[j - 1usize];
            if bytes_lt(cur.0[0usize], prev.0[0usize]) {
                entries[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        entries[j] = cur;
        si = si + 1;
    }

    let mut h = Blake3HasherNoStd::new();
    let nul: [u8; 1] = [0u8];
    h.update(&WITNESS_BUNDLE_DOMAIN_BYTES);
    h.update(&nul);
    let mut k: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant 0 <= k <= 5, decreases 5 - k)
    )]
    while k < 5usize {
        hash_len_prefixed_field(&mut h, hdr5[k]);
        k = k + 1;
    }
    let cnt_le = u64_to_le_bytes_nostd(entries.len() as u64);
    h.update(&cnt_le);

    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                entries@.len() == old(entries)@.len(),
                0 <= i <= entries@.len(),
            decreases entries@.len() - i,
        )
    )]
    while i < entries.len() {
        let e = &entries[i];
        let mut j: usize = 0usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant 0 <= j <= 8, decreases 8 - j)
        )]
        while j < 8usize {
            hash_len_prefixed_field(&mut h, e.0[j]);
            j = j + 1;
        }
        let flag: [u8; 1] = [if e.1 { 1u8 } else { 0u8 }];
        h.update(&flag);
        i = i + 1;
    }
    h.finalize()
}

/// Maps a `noble_verify_core::npkg_core::NpkgCoreErrorKind::code()` byte slice to the exact
/// canonical `noble-witness-check` `E_NPKG_*` error code string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn map_npkg_core_error_code(core_code: &[u8]) -> &'static str {
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x54u8, 0x4fu8, 0x4fu8, 0x5fu8, 0x53u8, 0x48u8, 0x4fu8, 0x52u8, 0x54u8,
        ],
    ) {
        return "E_NPKG_TOO_SHORT";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x54u8, 0x4fu8, 0x4fu8, 0x5fu8, 0x4cu8, 0x41u8, 0x52u8, 0x47u8, 0x45u8,
        ],
    ) {
        return "E_NPKG_TOO_LARGE";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x42u8, 0x41u8, 0x44u8, 0x5fu8, 0x4du8, 0x41u8, 0x47u8, 0x49u8, 0x43u8,
        ],
    ) {
        return "E_NPKG_BAD_MAGIC";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x42u8, 0x41u8, 0x44u8, 0x5fu8, 0x56u8, 0x45u8, 0x52u8, 0x53u8, 0x49u8, 0x4fu8,
            0x4eu8,
        ],
    ) {
        return "E_NPKG_BAD_VERSION";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x55u8, 0x4eu8, 0x4bu8, 0x4eu8, 0x4fu8, 0x57u8, 0x4eu8, 0x5fu8, 0x46u8, 0x4cu8,
            0x41u8, 0x47u8, 0x53u8,
        ],
    ) {
        return "E_NPKG_UNKNOWN_FLAGS";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x4eu8, 0x4fu8, 0x4eu8, 0x5au8, 0x45u8, 0x52u8, 0x4fu8, 0x5fu8, 0x52u8, 0x45u8,
            0x53u8, 0x45u8, 0x52u8, 0x56u8, 0x45u8, 0x44u8,
        ],
    ) {
        return "E_NPKG_NONZERO_RESERVED";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x46u8, 0x4cu8, 0x41u8, 0x47u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8,
            0x54u8, 0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_FLAG_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x4cu8, 0x45u8, 0x4eu8, 0x47u8, 0x54u8, 0x48u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8,
            0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_LENGTH_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x48u8, 0x45u8, 0x41u8, 0x44u8, 0x45u8, 0x52u8, 0x5fu8, 0x48u8, 0x41u8, 0x53u8,
            0x48u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_HEADER_HASH_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x42u8, 0x41u8, 0x44u8, 0x5fu8, 0x53u8, 0x59u8, 0x4du8, 0x54u8, 0x41u8, 0x42u8,
        ],
    ) {
        return "E_NPKG_BAD_SYMTAB_ENTRY_SIZE";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x53u8, 0x45u8, 0x43u8, 0x54u8, 0x49u8, 0x4fu8, 0x4eu8, 0x5fu8, 0x4fu8, 0x4fu8,
            0x42u8,
        ],
    ) {
        return "E_NPKG_SECTION_OOB";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x55u8, 0x4eu8, 0x41u8, 0x4cu8, 0x49u8, 0x47u8, 0x4eu8, 0x45u8, 0x44u8,
        ],
    ) {
        return "E_NPKG_UNALIGNED_SECTION";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x4fu8, 0x56u8, 0x45u8, 0x52u8, 0x4cu8, 0x41u8, 0x50u8,
        ],
    ) {
        return "E_NPKG_OVERLAP";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x50u8, 0x41u8, 0x44u8, 0x44u8, 0x49u8, 0x4eu8, 0x47u8, 0x5fu8, 0x54u8, 0x41u8,
            0x4du8, 0x50u8, 0x45u8, 0x52u8,
        ],
    ) {
        return "E_NPKG_NONZERO_PADDING";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x53u8, 0x45u8, 0x43u8, 0x54u8, 0x49u8, 0x4fu8, 0x4eu8, 0x5fu8, 0x48u8, 0x41u8,
            0x53u8, 0x48u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_SECTION_HASH_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x41u8, 0x52u8, 0x54u8, 0x49u8, 0x46u8, 0x41u8, 0x43u8, 0x54u8, 0x5fu8, 0x48u8,
            0x41u8, 0x53u8, 0x48u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8,
            0x48u8,
        ],
    ) {
        return "E_NPKG_ARTIFACT_HASH_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x42u8, 0x41u8, 0x44u8, 0x5fu8, 0x53u8, 0x59u8, 0x4du8, 0x42u8, 0x4fu8, 0x4cu8,
        ],
    ) || slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x53u8, 0x59u8, 0x4du8, 0x42u8, 0x4fu8, 0x4cu8, 0x5fu8, 0x46u8, 0x4fu8, 0x52u8,
            0x47u8, 0x45u8, 0x44u8,
        ],
    ) {
        return "E_NPKG_BAD_SYMBOL";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x44u8, 0x55u8, 0x50u8, 0x4cu8, 0x49u8, 0x43u8, 0x41u8, 0x54u8, 0x45u8, 0x5fu8,
            0x53u8, 0x59u8, 0x4du8, 0x42u8, 0x4fu8, 0x4cu8,
        ],
    ) {
        return "E_NPKG_DUPLICATE_SYMBOL";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x55u8, 0x4eu8, 0x4bu8, 0x4eu8, 0x4fu8, 0x57u8, 0x4eu8, 0x5fu8, 0x49u8, 0x53u8,
            0x41u8,
        ],
    ) {
        return "E_NPKG_UNKNOWN_ISA";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x49u8, 0x4eu8, 0x56u8, 0x41u8, 0x4cu8, 0x49u8, 0x44u8, 0x5fu8, 0x46u8, 0x41u8,
            0x54u8,
        ],
    ) {
        return "E_NPKG_INVALID_FAT";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x44u8, 0x55u8, 0x50u8, 0x4cu8, 0x49u8, 0x43u8, 0x41u8, 0x54u8, 0x45u8, 0x5fu8,
            0x49u8, 0x53u8, 0x41u8, 0x5fu8, 0x50u8, 0x52u8, 0x4fu8, 0x46u8, 0x49u8, 0x4cu8, 0x45u8,
        ],
    ) {
        return "E_NPKG_DUPLICATE_ISA";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x53u8, 0x4cu8, 0x49u8, 0x43u8, 0x45u8, 0x5fu8, 0x48u8, 0x41u8, 0x53u8, 0x48u8,
            0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_SLICE_HASH_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x53u8, 0x50u8, 0x45u8, 0x43u8, 0x5fu8, 0x49u8, 0x44u8, 0x5fu8, 0x4du8, 0x49u8,
            0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_IDENTITY_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x45u8, 0x58u8, 0x45u8, 0x43u8, 0x5fu8, 0x54u8, 0x45u8, 0x58u8, 0x54u8, 0x5fu8,
            0x48u8, 0x41u8, 0x53u8, 0x48u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8,
            0x43u8, 0x48u8,
        ],
    ) {
        return "E_NPKG_EXEC_TEXT_MISMATCH";
    }
    if slices_equal(
        core_code,
        &[
            0x45u8, 0x5fu8, 0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x5fu8, 0x43u8, 0x4fu8, 0x52u8, 0x45u8,
            0x5fu8, 0x4cu8, 0x4du8, 0x53u8, 0x5fu8, 0x53u8, 0x49u8, 0x47u8, 0x4eu8, 0x41u8, 0x54u8,
            0x55u8, 0x52u8, 0x45u8, 0x5fu8, 0x49u8, 0x4eu8, 0x56u8, 0x41u8, 0x4cu8, 0x49u8, 0x44u8,
        ],
    ) {
        return "E_NPKG_APPROVAL_INVALID";
    }
    "E_NPKG_BAD_SYMBOL"
}

/// Verus-verified computation of uncovered bytes in `[0, len)` over `(offset, size)` spans,
/// sorting `spans` in-place in ascending order of `(offset, size)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(spans)@.len() == old(spans)@.len(),
            res <= len,
    )
)]
pub fn compute_uncovered_span_bytes(len: u64, spans: &mut [(u32, u32)]) -> u64 {
    let mut si: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                spans@.len() == old(spans)@.len(),
                spans@.len() == 0 || (1 <= si <= spans@.len()),
            decreases if si < spans@.len() { spans@.len() - si } else { 0 },
        )
    )]
    while si < spans.len() {
        let cur = spans[si];
        let mut j: usize = si;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    spans@.len() == old(spans)@.len(),
                    0 <= j <= si < spans@.len(),
                decreases j,
            )
        )]
        while j > 0usize {
            let prev = spans[j - 1usize];
            if cur.0 < prev.0 || (cur.0 == prev.0 && cur.1 < prev.1) {
                spans[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        spans[j] = cur;
        si = si + 1;
    }

    let mut covered: u64 = 0u64;
    let mut hi: u64 = 0u64;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                spans@.len() == old(spans)@.len(),
                0 <= i <= spans@.len(),
                covered <= hi,
                hi <= len,
            decreases spans@.len() - i,
        )
    )]
    while i < spans.len() {
        let pair = spans[i];
        let o: u64 = pair.0 as u64;
        let sz: u64 = pair.1 as u64;
        let a: u64 = if o < len { o } else { len };
        let sum_raw: u64 = a.saturating_add(sz);
        let e: u64 = if sum_raw < len { sum_raw } else { len };
        let start: u64 = if a > hi { a } else { hi };
        if e > start {
            covered = covered + (e - start);
        }
        if e > hi {
            hi = e;
        }
        i = i + 1;
    }
    len - covered
}

/// Verus-verified `.npkg` section offset alignment gate (`offs = [symtab_off, metadata_off,
/// witness_len, witness_off, approval_len, approval_off]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    (symtab_count == 0u32 || offs[0] == WITNESS_NPKG_HEADER_SIZE)
                    && offs[1] % NPKG_SECTION_ALIGN == 0u64
                    && (offs[2] == 0u64 || offs[3] % NPKG_SECTION_ALIGN == 0u64)
                    && (offs[4] == 0u64 || offs[5] % NPKG_SECTION_ALIGN == 0u64),
                Err(e) => e == CoreWitnessVerifyError::UnalignedSection,
            },
    )
)]
pub fn verify_npkg_section_alignment(
    symtab_count: u32,
    offs: [u64; 6],
) -> Result<(), CoreWitnessVerifyError> {
    if (symtab_count != 0u32 && offs[0] != WITNESS_NPKG_HEADER_SIZE)
        || offs[1] % NPKG_SECTION_ALIGN != 0u64
        || (offs[2] != 0u64 && offs[3] % NPKG_SECTION_ALIGN != 0u64)
        || (offs[4] != 0u64 && offs[5] % NPKG_SECTION_ALIGN != 0u64)
    {
        return Err(CoreWitnessVerifyError::UnalignedSection);
    }
    Ok(())
}

/// Verus-verified combined `.npkg` section offset alignment and metadata JSON identity gate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_header_and_metadata(
    symtab_count: u32,
    offs: [u64; 6],
    meta: &[u8],
    ids: [&[u8; 32]; 3],
) -> Result<Option<u64>, CoreWitnessVerifyError> {
    match verify_npkg_section_alignment(symtab_count, offs) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    parse_npkg_metadata_json(meta, ids[0usize], ids[1usize], ids[2usize])
}

/// Verus-verified single-ELF `.npkg` container flag and ISA-match precheck.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    tisa_matches_all
                    && (flags & FLAG_ELF_DYN) != 0u32
                    && (flags & FLAG_HAS_EXEC_TEXT) != 0u32
                    && exec_text_len > 0usize,
                Err(e) =>
                    e == CoreWitnessVerifyError::IsaSliceNotFound
                    || e == CoreWitnessVerifyError::UnsupportedElfKind
                    || e == CoreWitnessVerifyError::ExecTextMismatch,
            },
    )
)]
pub fn verify_npkg_single_elf_flags(
    flags: u32,
    exec_text_len: usize,
    tisa_matches_all: bool,
) -> Result<(), CoreWitnessVerifyError> {
    if !tisa_matches_all {
        return Err(CoreWitnessVerifyError::IsaSliceNotFound);
    }
    if (flags & FLAG_ELF_DYN) == 0u32 {
        return Err(CoreWitnessVerifyError::UnsupportedElfKind);
    }
    if (flags & FLAG_HAS_EXEC_TEXT) == 0u32 || exec_text_len == 0usize {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    Ok(())
}

/// Verus-verified symbol-count cap and overflow-safe `[off, off + sz) ⊆ [0, exec_text_len]` check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s, e)) =>
                    (current_sym_count as u64) < WITNESS_NPKG_MAX_SYMBOLS
                    && s == off as usize
                    && e == (off as usize) + (sz as usize)
                    && s <= e
                    && e <= exec_text_len,
                Err(e) =>
                    e == CoreWitnessVerifyError::TooManySymbols
                    || e == CoreWitnessVerifyError::BadSymbol
                    || e == CoreWitnessVerifyError::SymtabMismatch,
            },
    )
)]
pub fn validate_npkg_slice_span(
    current_sym_count: usize,
    off: u32,
    sz: u32,
    exec_text_len: usize,
    is_fat: bool,
) -> Result<(usize, usize), CoreWitnessVerifyError> {
    if (current_sym_count as u64) >= WITNESS_NPKG_MAX_SYMBOLS {
        return Err(CoreWitnessVerifyError::TooManySymbols);
    }
    let s: usize = off as usize;
    let len_u: usize = sz as usize;
    let e: usize = match s.checked_add(len_u) {
        Some(v) => v,
        None => {
            return Err(if is_fat {
                CoreWitnessVerifyError::BadSymbol
            } else {
                CoreWitnessVerifyError::SymtabMismatch
            });
        }
    };
    if e > exec_text_len {
        return Err(if is_fat {
            CoreWitnessVerifyError::BadSymbol
        } else {
            CoreWitnessVerifyError::SymtabMismatch
        });
    }
    Ok((s, e))
}

/// Verus-verified combined single-ELF `.npkg` flag, ISA-match, ELF64 header, and NX-stack gate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_single_elf_precheck(
    flags: u32,
    exec_text_len: usize,
    tisa_matches_all: bool,
    pay: &[u8],
) -> Result<(), CoreWitnessVerifyError> {
    match verify_npkg_single_elf_flags(flags, exec_text_len, tisa_matches_all) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    verify_npkg_elf_header_and_nx_stack(pay)
}

/// Verus-verified `.npkg` single-ELF `.text` exact byte parity & metadata `text_vaddr` check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    spec_bytes_eq(ex@, pf_x@)
                    && match text_vaddr {
                        Some(tv) => tv == p_vaddr,
                        None => true,
                    },
                Err(e) =>
                    e == CoreWitnessVerifyError::ExecTextMismatch
                    || e == CoreWitnessVerifyError::MetadataIdMismatch,
            },
    )
)]
pub fn verify_npkg_single_elf_match(
    ex: &[u8],
    pf_x: &[u8],
    text_vaddr: Option<u64>,
    p_vaddr: u64,
) -> Result<(), CoreWitnessVerifyError> {
    if !slices_equal(ex, pf_x) {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    if let Some(tv) = text_vaddr {
        if tv != p_vaddr {
            return Err(CoreWitnessVerifyError::MetadataIdMismatch);
        }
    }
    Ok(())
}

/// Verus-verified `#![no_std]` `.npkg` slice symbol filter, duplicate guard, BLAKE3 slice
/// hashing, ELF dynamic-symbol bijection parity, raw-payload zero-gap coverage, and offset sort.
///
/// Tuple formats:
/// - `flat`: `(name, isa, exec_offset, size_bytes)`
/// - `elf`: `(name, b3, size_bytes, vaddr)`
/// - `out`: `(flat_idx, off, sz, vaddr, b3)`
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(cnt) =>
                    cnt > 0
                    && cnt <= old(out)@.len()
                    && (cnt as u64) <= WITNESS_NPKG_MAX_SYMBOLS
                    && (forall|k: int|
                        0 <= k < cnt as int ==> (#[trigger] final(out)@[k]).0 < flat@.len()),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_slice_symbols(
    flat: &[(&[u8], &[u8], u32, u32)],
    ex: &[u8],
    fisa: Option<&[u8]>,
    elf: Option<(&[(&[u8], [u8; 32], usize, u64)], Option<u64>)>,
    raw_pay: Option<&[u8]>,
    out: &mut [(usize, u32, u32, u64, [u8; 32])],
) -> Result<usize, CoreWitnessVerifyError> {
    let is_f = fisa.is_some();
    let mut cnt: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= flat@.len(),
                cnt <= out@.len(),
                out@.len() == old(out)@.len(),
                (cnt as u64) <= WITNESS_NPKG_MAX_SYMBOLS,
                forall|k: int| 0 <= k < cnt as int ==> (#[trigger] out@[k]).0 < flat@.len(),
            decreases flat@.len() - i,
        )
    )]
    while i < flat.len() {
        let sym = flat[i];
        let keep = match fisa {
            Some(r) => slices_equal(sym.1, r),
            None => true,
        };
        if keep {
            let (s, e) = match validate_npkg_slice_span(cnt, sym.2, sym.3, ex.len(), is_f) {
                Ok(p) => p,
                Err(err) => return Err(err),
            };
            let mut dj: usize = 0usize;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        0 <= dj <= cnt,
                        cnt <= out@.len(),
                        out@.len() == old(out)@.len(),
                        forall|k: int| 0 <= k < cnt as int ==> (#[trigger] out@[k]).0 < flat@.len(),
                    decreases cnt - dj,
                )
            )]
            while dj < cnt {
                if slices_equal(flat[out[dj].0].0, sym.0) {
                    return Err(CoreWitnessVerifyError::DuplicateSymbol);
                }
                dj = dj + 1;
            }
            let (_, ext) = ex.split_at(s);
            let (slice, _) = ext.split_at(e - s);
            let mut h = Blake3HasherNoStd::new();
            h.update(slice);
            let sb3 = h.finalize();
            let va: u64 = match elf {
                Some((em, tva)) => {
                    let mut found: Option<usize> = None;
                    let mut ei: usize = 0usize;
                    #[cfg_attr(
                        verus_keep_ghost,
                        verus_spec(
                            invariant
                                0 <= ei <= em@.len(),
                                match found { Some(idx) => idx < em@.len(), None => true },
                            decreases em@.len() - ei,
                        )
                    )]
                    while ei < em.len() {
                        if slices_equal(em[ei].0, sym.0) {
                            found = Some(ei);
                            break;
                        }
                        ei = ei + 1;
                    }
                    let idx = match found {
                        Some(k) => k,
                        None => return Err(CoreWitnessVerifyError::SymtabMismatch),
                    };
                    let ee = em[idx];
                    match verify_npkg_elf_symbol_match(
                        sym.2,
                        sym.3 as usize,
                        ee.2,
                        ee.3,
                        tva,
                        &sb3,
                        &ee.1,
                    ) {
                        Ok(()) => {}
                        Err(err) => return Err(err),
                    }
                    ee.3
                }
                None => sym.2 as u64,
            };
            if cnt >= out.len() {
                return Err(CoreWitnessVerifyError::TooManySymbols);
            }
            out[cnt] = (i, sym.2, sym.3, va, sb3);
            cnt = cnt + 1;
        }
        i = i + 1;
    }
    if cnt == 0usize {
        return Err(if is_f {
            CoreWitnessVerifyError::IsaSliceNotFound
        } else {
            CoreWitnessVerifyError::SymtabMismatch
        });
    }
    let mut si: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                1 <= si <= cnt,
                cnt <= out@.len(),
                out@.len() == old(out)@.len(),
                forall|k: int| 0 <= k < cnt as int ==> (#[trigger] out@[k]).0 < flat@.len(),
            decreases cnt - si,
        )
    )]
    while si < cnt {
        let cur = out[si];
        let mut j: usize = si;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    0 <= j <= si < cnt,
                    cnt <= out@.len(),
                    out@.len() == old(out)@.len(),
                    cur.0 < flat@.len(),
                    forall|k: int| 0 <= k < cnt as int ==> (#[trigger] out@[k]).0 < flat@.len(),
                decreases j,
            )
        )]
        while j > 0usize {
            let prev = out[j - 1usize];
            if cur.1 < prev.1 || (cur.1 == prev.1 && cur.2 < prev.2) {
                out[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        out[j] = cur;
        si = si + 1;
    }

    match elf {
        Some((em, _)) => {
            if cnt != em.len() {
                return Err(CoreWitnessVerifyError::SymtabMismatch);
            }
        }
        None => {
            if let Some(pay) = raw_pay {
                let first = out[0usize];
                let base: usize = first.1 as usize;
                let mut hi: usize = match base.checked_add(first.2 as usize) {
                    Some(v) => v,
                    None => return Err(CoreWitnessVerifyError::ExecTextMismatch),
                };
                if hi > ex.len() {
                    return Err(CoreWitnessVerifyError::ExecTextMismatch);
                }
                let mut has_gap: bool = false;
                let mut gi: usize = 1usize;
                #[cfg_attr(
                    verus_keep_ghost,
                    verus_spec(
                        invariant
                            1 <= gi <= cnt,
                            cnt <= out@.len(),
                            out@.len() == old(out)@.len(),
                            base <= hi <= ex@.len(),
                            forall|k: int| 0 <= k < cnt as int ==> (#[trigger] out@[k]).0 < flat@.len(),
                        decreases cnt - gi,
                    )
                )]
                while gi < cnt {
                    let cur = out[gi];
                    let cs: usize = cur.1 as usize;
                    let ce: usize = match cs.checked_add(cur.2 as usize) {
                        Some(v) => v,
                        None => return Err(CoreWitnessVerifyError::ExecTextMismatch),
                    };
                    if cs < base || ce > ex.len() {
                        return Err(CoreWitnessVerifyError::ExecTextMismatch);
                    }
                    if cs > hi {
                        has_gap = true;
                    }
                    if ce > hi {
                        hi = ce;
                    }
                    gi = gi + 1;
                }
                let slen = hi - base;
                if slen != pay.len() {
                    return Err(CoreWitnessVerifyError::ExecTextMismatch);
                }
                let (_, tail) = ex.split_at(base);
                let (region, _) = tail.split_at(slen);
                if !slices_equal(region, pay) {
                    return Err(CoreWitnessVerifyError::ExecTextMismatch);
                }
                if has_gap {
                    return Err(CoreWitnessVerifyError::UnverifiedExecBytes);
                }
            }
        }
    }
    Ok(cnt)
}

/// Verus-verified `.npkg` symbol-vs-ELF export entry parity check (offset, size, and BLAKE3 digest).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    (match text_vaddr {
                        Some(tv) => elf_vaddr >= tv && elf_vaddr - tv == off as u64,
                        None => true,
                    })
                    && sz == elf_size
                    && spec_bytes_eq(sym_b3@, elf_b3@),
                Err(e) =>
                    e == CoreWitnessVerifyError::SymtabMismatch
                    || e == CoreWitnessVerifyError::ExecTextMismatch,
            },
    )
)]
pub fn verify_npkg_elf_symbol_match(
    off: u32,
    sz: usize,
    elf_size: usize,
    elf_vaddr: u64,
    text_vaddr: Option<u64>,
    sym_b3: &[u8; 32],
    elf_b3: &[u8; 32],
) -> Result<(), CoreWitnessVerifyError> {
    let off_ok = match text_vaddr {
        Some(tv) => match elf_vaddr.checked_sub(tv) {
            Some(diff) => diff == (off as u64),
            None => false,
        },
        None => true,
    };
    if !off_ok || sz != elf_size {
        return Err(CoreWitnessVerifyError::SymtabMismatch);
    }
    if !slices_equal(sym_b3, elf_b3) {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    Ok(())
}

/// Verus-verified raw fat-slice payload byte-equality & zero-gap coverage check over
/// pre-sorted `(start, end)` spans in `ex`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => sorted_spans@.len() > 0,
                Err(e) =>
                    e == CoreWitnessVerifyError::ExecTextMismatch
                    || e == CoreWitnessVerifyError::UnverifiedExecBytes,
            },
    )
)]
pub fn verify_npkg_raw_payload_spans(
    ex: &[u8],
    pay: &[u8],
    sorted_spans: &[(usize, usize)],
) -> Result<(), CoreWitnessVerifyError> {
    if sorted_spans.len() == 0usize {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    let first = sorted_spans[0usize];
    if first.0 > first.1 || first.1 > ex.len() {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    let base: usize = first.0;
    let mut hi: usize = first.1;
    let mut has_gap: bool = false;
    let mut i: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                1 <= i <= sorted_spans@.len(),
                base <= hi,
                hi <= ex@.len(),
            decreases sorted_spans@.len() - i,
        )
    )]
    while i < sorted_spans.len() {
        let cur = sorted_spans[i];
        if cur.0 < base || cur.0 > cur.1 || cur.1 > ex.len() {
            return Err(CoreWitnessVerifyError::ExecTextMismatch);
        }
        if cur.0 > hi {
            has_gap = true;
        }
        if cur.1 > hi {
            hi = cur.1;
        }
        i = i + 1;
    }
    let slice_len = hi - base;
    if slice_len != pay.len() {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    let (_, tail) = ex.split_at(base);
    let (region, _) = tail.split_at(slice_len);
    if !slices_equal(region, pay) {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    if has_gap {
        return Err(CoreWitnessVerifyError::UnverifiedExecBytes);
    }
    Ok(())
}

/// Verus-verified `.npkg` approval identity & artifact digest binding check
/// (`cv_ids = [sp0, ct0, ab0, ar0, aso]`, `ap_ids = [ap_sp, ap_ct, ap_ab, ap_so]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    spec_bytes_eq(cv_ids[0]@, ap_ids[0]@)
                    && spec_bytes_eq(cv_ids[1]@, ap_ids[1]@)
                    && spec_bytes_eq(cv_ids[2]@, ap_ids[2]@)
                    && spec_bytes_eq(cv_ids[4]@, ap_ids[3]@)
                    && (is_fat || spec_bytes_eq(cv_ids[3]@, ap_ids[3]@)),
                Err(e) =>
                    e == CoreWitnessVerifyError::IdentityMismatch
                    || e == CoreWitnessVerifyError::ArtifactHashMismatch,
            },
    )
)]
pub fn verify_npkg_approval_identity_binding(
    cv_ids: [&[u8; 32]; 5],
    ap_ids: [&[u8; 32]; 4],
    is_fat: bool,
) -> Result<(), CoreWitnessVerifyError> {
    if !slices_equal(cv_ids[0], ap_ids[0])
        || !slices_equal(cv_ids[1], ap_ids[1])
        || !slices_equal(cv_ids[2], ap_ids[2])
    {
        return Err(CoreWitnessVerifyError::IdentityMismatch);
    }
    if !slices_equal(cv_ids[4], ap_ids[3]) || (!is_fat && !slices_equal(cv_ids[3], ap_ids[3])) {
        return Err(CoreWitnessVerifyError::ArtifactHashMismatch);
    }
    Ok(())
}

/// Verus-verified combined keyless symbol-receipt-bundle header, container-identity, and
/// canonical BLAKE3 digest verification (`hdr = [schema, sp, ct, ab, so, bundle_b3, sig_kind,
/// lms_sig]`, `cv_ids = [cv_sp, cv_ct, cv_ab, cv_ar, aso]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(entries)@.len() == old(entries)@.len(),
            match res {
                Ok(_) =>
                    spec_is_lowercase_hex64(hdr[5]@)
                    && spec_bytes_eq(hdr[0]@, WITNESS_BUNDLE_SCHEMA_BYTES@)
                    && old(entries)@.len() > 0
                    && spec_bytes_eq(hdr[6]@, WITNESS_SIG_KIND_NONE_BYTES@)
                    && hdr[7]@.len() == 0,
                Err(_) => true,
            },
    )
)]
pub fn verify_keyless_bundle_and_digest(
    hdr: [&[u8]; 8],
    cv_ids: [&[u8; 32]; 5],
    is_fat: bool,
    entries: &mut [([&[u8]; 8], bool)],
) -> Result<[u8; 32], CoreWitnessVerifyError> {
    if !is_valid_lowercase_hex64(hdr[5])
        || !is_valid_lowercase_hex64(hdr[1])
        || !is_valid_lowercase_hex64(hdr[2])
        || !is_valid_lowercase_hex64(hdr[3])
        || !is_valid_lowercase_hex64(hdr[4])
    {
        return Err(CoreWitnessVerifyError::InvalidHex);
    }
    if !slices_equal(hdr[0], &WITNESS_BUNDLE_SCHEMA_BYTES) {
        return Err(CoreWitnessVerifyError::SymbolReceiptSchema);
    }
    if entries.len() == 0usize {
        return Err(CoreWitnessVerifyError::SymbolReceiptMissing);
    }
    if !slices_equal(hdr[6], &WITNESS_SIG_KIND_NONE_BYTES) || hdr[7].len() != 0usize {
        return Err(CoreWitnessVerifyError::SymbolReceiptSigUnsupported);
    }
    if !bytes_eq_hex32(hdr[1], cv_ids[0])
        || !bytes_eq_hex32(hdr[2], cv_ids[1])
        || !bytes_eq_hex32(hdr[3], cv_ids[2])
        || !bytes_eq_hex32(hdr[4], cv_ids[4])
        || (!is_fat && !slices_equal(cv_ids[3], cv_ids[4]))
    {
        return Err(CoreWitnessVerifyError::IdentityMismatch);
    }
    let rec =
        compute_symbol_receipt_bundle_digest([hdr[0], hdr[1], hdr[2], hdr[3], hdr[4]], entries);
    if !bytes_eq_hex32(hdr[5], &rec) {
        return Err(CoreWitnessVerifyError::SymbolReceiptTampered);
    }
    Ok(rec)
}

/// Parses one symbol object inside a keyless `noble-symbol-receipt-bundle/v1` `symbols` array
/// with strict `deny_unknown_fields` semantics.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= raw@.len(),
        ensures
            match res {
                Ok((end, ent)) =>
                    start < end
                    && end <= raw@.len()
                    && ent.name.0 <= ent.name.1 && ent.name.1 <= raw@.len()
                    && ent.receipt_b3.0 <= ent.receipt_b3.1 && ent.receipt_b3.1 <= raw@.len()
                    && ent.receipt_json.0 <= ent.receipt_json.1 && ent.receipt_json.1 <= raw@.len()
                    && (forall|k: int| 0 <= k < 8 ==> (#[trigger] ent.raw_fields[k]).0 <= ent.raw_fields[k].1 && ent.raw_fields[k].1 <= raw@.len()),
                Err(_) => true,
            },
    )
)]
fn parse_keyless_bundle_sym_obj(
    raw: &[u8],
    start: usize,
) -> Result<(usize, CoreKeylessSymEntry), CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::SymbolReceiptParse;
    if start >= raw.len() || raw[start] != 0x7Bu8 {
        return Err(pe);
    }
    let mut pos: usize = skip_json_ws(raw, start + 1usize);
    let mut seen: u16 = 0u16;
    let mut rf: [(usize, usize); 8] = [(0usize, 0usize); 8];
    let mut rc_json: (usize, usize) = (0usize, 0usize);
    let mut ind: bool = false;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start < pos <= raw@.len(),
                    rc_json.0 <= rc_json.1 && rc_json.1 <= raw@.len(),
                    forall|k: int| 0 <= k < 8 ==> (#[trigger] rf[k]).0 <= rf[k].1 && rf[k].1 <= raw@.len(),
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (ka, kb) = match plain_json_str_inner(raw, ks, ke, pe) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, kt) = raw.split_at(ka);
            let (key, _) = kt.split_at(kb - ka);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(pe);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve = match scan_json_value_end(raw, vs, pe) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };

            let bit: u16;
            if slices_equal(
                key,
                &[
                    0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8, 0x5fu8, 0x6eu8, 0x61u8, 0x6du8,
                    0x65u8,
                ],
            ) {
                bit = 1u16 << 0;
                rf[0usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(key, &[0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x5fu8, 0x69u8, 0x64u8])
            {
                bit = 1u16 << 1;
                rf[1usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(key, &[0x61u8, 0x62u8, 0x69u8, 0x5fu8, 0x69u8, 0x64u8]) {
                bit = 1u16 << 2;
                rf[2usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x61u8, 0x72u8, 0x74u8, 0x69u8, 0x66u8, 0x61u8, 0x63u8, 0x74u8, 0x5fu8, 0x62u8,
                    0x6cu8, 0x61u8, 0x6bu8, 0x65u8, 0x33u8,
                ],
            ) {
                bit = 1u16 << 3;
                rf[3usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x73u8, 0x74u8, 0x6du8, 0x74u8, 0x5fu8, 0x62u8, 0x6cu8, 0x61u8, 0x6bu8, 0x65u8,
                    0x33u8,
                ],
            ) {
                bit = 1u16 << 4;
                rf[4usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[0x63u8, 0x6cu8, 0x61u8, 0x69u8, 0x6du8, 0x5fu8, 0x69u8, 0x64u8],
            ) {
                bit = 1u16 << 5;
                rf[5usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x72u8, 0x65u8, 0x6cu8, 0x65u8, 0x61u8, 0x73u8, 0x65u8, 0x5fu8, 0x72u8, 0x65u8,
                    0x63u8, 0x65u8, 0x69u8, 0x70u8, 0x74u8, 0x5fu8, 0x62u8, 0x6cu8, 0x61u8, 0x6bu8,
                    0x65u8, 0x33u8,
                ],
            ) {
                bit = 1u16 << 6;
                rf[6usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x69u8, 0x6eu8, 0x64u8, 0x65u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8, 0x65u8, 0x6eu8,
                    0x74u8, 0x5fu8, 0x6bu8, 0x65u8, 0x72u8, 0x6eu8, 0x65u8, 0x6cu8, 0x5fu8, 0x76u8,
                    0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8, 0x64u8,
                ],
            ) {
                bit = 1u16 << 7;
                let (_, vt) = raw.split_at(vs);
                let (vsl, _) = vt.split_at(ve - vs);
                if slices_equal(vsl, &[0x74u8, 0x72u8, 0x75u8, 0x65u8]) {
                    ind = true;
                } else if slices_equal(vsl, &[0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8]) {
                    ind = false;
                } else {
                    return Err(pe);
                }
            } else if slices_equal(
                key,
                &[
                    0x72u8, 0x65u8, 0x6cu8, 0x65u8, 0x61u8, 0x73u8, 0x65u8, 0x5fu8, 0x72u8, 0x65u8,
                    0x63u8, 0x65u8, 0x69u8, 0x70u8, 0x74u8,
                ],
            ) {
                bit = 1u16 << 8;
                if vs >= ve || raw[vs] != 0x7Bu8 {
                    return Err(pe);
                }
                rc_json = (vs, ve);
            } else if slices_equal(
                key,
                &[
                    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x72u8, 0x65u8, 0x63u8, 0x65u8, 0x69u8, 0x70u8,
                    0x74u8, 0x5fu8, 0x73u8, 0x69u8, 0x67u8, 0x6eu8, 0x61u8, 0x74u8, 0x75u8, 0x72u8,
                    0x65u8, 0x5fu8, 0x68u8, 0x65u8, 0x78u8,
                ],
            ) {
                bit = 1u16 << 9;
                if !is_json_null_span(raw, vs, ve) {
                    rf[7usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                }
            } else if slices_equal(
                key,
                &[
                    0x6fu8, 0x70u8, 0x74u8, 0x69u8, 0x6fu8, 0x6eu8, 0x5fu8, 0x62u8, 0x5fu8, 0x65u8,
                    0x78u8, 0x70u8, 0x6fu8, 0x72u8, 0x74u8, 0x5fu8, 0x70u8, 0x61u8, 0x74u8, 0x68u8,
                ],
            ) {
                bit = 1u16 << 10;
                if !is_json_null_span(raw, vs, ve) {
                    let _ = match plain_json_str_inner(raw, vs, ve, pe) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                }
            } else if slices_equal(
                key,
                &[
                    0x6fu8, 0x70u8, 0x74u8, 0x69u8, 0x6fu8, 0x6eu8, 0x5fu8, 0x62u8, 0x5fu8, 0x65u8,
                    0x78u8, 0x70u8, 0x6fu8, 0x72u8, 0x74u8,
                ],
            ) {
                bit = 1u16 << 11;
            } else {
                return Err(pe);
            }

            if (seen & bit) != 0u16 {
                return Err(CoreWitnessVerifyError::DuplicateJsonKey);
            }
            seen = seen | bit;
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(pe);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(pe);
            }
        }
    }
    if pos >= raw.len() || raw[pos] != 0x7Du8 || (seen & 0x01ffu16) != 0x01ffu16 {
        return Err(pe);
    }
    let sig_empty = rf[7usize].0 == rf[7usize].1;
    Ok((
        pos + 1usize,
        CoreKeylessSymEntry {
            name: rf[0usize],
            spec_id: [0u8; 32],
            abi_id: [0u8; 32],
            artifact_b3: [0u8; 32],
            stmt_b3: [0u8; 32],
            claim_id: [0u8; 32],
            receipt_b3: rf[6usize],
            receipt_json: rc_json,
            raw_fields: rf,
            ind,
            sig_empty,
        },
    ))
}

/// Verus-verified `#![no_std]` strict JSON parser, canonical sorted BLAKE3 bundle digest
/// verifier, and duplicate/hex validator for keyless `noble-symbol-receipt-bundle/v1` payloads.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(p) =>
                    p.sym_count > 0
                    && p.sym_count <= old(out)@.len()
                    && (p.sym_count as u64) <= WITNESS_NPKG_MAX_SYMBOLS
                    && (forall|k: int|
                        0 <= k < p.sym_count as int
                            ==> (#[trigger] final(out)@[k]).name.0 <= final(out)@[k].name.1
                                && final(out)@[k].name.1 <= raw@.len()
                                && final(out)@[k].receipt_b3.0 <= final(out)@[k].receipt_b3.1
                                && final(out)@[k].receipt_b3.1 <= raw@.len()
                                && final(out)@[k].receipt_json.0 <= final(out)@[k].receipt_json.1
                                && final(out)@[k].receipt_json.1 <= raw@.len()),
                Err(_) => true,
            },
    )
)]
pub fn parse_keyless_bundle_json(
    raw: &[u8],
    cv_ids: [&[u8; 32]; 5],
    is_fat: bool,
    out: &mut [CoreKeylessSymEntry],
) -> Result<CoreParsedKeylessBundle, CoreWitnessVerifyError> {
    let pe = CoreWitnessVerifyError::SymbolReceiptParse;
    let obj_start = match validate_strict_json_object_root(raw, CoreWitnessVerifyError::WitnessInvalid)
    {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos: usize = skip_json_ws(raw, obj_start);
    let mut seen: u16 = 0u16;
    let mut hdr: [(usize, usize); 8] = [(0usize, 0usize); 8];
    let mut sym_count: usize = 0usize;

    if pos < raw.len() && raw[pos] != 0x7Du8 {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    pos <= raw@.len(),
                    out@.len() == old(out)@.len(),
                    sym_count <= out@.len(),
                    (sym_count as u64) <= WITNESS_NPKG_MAX_SYMBOLS,
                    forall|k: int| 0 <= k < 8 ==> (#[trigger] hdr[k]).0 <= hdr[k].1 && hdr[k].1 <= raw@.len(),
                    forall|k: int|
                        0 <= k < sym_count as int
                            ==> (#[trigger] out@[k]).name.0 <= out@[k].name.1
                                && out@[k].name.1 <= raw@.len()
                                && out@[k].receipt_b3.0 <= out@[k].receipt_b3.1
                                && out@[k].receipt_b3.1 <= raw@.len()
                                && out@[k].receipt_json.0 <= out@[k].receipt_json.1
                                && out@[k].receipt_json.1 <= raw@.len()
                                && (forall|j: int|
                                    0 <= j < 8
                                        ==> (#[trigger] out@[k].raw_fields[j]).0
                                            <= out@[k].raw_fields[j].1
                                            && out@[k].raw_fields[j].1 <= raw@.len()),
                decreases raw@.len() - pos,
            )
        )]
        while pos < raw.len() {
            let ks = pos;
            let ke = match scan_json_string_end(raw, ks) {
                Ok(v) => v,
                Err(_) => return Err(pe),
            };
            let (ka, kb) = match plain_json_str_inner(raw, ks, ke, pe) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, kt) = raw.split_at(ka);
            let (key, _) = kt.split_at(kb - ka);
            pos = skip_json_ws(raw, ke);
            if pos >= raw.len() || raw[pos] != 0x3Au8 {
                return Err(pe);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            let vs = pos;
            let ve: usize;
            let bit: u16;
            if slices_equal(key, &[0x73u8, 0x63u8, 0x68u8, 0x65u8, 0x6du8, 0x61u8]) {
                bit = 1u16 << 0;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[0usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(key, &[0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x5fu8, 0x69u8, 0x64u8])
            {
                bit = 1u16 << 1;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[1usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x63u8, 0x6fu8, 0x6eu8, 0x74u8, 0x72u8, 0x61u8, 0x63u8, 0x74u8, 0x5fu8, 0x69u8,
                    0x64u8,
                ],
            ) {
                bit = 1u16 << 2;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[2usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(key, &[0x61u8, 0x62u8, 0x69u8, 0x5fu8, 0x69u8, 0x64u8]) {
                bit = 1u16 << 3;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[3usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[0x73u8, 0x6fu8, 0x5fu8, 0x62u8, 0x6cu8, 0x61u8, 0x6bu8, 0x65u8, 0x33u8],
            ) {
                bit = 1u16 << 4;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[4usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x62u8, 0x75u8, 0x6eu8, 0x64u8, 0x6cu8, 0x65u8, 0x5fu8, 0x62u8, 0x6cu8, 0x61u8,
                    0x6bu8, 0x65u8, 0x33u8,
                ],
            ) {
                bit = 1u16 << 5;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[5usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x73u8, 0x69u8, 0x67u8, 0x6eu8, 0x61u8, 0x74u8, 0x75u8, 0x72u8, 0x65u8, 0x5fu8,
                    0x6bu8, 0x69u8, 0x6eu8, 0x64u8,
                ],
            ) {
                bit = 1u16 << 6;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[6usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[
                    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x73u8, 0x69u8, 0x67u8, 0x6eu8, 0x61u8, 0x74u8,
                    0x75u8, 0x72u8, 0x65u8, 0x5fu8, 0x68u8, 0x65u8, 0x78u8,
                ],
            ) {
                bit = 1u16 << 7;
                ve = match scan_json_value_end(raw, vs, pe) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                hdr[7usize] = match plain_json_str_inner(raw, vs, ve, pe) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            } else if slices_equal(
                key,
                &[0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8, 0x73u8],
            ) {
                bit = 1u16 << 8;
                if vs >= raw.len() || raw[vs] != 0x5Bu8 {
                    return Err(pe);
                }
                let mut ap = skip_json_ws(raw, vs + 1usize);
                if ap < raw.len() && raw[ap] != 0x5Du8 {
                    #[cfg_attr(
                        verus_keep_ghost,
                        verus_spec(
                            invariant
                                vs < ap <= raw@.len(),
                                out@.len() == old(out)@.len(),
                                sym_count <= out@.len(),
                                (sym_count as u64) <= WITNESS_NPKG_MAX_SYMBOLS,
                                forall|k: int|
                                    0 <= k < sym_count as int
                                        ==> (#[trigger] out@[k]).name.0 <= out@[k].name.1
                                            && out@[k].name.1 <= raw@.len()
                                            && out@[k].receipt_b3.0 <= out@[k].receipt_b3.1
                                            && out@[k].receipt_b3.1 <= raw@.len()
                                            && out@[k].receipt_json.0 <= out@[k].receipt_json.1
                                            && out@[k].receipt_json.1 <= raw@.len()
                                            && (forall|j: int|
                                                0 <= j < 8
                                                    ==> (#[trigger] out@[k].raw_fields[j]).0
                                                        <= out@[k].raw_fields[j].1
                                                        && out@[k].raw_fields[j].1 <= raw@.len()),
                            decreases raw@.len() - ap,
                        )
                    )]
                    while ap < raw.len() {
                        let (end_o, ent) = match parse_keyless_bundle_sym_obj(raw, ap) {
                            Ok(p) => p,
                            Err(e) => return Err(e),
                        };
                        if (sym_count as u64) >= WITNESS_NPKG_MAX_SYMBOLS || sym_count >= out.len() {
                            return Err(CoreWitnessVerifyError::TooManySymbols);
                        }
                        out[sym_count] = ent;
                        sym_count = sym_count + 1;
                        ap = skip_json_ws(raw, end_o);
                        if ap >= raw.len() {
                            return Err(pe);
                        }
                        if raw[ap] == 0x2Cu8 {
                            ap = skip_json_ws(raw, ap + 1usize);
                        } else if raw[ap] == 0x5Du8 {
                            break;
                        } else {
                            return Err(pe);
                        }
                    }
                }
                if ap >= raw.len() || raw[ap] != 0x5Du8 {
                    return Err(pe);
                }
                ve = ap + 1usize;
            } else {
                return Err(pe);
            }

            if (seen & bit) != 0u16 {
                return Err(CoreWitnessVerifyError::DuplicateJsonKey);
            }
            seen = seen | bit;
            pos = skip_json_ws(raw, ve);
            if pos >= raw.len() {
                return Err(pe);
            }
            if raw[pos] == 0x2Cu8 {
                pos = skip_json_ws(raw, pos + 1usize);
            } else if raw[pos] == 0x7Du8 {
                break;
            } else {
                return Err(pe);
            }
        }
    }
    if pos >= raw.len() || raw[pos] != 0x7Du8 || seen != 0x01ffu16 {
        return Err(pe);
    }

    let (_, h0t) = raw.split_at(hdr[0usize].0);
    let (h0, _) = h0t.split_at(hdr[0usize].1 - hdr[0usize].0);
    let (_, h1t) = raw.split_at(hdr[1usize].0);
    let (h1, _) = h1t.split_at(hdr[1usize].1 - hdr[1usize].0);
    let (_, h2t) = raw.split_at(hdr[2usize].0);
    let (h2, _) = h2t.split_at(hdr[2usize].1 - hdr[2usize].0);
    let (_, h3t) = raw.split_at(hdr[3usize].0);
    let (h3, _) = h3t.split_at(hdr[3usize].1 - hdr[3usize].0);
    let (_, h4t) = raw.split_at(hdr[4usize].0);
    let (h4, _) = h4t.split_at(hdr[4usize].1 - hdr[4usize].0);
    let (_, h5t) = raw.split_at(hdr[5usize].0);
    let (h5, _) = h5t.split_at(hdr[5usize].1 - hdr[5usize].0);
    let (_, h6t) = raw.split_at(hdr[6usize].0);
    let (h6, _) = h6t.split_at(hdr[6usize].1 - hdr[6usize].0);
    let (_, h7t) = raw.split_at(hdr[7usize].0);
    let (h7, _) = h7t.split_at(hdr[7usize].1 - hdr[7usize].0);

    if !is_valid_lowercase_hex64(h5)
        || !is_valid_lowercase_hex64(h1)
        || !is_valid_lowercase_hex64(h2)
        || !is_valid_lowercase_hex64(h3)
        || !is_valid_lowercase_hex64(h4)
    {
        return Err(CoreWitnessVerifyError::InvalidHex);
    }
    if !slices_equal(h0, &WITNESS_BUNDLE_SCHEMA_BYTES) {
        return Err(CoreWitnessVerifyError::SymbolReceiptSchema);
    }
    if sym_count == 0usize {
        return Err(CoreWitnessVerifyError::SymbolReceiptMissing);
    }
    if !slices_equal(h6, &WITNESS_SIG_KIND_NONE_BYTES) || h7.len() != 0usize {
        return Err(CoreWitnessVerifyError::SymbolReceiptSigUnsupported);
    }
    if !bytes_eq_hex32(h1, cv_ids[0usize])
        || !bytes_eq_hex32(h2, cv_ids[1usize])
        || !bytes_eq_hex32(h3, cv_ids[2usize])
        || !bytes_eq_hex32(h4, cv_ids[4usize])
        || (!is_fat && !slices_equal(cv_ids[3usize], cv_ids[4usize]))
    {
        return Err(CoreWitnessVerifyError::IdentityMismatch);
    }

    // Insertion-sort `out[..sym_count]` by `symbol_name` bytes for canonical hashing & dup check.
    let mut si: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                1 <= si <= sym_count,
                sym_count <= out@.len(),
                out@.len() == old(out)@.len(),
                forall|k: int|
                    0 <= k < sym_count as int
                        ==> (#[trigger] out@[k]).name.0 <= out@[k].name.1
                            && out@[k].name.1 <= raw@.len()
                            && out@[k].receipt_b3.0 <= out@[k].receipt_b3.1
                            && out@[k].receipt_b3.1 <= raw@.len()
                            && out@[k].receipt_json.0 <= out@[k].receipt_json.1
                            && out@[k].receipt_json.1 <= raw@.len()
                            && (forall|j: int|
                                0 <= j < 8
                                    ==> (#[trigger] out@[k].raw_fields[j]).0
                                        <= out@[k].raw_fields[j].1
                                        && out@[k].raw_fields[j].1 <= raw@.len()),
            decreases sym_count - si,
        )
    )]
    while si < sym_count {
        let cur = out[si];
        let (_, ct) = raw.split_at(cur.name.0);
        let (cur_nm, _) = ct.split_at(cur.name.1 - cur.name.0);
        let mut j: usize = si;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    0 <= j <= si < sym_count,
                    sym_count <= out@.len(),
                    out@.len() == old(out)@.len(),
                    cur.name.0 <= cur.name.1 && cur.name.1 <= raw@.len(),
                    cur.receipt_b3.0 <= cur.receipt_b3.1 && cur.receipt_b3.1 <= raw@.len(),
                    cur.receipt_json.0 <= cur.receipt_json.1 && cur.receipt_json.1 <= raw@.len(),
                    forall|m: int| 0 <= m < 8 ==> (#[trigger] cur.raw_fields[m]).0 <= cur.raw_fields[m].1 && cur.raw_fields[m].1 <= raw@.len(),
                    forall|k: int|
                        0 <= k < sym_count as int
                            ==> (#[trigger] out@[k]).name.0 <= out@[k].name.1
                                && out@[k].name.1 <= raw@.len()
                                && out@[k].receipt_b3.0 <= out@[k].receipt_b3.1
                                && out@[k].receipt_b3.1 <= raw@.len()
                                && out@[k].receipt_json.0 <= out@[k].receipt_json.1
                                && out@[k].receipt_json.1 <= raw@.len()
                                && (forall|m: int|
                                    0 <= m < 8
                                        ==> (#[trigger] out@[k].raw_fields[m]).0
                                            <= out@[k].raw_fields[m].1
                                            && out@[k].raw_fields[m].1 <= raw@.len()),
                decreases j,
            )
        )]
        while j > 0usize {
            let prev = out[j - 1usize];
            let (_, pt) = raw.split_at(prev.name.0);
            let (prev_nm, _) = pt.split_at(prev.name.1 - prev.name.0);
            if bytes_lt(cur_nm, prev_nm) {
                out[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        out[j] = cur;
        si = si + 1;
    }

    // Compute canonical BLAKE3 bundle digest over sorted entries.
    let mut hasher = Blake3HasherNoStd::new();
    let nul: [u8; 1] = [0u8];
    hasher.update(&WITNESS_BUNDLE_DOMAIN_BYTES);
    hasher.update(&nul);
    hash_len_prefixed_field(&mut hasher, h0);
    hash_len_prefixed_field(&mut hasher, h1);
    hash_len_prefixed_field(&mut hasher, h2);
    hash_len_prefixed_field(&mut hasher, h3);
    hash_len_prefixed_field(&mut hasher, h4);
    let cnt_le = u64_to_le_bytes_nostd(sym_count as u64);
    hasher.update(&cnt_le);

    let mut hi_i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= hi_i <= sym_count,
                sym_count <= out@.len(),
                out@.len() == old(out)@.len(),
                forall|k: int|
                    0 <= k < sym_count as int
                        ==> (#[trigger] out@[k]).name.0 <= out@[k].name.1
                            && out@[k].name.1 <= raw@.len()
                            && out@[k].receipt_b3.0 <= out@[k].receipt_b3.1
                            && out@[k].receipt_b3.1 <= raw@.len()
                            && out@[k].receipt_json.0 <= out@[k].receipt_json.1
                            && out@[k].receipt_json.1 <= raw@.len()
                            && (forall|m: int|
                                0 <= m < 8
                                    ==> (#[trigger] out@[k].raw_fields[m]).0
                                        <= out@[k].raw_fields[m].1
                                        && out@[k].raw_fields[m].1 <= raw@.len()),
            decreases sym_count - hi_i,
        )
    )]
    while hi_i < sym_count {
        let e = out[hi_i];
        let mut fj: usize = 0usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    0 <= fj <= 8,
                    forall|m: int| 0 <= m < 8 ==> (#[trigger] e.raw_fields[m]).0 <= e.raw_fields[m].1 && e.raw_fields[m].1 <= raw@.len(),
                decreases 8 - fj,
            )
        )]
        while fj < 8usize {
            let (fa, fb) = e.raw_fields[fj];
            let (_, ft) = raw.split_at(fa);
            let (fs, _) = ft.split_at(fb - fa);
            hash_len_prefixed_field(&mut hasher, fs);
            fj = fj + 1;
        }
        let flag: [u8; 1] = [if e.ind { 1u8 } else { 0u8 }];
        hasher.update(&flag);
        hi_i = hi_i + 1;
    }
    let rec = hasher.finalize();
    if !bytes_eq_hex32(h5, &rec) {
        return Err(CoreWitnessVerifyError::SymbolReceiptTampered);
    }

    // Reject duplicate symbol names & decode/validate all per-symbol hex fields.
    let mut di: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= di <= sym_count,
                sym_count <= out@.len(),
                out@.len() == old(out)@.len(),
                forall|k: int|
                    0 <= k < sym_count as int
                        ==> (#[trigger] out@[k]).name.0 <= out@[k].name.1
                            && out@[k].name.1 <= raw@.len()
                            && out@[k].receipt_b3.0 <= out@[k].receipt_b3.1
                            && out@[k].receipt_b3.1 <= raw@.len()
                            && out@[k].receipt_json.0 <= out@[k].receipt_json.1
                            && out@[k].receipt_json.1 <= raw@.len()
                            && (forall|m: int|
                                0 <= m < 8
                                    ==> (#[trigger] out@[k].raw_fields[m]).0
                                        <= out@[k].raw_fields[m].1
                                        && out@[k].raw_fields[m].1 <= raw@.len()),
            decreases sym_count - di,
        )
    )]
    while di < sym_count {
        let mut e = out[di];
        let (na, nb) = e.name;
        if di > 0usize {
            let prev = out[di - 1usize];
            let (_, pt) = raw.split_at(prev.name.0);
            let (pnm, _) = pt.split_at(prev.name.1 - prev.name.0);
            let (_, ct) = raw.split_at(na);
            let (cnm, _) = ct.split_at(nb - na);
            if slices_equal(pnm, cnm) {
                return Err(CoreWitnessVerifyError::SymbolReceiptDuplicate);
            }
        }
        let (ta, tb) = trim_ascii_ws_span(raw, na, nb);
        if ta >= tb {
            return Err(pe);
        }
        let ie = CoreWitnessVerifyError::InvalidHex;
        let (s1a, s1b) = e.raw_fields[1usize];
        let (_, t1) = raw.split_at(s1a);
        let (x1, _) = t1.split_at(s1b - s1a);
        e.spec_id = match decode_hex32_nostd(x1, ie) {
            Ok(d) => d,
            Err(err) => return Err(err),
        };
        let (s2a, s2b) = e.raw_fields[2usize];
        let (_, t2) = raw.split_at(s2a);
        let (x2, _) = t2.split_at(s2b - s2a);
        e.abi_id = match decode_hex32_nostd(x2, ie) {
            Ok(d) => d,
            Err(err) => return Err(err),
        };
        let (s3a, s3b) = e.raw_fields[3usize];
        let (_, t3) = raw.split_at(s3a);
        let (x3, _) = t3.split_at(s3b - s3a);
        e.artifact_b3 = match decode_hex32_nostd(x3, ie) {
            Ok(d) => d,
            Err(err) => return Err(err),
        };
        let (s4a, s4b) = e.raw_fields[4usize];
        let (_, t4) = raw.split_at(s4a);
        let (x4, _) = t4.split_at(s4b - s4a);
        e.stmt_b3 = match decode_hex32_nostd(x4, ie) {
            Ok(d) => d,
            Err(err) => return Err(err),
        };
        let (s5a, s5b) = e.raw_fields[5usize];
        let (_, t5) = raw.split_at(s5a);
        let (x5, _) = t5.split_at(s5b - s5a);
        e.claim_id = match decode_hex32_nostd(x5, ie) {
            Ok(d) => d,
            Err(err) => return Err(err),
        };
        let (s6a, s6b) = e.raw_fields[6usize];
        let (_, t6) = raw.split_at(s6a);
        let (x6, _) = t6.split_at(s6b - s6a);
        if !is_valid_lowercase_hex64(x6) {
            return Err(ie);
        }
        if !e.ind {
            return Err(CoreWitnessVerifyError::SymbolReceiptUnverified);
        }
        if !e.sig_empty {
            return Err(CoreWitnessVerifyError::SymbolReceiptSigUnsupported);
        }
        if !slices_equal(&e.abi_id, cv_ids[2usize]) {
            return Err(CoreWitnessVerifyError::SymbolReceiptMismatch);
        }
        out[di] = e;
        di = di + 1;
    }

    Ok(CoreParsedKeylessBundle {
        bundle_digest: rec,
        sym_count,
    })
}

/// Verus-verified per-symbol keyless receipt entry validation gate
/// (`f = [stmt_pin_ok, axioms_ok, rec_ok]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => f[0] && f[1] && f[2],
                Err(_) => !(f[0] && f[1] && f[2]),
            },
    )
)]
pub fn verify_keyless_bundle_entry(f: [bool; 3]) -> Result<(), CoreWitnessVerifyError> {
    if !f[0usize] {
        return Err(CoreWitnessVerifyError::PinnedStmtMismatch);
    }
    if !f[1usize] {
        return Err(CoreWitnessVerifyError::ForbiddenAxiom);
    }
    if !f[2usize] {
        return Err(CoreWitnessVerifyError::SymbolReceiptMismatch);
    }
    Ok(())
}

/// Verus-verified keyless symbol-receipt-bundle completeness & replay refusal gate.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => seen_count == expected_count && !require_live_replay,
                Err(e) =>
                    e == CoreWitnessVerifyError::SymbolReceiptMissing
                    || e == CoreWitnessVerifyError::LiveReplayRequired,
            },
    )
)]
pub fn verify_keyless_bundle_complete(
    seen_count: usize,
    expected_count: usize,
    require_live_replay: bool,
) -> Result<(), CoreWitnessVerifyError> {
    if seen_count != expected_count {
        return Err(CoreWitnessVerifyError::SymbolReceiptMissing);
    }
    if require_live_replay {
        return Err(CoreWitnessVerifyError::LiveReplayRequired);
    }
    Ok(())
}

/// Verus-verified `.npkg` static auth-policy & replay-policy gate
/// (`f = [live_replay_req, approval_bound, pinned_ok, has_bundle, bundle_verified]`)
/// minting the non-forgeable [`VerifiedWitnessNpkgPolicy`] witness.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_witness_npkg_policy_valid(
                        auth_mode_code,
                        f[0],
                        f[1],
                        f[2],
                        f[3],
                        f[4],
                        symbol_count,
                        exec_text_len,
                        uncovered_text_bytes,
                    )
                    && spec_npkg_policy_auth_mode_code(w) == auth_mode_code
                    && !spec_npkg_policy_live_replay_required(w)
                    && spec_npkg_policy_symbol_count(w) == symbol_count
                    && spec_npkg_policy_exec_text_len(w) == exec_text_len
                    && spec_npkg_policy_uncovered_text_bytes(w) == uncovered_text_bytes
                    && spec_npkg_policy_static_unreplayed(w),
                Err(_) =>
                    !spec_witness_npkg_policy_valid(
                        auth_mode_code,
                        f[0],
                        f[1],
                        f[2],
                        f[3],
                        f[4],
                        symbol_count,
                        exec_text_len,
                        uncovered_text_bytes,
                    ),
            },
    )
)]
pub fn verify_witness_npkg_policy(
    auth_mode_code: u8,
    f: [bool; 5],
    symbol_count: u64,
    exec_text_len: u64,
    uncovered_text_bytes: u64,
) -> Result<VerifiedWitnessNpkgPolicy, CoreWitnessVerifyError> {
    let live_replay_required = f[0usize];
    let approval_bound = f[1usize];
    let pinned_policy_ok = f[2usize];
    let has_witness_bundle = f[3usize];
    let bundle_complete_and_verified = f[4usize];

    if auth_mode_code != NPKG_AUTH_KIND_LMS_PUBKEY
        && auth_mode_code != NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
        && auth_mode_code != NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
    {
        return Err(CoreWitnessVerifyError::AuthRequired);
    }
    if live_replay_required {
        return Err(CoreWitnessVerifyError::LiveReplayRequired);
    }
    if symbol_count == 0u64 {
        return Err(CoreWitnessVerifyError::SymtabMismatch);
    }
    if symbol_count > WITNESS_NPKG_MAX_SYMBOLS {
        return Err(CoreWitnessVerifyError::TooManySymbols);
    }
    if uncovered_text_bytes > exec_text_len {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    if auth_mode_code == NPKG_AUTH_KIND_LMS_PUBKEY && !approval_bound {
        return Err(CoreWitnessVerifyError::IdentityMismatch);
    }
    if auth_mode_code == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY {
        if !pinned_policy_ok {
            return Err(CoreWitnessVerifyError::PinnedPolicyMismatch);
        }
        if has_witness_bundle && !bundle_complete_and_verified {
            return Err(CoreWitnessVerifyError::SymbolReceiptMismatch);
        }
    }
    if auth_mode_code == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC {
        if !approval_bound {
            return Err(CoreWitnessVerifyError::IdentityMismatch);
        }
        if !pinned_policy_ok {
            return Err(CoreWitnessVerifyError::PinnedPolicyMismatch);
        }
    }
    Ok(VerifiedWitnessNpkgPolicy {
        auth_mode_code,
        live_replay_required: false,
        symbol_count,
        exec_text_len,
        uncovered_text_bytes,
        static_unreplayed: true,
    })
}

/// Verus-verified `.npkg` v3 container magic detector (`b"NPKG\x03\x00\x00\x00"`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (bytes@.len() >= 8 && spec_bytes_eq(bytes@.subrange(0, 8), NPKG_MAGIC_V3@)),
    )
)]
pub fn is_npkg_v3_magic(bytes: &[u8]) -> bool {
    if bytes.len() < 8usize {
        return false;
    }
    let (head, _) = bytes.split_at(8usize);
    slices_equal(head, &NPKG_MAGIC_V3)
}

/// Verus-verified `.npkg` v3 status classifier.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (spec_verified ==> res == ok_status)
            && (!spec_verified && statement_bound
                ==> res == NPKG_REPLAYED_STATEMENT_ONLY_STATUS)
            && (!spec_verified && !statement_bound ==> res == NPKG_REPLAYED_UNBOUND_STATUS),
    )
)]
pub const fn v3_witness_status(
    spec_verified: bool,
    statement_bound: bool,
    ok_status: &'static str,
) -> &'static str {
    if spec_verified {
        ok_status
    } else if statement_bound {
        NPKG_REPLAYED_STATEMENT_ONLY_STATUS
    } else {
        NPKG_REPLAYED_UNBOUND_STATUS
    }
}

/// Verus-verified production-release LMS key custody check forbidding dev/CI keys.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => !(is_production_release && is_dev_key),
                Err(e) => e == CoreWitnessVerifyError::DevKeyForbidden
                    && is_production_release
                    && is_dev_key,
            },
    )
)]
pub fn verify_v3_release_key_custody(
    is_production_release: bool,
    is_dev_key: bool,
) -> Result<(), CoreWitnessVerifyError> {
    if is_production_release && is_dev_key {
        return Err(CoreWitnessVerifyError::DevKeyForbidden);
    }
    Ok(())
}

/// Verus-verified safe `NLD1` path-component validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => spec_safe_nld1_path_component(bytes@),
                Err(e) => e == CoreWitnessVerifyError::InvalidPathComponent
                    && !spec_safe_nld1_path_component(bytes@),
            },
    )
)]
pub fn validate_safe_nld1_path_component(bytes: &[u8]) -> Result<(), CoreWitnessVerifyError> {
    let n: usize = bytes.len();
    if n == 0usize {
        return Err(CoreWitnessVerifyError::InvalidPathComponent);
    }
    if n == 1usize && bytes[0usize] == 0x2Eu8 {
        return Err(CoreWitnessVerifyError::InvalidPathComponent);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                n == bytes@.len(),
                0 <= i <= n,
                forall|j: int| 0 <= j < i as int ==> spec_is_safe_path_byte(#[trigger] bytes@[j]),
                forall|j: int|
                    0 <= j && j + 1 < i as int
                        ==> !(#[trigger] bytes@[j] == 0x2Eu8 && bytes@[j + 1] == 0x2Eu8),
            decreases n - i,
        )
    )]
    while i < n {
        let b = bytes[i];
        let ok = (0x30u8 <= b && b <= 0x39u8)
            || (0x41u8 <= b && b <= 0x5Au8)
            || (0x61u8 <= b && b <= 0x7Au8)
            || b == 0x2Eu8
            || b == 0x5Fu8
            || b == 0x2Du8;
        if !ok {
            return Err(CoreWitnessVerifyError::InvalidPathComponent);
        }
        if i > 0usize && bytes[i - 1usize] == 0x2Eu8 && b == 0x2Eu8 {
            return Err(CoreWitnessVerifyError::InvalidPathComponent);
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified `.npkg` v3 admission-policy JSON schema validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => spec_bytes_eq(schema@, WITNESS_V3_POLICY_SCHEMA_BYTES@),
                Err(e) => e == CoreWitnessVerifyError::PolicyInvalid,
            },
    )
)]
pub fn classify_v3_policy_schema(schema: &[u8]) -> Result<(), CoreWitnessVerifyError> {
    if !slices_equal(schema, &WITNESS_V3_POLICY_SCHEMA_BYTES) {
        return Err(CoreWitnessVerifyError::PolicyInvalid);
    }
    Ok(())
}

/// Verus-verified `.npkg` v3 admission-policy byte-list layout classifier.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => v == ByteListLayout::FlatU8
                    || v == ByteListLayout::ChunkedListU8
                    || v == ByteListLayout::Blake3ByteArrayRef,
                Err(e) => e == CoreWitnessVerifyError::PolicyInvalid,
            },
    )
)]
pub fn classify_v3_code_layout(layout: &[u8]) -> Result<ByteListLayout, CoreWitnessVerifyError> {
    if slices_equal(layout, &[0x66u8, 0x6cu8, 0x61u8, 0x74u8, 0x5fu8, 0x75u8, 0x38u8]) {
        return Ok(ByteListLayout::FlatU8);
    }
    if slices_equal(
        layout,
        &[
            0x63u8, 0x68u8, 0x75u8, 0x6eu8, 0x6bu8, 0x65u8, 0x64u8, 0x5fu8, 0x6cu8, 0x69u8, 0x73u8,
            0x74u8, 0x5fu8, 0x75u8, 0x38u8,
        ],
    ) {
        return Ok(ByteListLayout::ChunkedListU8);
    }
    if slices_equal(
        layout,
        &[
            0x62u8, 0x6cu8, 0x61u8, 0x6bu8, 0x65u8, 0x33u8, 0x5fu8, 0x62u8, 0x79u8, 0x74u8, 0x65u8,
            0x61u8, 0x72u8, 0x72u8, 0x61u8, 0x79u8, 0x5fu8, 0x72u8, 0x65u8, 0x66u8,
        ],
    ) {
        return Ok(ByteListLayout::Blake3ByteArrayRef);
    }
    Err(CoreWitnessVerifyError::PolicyInvalid)
}

/// Verus-verified `.npkg` v3 admission-policy execution-model classifier.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) =>
                    s == "x86_64_store_world"
                    || s == "x86_64_regalloc_linked"
                    || s == "x86_64_native_admitted",
                Err(e) => e == CoreWitnessVerifyError::PolicyInvalid,
            },
    )
)]
pub fn classify_v3_execution_model(model: &[u8]) -> Result<&'static str, CoreWitnessVerifyError> {
    if slices_equal(
        model,
        &[
            0x78u8, 0x38u8, 0x36u8, 0x5fu8, 0x36u8, 0x34u8, 0x5fu8, 0x73u8, 0x74u8, 0x6fu8, 0x72u8,
            0x65u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8,
        ],
    ) {
        return Ok("x86_64_store_world");
    }
    if slices_equal(
        model,
        &[
            0x78u8, 0x38u8, 0x36u8, 0x5fu8, 0x36u8, 0x34u8, 0x5fu8, 0x72u8, 0x65u8, 0x67u8, 0x61u8,
            0x6cu8, 0x6cu8, 0x6fu8, 0x63u8, 0x5fu8, 0x6cu8, 0x69u8, 0x6eu8, 0x6bu8, 0x65u8, 0x64u8,
        ],
    ) {
        return Ok("x86_64_regalloc_linked");
    }
    if slices_equal(
        model,
        &[
            0x78u8, 0x38u8, 0x36u8, 0x5fu8, 0x36u8, 0x34u8, 0x5fu8, 0x6eu8, 0x61u8, 0x74u8, 0x69u8,
            0x76u8, 0x65u8, 0x5fu8, 0x61u8, 0x64u8, 0x6du8, 0x69u8, 0x74u8, 0x74u8, 0x65u8, 0x64u8,
        ],
    ) {
        return Ok("x86_64_native_admitted");
    }
    Err(CoreWitnessVerifyError::PolicyInvalid)
}

/// Verus-verified `.npkg` v3 JSON AST node tag & bounded nesting-depth (`<= 128`) classifier.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(tag_id) =>
                    depth <= WITNESS_MAX_V3_AST_DEPTH
                    && V3_AST_TAG_CONST <= tag_id
                    && tag_id <= V3_AST_TAG_FORALL,
                Err(e) => e == CoreWitnessVerifyError::PolicyInvalid,
            },
    )
)]
pub fn classify_v3_ast_tag(tag: &[u8], depth: usize) -> Result<u8, CoreWitnessVerifyError> {
    if depth > WITNESS_MAX_V3_AST_DEPTH {
        return Err(CoreWitnessVerifyError::PolicyInvalid);
    }
    if slices_equal(tag, &[0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        return Ok(V3_AST_TAG_CONST);
    }
    if slices_equal(tag, &[0x6eu8, 0x61u8, 0x74u8]) {
        return Ok(V3_AST_TAG_NAT);
    }
    if slices_equal(tag, &[0x73u8, 0x74u8, 0x72u8]) {
        return Ok(V3_AST_TAG_STR);
    }
    if slices_equal(tag, &[0x62u8, 0x76u8, 0x61u8, 0x72u8]) {
        return Ok(V3_AST_TAG_BVAR);
    }
    if slices_equal(tag, &[0x73u8, 0x6fu8, 0x72u8, 0x74u8]) {
        return Ok(V3_AST_TAG_SORT);
    }
    if slices_equal(tag, &[0x61u8, 0x70u8, 0x70u8]) {
        return Ok(V3_AST_TAG_APP);
    }
    if slices_equal(tag, &[0x6cu8, 0x61u8, 0x6du8]) {
        return Ok(V3_AST_TAG_LAM);
    }
    if slices_equal(tag, &[0x66u8, 0x6fu8, 0x72u8, 0x61u8, 0x6cu8, 0x6cu8]) {
        return Ok(V3_AST_TAG_FORALL);
    }
    Err(CoreWitnessVerifyError::PolicyInvalid)
}

/// Verus-verified `.npkg` v3 CLI entry gate combining production dev-key refusal, `--strict-v3`
/// legacy v1/v2 rejection, v3 magic dispatch, and default spec-verified release-mode enforcement.
/// (`f = [release_mode, has_pk, is_dev, strict_v3, has_live_replay, allow_unreplayed]`).
/// Returns `Ok(true)` if `nb` is `.npkg` v3, or `Ok(false)` if legacy v1/v2 dispatch is permitted.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(is_v3) =>
                    !(f[0] && f[1] && f[2])
                    && (is_v3 || !(f[0] && !f[4] && !f[5])),
                Err(e) =>
                    e == CoreWitnessVerifyError::DevKeyForbidden
                    || e == CoreWitnessVerifyError::LegacyUnreplayedRetired
                    || e == CoreWitnessVerifyError::UnreplayedForbiddenByDefault,
            },
    )
)]
pub fn verify_v3_cli_entry_gate(
    nb: &[u8],
    f: [bool; 6],
) -> Result<bool, CoreWitnessVerifyError> {
    if f[0usize] && f[1usize] && f[2usize] {
        return Err(CoreWitnessVerifyError::DevKeyForbidden);
    }
    if f[3usize] {
        match reject_legacy_v1_v2_npkg(nb) {
            Ok(()) => {}
            Err(_) => return Err(CoreWitnessVerifyError::LegacyUnreplayedRetired),
        }
    }
    let is_v3 = is_npkg_v3_magic(nb);
    if !is_v3 && f[0usize] && !f[4usize] && !f[5usize] {
        return Err(CoreWitnessVerifyError::UnreplayedForbiddenByDefault);
    }
    Ok(is_v3)
}

/// Verus-verified `.npkg` v3 pre-replay dispatch checks
/// (`isa_ok`: `None` = absent, `Some(true)` = valid, `Some(false)` = unknown;
///  `f = [has_pin, is_fat]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    (match expected_bc {
                        Some(e) => spec_bytes_eq(e@, actual_bc@),
                        None => true,
                    })
                    && (match isa_ok {
                        Some(v) => v,
                        None => !(f[0] && f[1]),
                    }),
                Err(e) =>
                    e == CoreWitnessVerifyError::BaseClosureMismatch
                    || e == CoreWitnessVerifyError::UnknownIsa
                    || e == CoreWitnessVerifyError::TargetIsaRequired,
            },
    )
)]
pub fn verify_v3_dispatch_precheck(
    expected_bc: Option<&[u8; 32]>,
    actual_bc: &[u8; 32],
    isa_ok: Option<bool>,
    f: [bool; 2],
) -> Result<(), CoreWitnessVerifyError> {
    if let Some(e) = expected_bc {
        if !slices_equal(e, actual_bc) {
            return Err(CoreWitnessVerifyError::BaseClosureMismatch);
        }
    }
    match isa_ok {
        Some(v) => {
            if !v {
                return Err(CoreWitnessVerifyError::UnknownIsa);
            }
        }
        None => {
            if f[0usize] && f[1usize] {
                return Err(CoreWitnessVerifyError::TargetIsaRequired);
            }
        }
    }
    Ok(())
}

/// Verus-verified `.npkg` v3 standalone gate
/// (`expected_bc`/`actual_bc` = base-closure pin check, `isa_ok` = optional ISA validity,
///  `b = [release, has_pk, is_dev, has_pin, is_fat]`,
///  `p = [stmt_bound, code_bound, req_con_ron, con_ron_passed, replay_indep]`)
/// minting the non-forgeable [`VerifiedWitnessNpkgV3Gate`] witness.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_witness_npkg_v3_gate_valid(
                        b[0],
                        b[1],
                        b[2],
                        isa_ok.is_some(),
                        match isa_ok { Some(v) => v, None => false },
                        b[3],
                        b[4],
                        expected_bc.is_some(),
                        match expected_bc { Some(e) => spec_bytes_eq(e@, actual_bc@), None => true },
                        exported_symbol_count,
                        auth_verdict_kind,
                        p[2],
                        p[3],
                    )
                    && spec_v3_gate_release_mode(w) == b[0]
                    && spec_v3_gate_dev_key_rejected(w)
                    && spec_v3_gate_statement_bound(w) == p[0]
                    && spec_v3_gate_code_bound(w) == p[1]
                    && spec_v3_gate_independent_kernel_verified(w) == (p[2] || p[4])
                    && spec_v3_gate_exported_symbol_count(w) == exported_symbol_count,
                Err(_) =>
                    !spec_witness_npkg_v3_gate_valid(
                        b[0],
                        b[1],
                        b[2],
                        isa_ok.is_some(),
                        match isa_ok { Some(v) => v, None => false },
                        b[3],
                        b[4],
                        expected_bc.is_some(),
                        match expected_bc { Some(e) => spec_bytes_eq(e@, actual_bc@), None => true },
                        exported_symbol_count,
                        auth_verdict_kind,
                        p[2],
                        p[3],
                    ),
            },
    )
)]
pub fn verify_witness_npkg_v3_gate(
    expected_bc: Option<&[u8; 32]>,
    actual_bc: &[u8; 32],
    isa_ok: Option<bool>,
    b: [bool; 5],
    p: [bool; 5],
    exported_symbol_count: u64,
    auth_verdict_kind: u8,
) -> Result<VerifiedWitnessNpkgV3Gate, CoreWitnessVerifyError> {
    let release_mode = b[0usize];
    let has_pubkey = b[1usize];
    let is_dev_key = b[2usize];
    let has_pinned_spec = b[3usize];
    let is_fat_multi_isa = b[4usize];
    let statement_bound = p[0usize];
    let code_bound = p[1usize];
    let require_con_ron = p[2usize];
    let con_ron_passed = p[3usize];
    let replay_independent_verified = p[4usize];

    if release_mode && has_pubkey && is_dev_key {
        return Err(CoreWitnessVerifyError::DevKeyForbidden);
    }
    if let Some(e) = expected_bc {
        if !slices_equal(e, actual_bc) {
            return Err(CoreWitnessVerifyError::BaseClosureMismatch);
        }
    }
    match isa_ok {
        Some(v) => {
            if !v {
                return Err(CoreWitnessVerifyError::UnknownIsa);
            }
        }
        None => {
            if has_pinned_spec && is_fat_multi_isa {
                return Err(CoreWitnessVerifyError::TargetIsaRequired);
            }
        }
    }
    if exported_symbol_count == 0u64 {
        return Err(CoreWitnessVerifyError::IsaSliceNotFound);
    }
    if exported_symbol_count > WITNESS_NPKG_MAX_SYMBOLS {
        return Err(CoreWitnessVerifyError::TooManySymbols);
    }
    if require_con_ron && !con_ron_passed {
        return Err(CoreWitnessVerifyError::ConRonRejected);
    }
    let auth_mode_code: u8 = if auth_verdict_kind == V3_AUTH_VERDICT_LMS_OR_HSS {
        if has_pinned_spec {
            NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
        } else {
            NPKG_AUTH_KIND_LMS_PUBKEY
        }
    } else if auth_verdict_kind == V3_AUTH_VERDICT_UNAUTH_OR_KEYLESS_PIN && has_pinned_spec {
        NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
    } else {
        return Err(CoreWitnessVerifyError::AuthRequired);
    };
    let independent_kernel_verified = if require_con_ron {
        true
    } else {
        replay_independent_verified
    };
    let verified_symbol_count = if statement_bound && code_bound {
        exported_symbol_count
    } else {
        0u64
    };
    Ok(VerifiedWitnessNpkgV3Gate {
        auth_mode_code,
        release_mode,
        dev_key_rejected: true,
        statement_bound,
        code_bound,
        independent_kernel_verified,
        exported_symbol_count,
        verified_symbol_count,
    })
}

/// Verus-verified Option B artifact hex decode and optional `expected_prop_merkle_blake3`
/// parity check against the LMS-verified manifest's `target_theorem_ast_blake3`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => spec_is_lowercase_hex64(art_hex@),
                Err(e) =>
                    e == CoreWitnessVerifyError::InvalidHex
                    || e == CoreWitnessVerifyError::OptbManifestMismatch,
            },
    )
)]
pub fn verify_optb_manifest_artifact_pins(
    art_hex: &[u8],
    prop_hex: Option<&[u8]>,
    manifest_thm_ast: &[u8; 32],
) -> Result<[u8; 32], CoreWitnessVerifyError> {
    let art = match decode_hex32_nostd(art_hex, CoreWitnessVerifyError::InvalidHex) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    if let Some(ph) = prop_hex {
        let pd = match decode_hex32_nostd(ph, CoreWitnessVerifyError::InvalidHex) {
            Ok(d) => d,
            Err(e) => return Err(e),
        };
        if !slices_equal(&pd, manifest_thm_ast) {
            return Err(CoreWitnessVerifyError::OptbManifestMismatch);
        }
    }
    Ok(art)
}

/// Verus-verified Option B standalone precheck & strict hex digest decoder
/// (`f = [has_prog_or_entry, has_ssa_src]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, sp)) =>
                    spec_bytes_eq(manifest_sem_closure@, base_closure@)
                    && !(f[0] && !f[1])
                    && raw_ndjson_len > 0usize
                    && spec_is_lowercase_hex64(candidate_ssa_hex@)
                    && (spec_def_name.is_some() == spec_ast_hex.is_some())
                    && (sp.is_some() == spec_ast_hex.is_some()),
                Err(e) =>
                    e == CoreWitnessVerifyError::OptbManifestMismatch
                    || e == CoreWitnessVerifyError::OptbBindingMismatch
                    || e == CoreWitnessVerifyError::OptbExportInvalid
                    || e == CoreWitnessVerifyError::InvalidHex,
            },
    )
)]
pub fn verify_optb_standalone_precheck(
    manifest_sem_closure: &[u8; 32],
    base_closure: &[u8; 32],
    raw_ndjson_len: usize,
    thm: &[u8],
    art_def: &[u8],
    candidate_ssa_hex: &[u8],
    spec_def_name: Option<&[u8]>,
    spec_ast_hex: Option<&[u8]>,
    f: [bool; 2],
) -> Result<([u8; 32], Option<[u8; 32]>), CoreWitnessVerifyError> {
    if !slices_equal(manifest_sem_closure, base_closure) {
        return Err(CoreWitnessVerifyError::OptbManifestMismatch);
    }
    let (ts, te) = trim_ascii_ws_span(thm, 0usize, thm.len());
    let (as_, ae) = trim_ascii_ws_span(art_def, 0usize, art_def.len());
    if ts >= te || as_ >= ae || (f[0usize] && !f[1usize]) {
        return Err(CoreWitnessVerifyError::OptbBindingMismatch);
    }
    if raw_ndjson_len == 0usize {
        return Err(CoreWitnessVerifyError::OptbExportInvalid);
    }
    let cand = match decode_hex32_nostd(candidate_ssa_hex, CoreWitnessVerifyError::InvalidHex) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let has_sd = spec_def_name.is_some();
    let has_sa = spec_ast_hex.is_some();
    if has_sd != has_sa {
        return Err(CoreWitnessVerifyError::OptbBindingMismatch);
    }
    if let Some(sd) = spec_def_name {
        let (ss, se) = trim_ascii_ws_span(sd, 0usize, sd.len());
        if ss >= se {
            return Err(CoreWitnessVerifyError::OptbBindingMismatch);
        }
    }
    let spec_b3 = match spec_ast_hex {
        Some(hx) => match decode_hex32_nostd(hx, CoreWitnessVerifyError::InvalidHex) {
            Ok(d) => Some(d),
            Err(e) => return Err(e),
        },
        None => None,
    };
    Ok((cand, spec_b3))
}

/// Verus-verified Option B LMS manifest identity, base-closure, and artifact-def pre-export gate
/// (`m_ids = [m_spec, m_contract, m_abi, m_sem]`, `b_ids = [b_spec, b_contract, b_abi, base_cl]`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    spec_bytes_eq(m_ids[0]@, b_ids[0]@)
                    && spec_bytes_eq(m_ids[1]@, b_ids[1]@)
                    && spec_bytes_eq(m_ids[2]@, b_ids[2]@)
                    && spec_bytes_eq(m_ids[3]@, b_ids[3]@)
                    && all_artifact_defs_referenced
                    && has_matching_artifact_digest,
                Err(e) =>
                    e == CoreWitnessVerifyError::OptbManifestMismatch
                    || e == CoreWitnessVerifyError::OptbArtifactDefUnreferenced
                    || e == CoreWitnessVerifyError::OptbMissingArtifactByteDef,
            },
    )
)]
pub fn verify_optb_pre_export(
    m_ids: [&[u8; 32]; 4],
    b_ids: [&[u8; 32]; 4],
    all_artifact_defs_referenced: bool,
    has_matching_artifact_digest: bool,
) -> Result<(), CoreWitnessVerifyError> {
    if !slices_equal(m_ids[0], b_ids[0])
        || !slices_equal(m_ids[1], b_ids[1])
        || !slices_equal(m_ids[2], b_ids[2])
        || !slices_equal(m_ids[3], b_ids[3])
    {
        return Err(CoreWitnessVerifyError::OptbManifestMismatch);
    }
    if !all_artifact_defs_referenced {
        return Err(CoreWitnessVerifyError::OptbArtifactDefUnreferenced);
    }
    if !has_matching_artifact_digest {
        return Err(CoreWitnessVerifyError::OptbMissingArtifactByteDef);
    }
    Ok(())
}

/// Verus-verified Option B standalone export witness policy & triple-kernel quorum gate
/// (`m_chk = [m_thm_ast, m_sem_closure]`, `ve_chk = [ve_thm_ast, ve_base_closure]`,
///  `f = [art_refs_ok, art_digest_ok, req_spec]`)
/// minting the non-forgeable [`VerifiedWitnessOptionBGate`] witness.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_bytes_eq(m_chk[0]@, ve_chk[0]@)
                    && spec_bytes_eq(m_chk[1]@, ve_chk[1]@)
                    && spec_optb_gate_manifest_ids_matched(w)
                    && spec_optb_gate_base_closure_matched(w)
                    && spec_optb_gate_theorem_ast_matched(w)
                    && spec_optb_gate_artifact_def_bound(w)
                    && spec_optb_gate_live_replayed(w) == live.is_some()
                    && spec_optb_gate_triple_kernel_quorum(w) == live.is_some()
                    && spec_optb_gate_nanoda_stack_size_bytes(w)
                        == (if live.is_some() {
                            WITNESS_RELEASE_NANODA_STACK_BYTES
                        } else {
                            0u64
                        }),
                Err(_) => true,
            },
    )
)]
pub fn verify_witness_option_b_gate(
    m_chk: [&[u8; 32]; 2],
    ve_chk: [&[u8; 32]; 2],
    f: [bool; 3],
    live: Option<(&[u8], u64, bool)>,
) -> Result<VerifiedWitnessOptionBGate, CoreWitnessVerifyError> {
    if !slices_equal(m_chk[0usize], ve_chk[0usize]) || !slices_equal(m_chk[1usize], ve_chk[1usize]) {
        return Err(CoreWitnessVerifyError::OptbManifestMismatch);
    }
    if !f[0usize] {
        return Err(CoreWitnessVerifyError::OptbArtifactDefUnreferenced);
    }
    if !f[1usize] {
        return Err(CoreWitnessVerifyError::OptbMissingArtifactByteDef);
    }
    let live_replayed = match live {
        Some((tm, stack, paranoid)) => {
            if !slices_equal(tm, &WITNESS_RELEASE_TRUST_MODEL_BYTES)
                || stack != WITNESS_RELEASE_NANODA_STACK_BYTES
                || !paranoid
            {
                return Err(CoreWitnessVerifyError::OptbReplayPolicy);
            }
            true
        }
        None => false,
    };
    if f[2usize] {
        return Err(CoreWitnessVerifyError::OptbSpecVerificationRequired);
    }
    Ok(VerifiedWitnessOptionBGate {
        manifest_ids_matched: true,
        base_closure_matched: true,
        theorem_ast_matched: true,
        artifact_def_bound: true,
        live_replayed,
        triple_kernel_quorum: live_replayed,
        nanoda_stack_size_bytes: if live_replayed {
            WITNESS_RELEASE_NANODA_STACK_BYTES
        } else {
            0u64
        },
    })
}
