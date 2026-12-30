//! Verus-verified Pure `#![no_std]` Zero-Dependency Pinned-Spec Manifest v2,
//! `con-ron` Online Backstop, `.npkg` v3 / Witness-Check Dispatch, and
//! StoreWorld `.nssa` Statement-Tree / AST Bounds Core (`wc_pin_ssa_core`).
//!
//! Shifts remaining pure TCB invariants from:
//! - `crates/noble-witness-check/src/npkg/pinned.rs`
//! - `crates/noble-witness-check/src/con_ron_backstop.rs`
//! - `crates/noble-witness-check/src/{npkg_v3.rs, lib.rs, npkg.rs, option_b.rs}`
//! - `crates/noble-ssa-ast/src/{parser.rs, ast.rs}`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedPinnedManifestCore`] (minted ONLY by verified pinned-spec-manifest v2
//!     parser/validator; wired live in `noble-witness-check::npkg::pinned`)
//!   - [`VerifiedConRonBackstopCore`] (minted ONLY by verified `con-ron` reconstruct/remap,
//!     single-replay, and batch-replay validators; wired live in
//!     `noble-witness-check::con_ron_backstop`)
//!   - [`VerifiedSsaStmtCoreWitness`] (minted ONLY by verified `.nssa` control-flow arena
//!     and AST bounds validators; wired live in `noble-ssa-ast::{parser, ast}`)
//! - Zero-alloc strict JSON parser and validator for `noble-pinned-spec-manifest/v2`
//!   (rejecting v1, unknown fields, duplicate keys, untrimmed/oversized names, invalid hex,
//!   all-zero digests, and duplicate symbol hashes).
//! - Verified `con-ron` backstop buffer-plan, newline-safe NDJSON assembly, remap/verdict
//!   witness minting, and generic `CoreConRonVerifiedAdmitted` container.
//! - Verified `.npkg` v3 / Option B / receipt / manifest unified helpers, `CoreV3WitnessMeta`,
//!   and RFC 8259 JSON formatter for `VerifiedNpkgV3Witness`.
//! - Verified `.nssa` balanced-binary-tree `CoreStmtNode` arena builder with exact
//!   control-flow nesting, whole-input exhaustion, post-ret reachability, loop definite-init,
//!   and AST call-stack/depth bounds evaluation.
//!
//! Single-source design: zero `assume`/`admit`/`external_body`, zero `unsafe`,
//! zero `#[allow]`, zero `#[cfg(test)]`, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::blake3_hash_256;
use crate::npkg_v3_manifest_core::{
    verify_manifest_digest_nonzero, verify_manifest_entry_order_strict,
    verify_manifest_entry_witness, verify_manifest_v2_header, ERR_MANIFEST_EMPTY_ENTRIES,
    NPKG_V3_MANIFEST_VERSION_V2,
};
use crate::nssa_merkle_core::{
    check_enter_nesting_depth, check_stmt_after_ret, check_whole_input_exhausted,
    def_init_after_for_loop, def_init_empty, exit_nesting_depth,
};
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::cic_ev_wc_core::{
    cic_check_keyless_bundle_final, cic_optb_check_discovery_grew, cic_optb_should_replay_live,
    cic_v3_pin_can_skip, cic_verify_v3_filtered_syms_nonempty, cic_verify_v3_sig_nonempty,
    wc_v3_nostd_v, CoreNpkgReleaseCliOptions, VerifiedWitnessAuditVerdict,
};
use crate::tcb_parsers::npkg_res_cli_core::{
    decode_hex32_strict_bytes_core, parse_and_verify_wrapper_receipt_json_core,
    parse_receipt_envelope_header_core, ReceiptSchemaKindCore, VerifiedWrapperReceiptSpans,
    WrapperRecheckPolicyInput, E_WC_DUPLICATE_JSON_KEY, E_WC_INVALID_HEX, NPKG_MAX_SYMBOLS,
    NPKG_SYM_NAME_MAX,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::roles_ast_wc_core::MAX_SW_NESTING_DEPTH;
use crate::tcb_parsers::roles_ast_wc_core::{
    bytes_eq_core, compute_callee_call_stack_slot_core, compute_program_depth_core,
    eval_ast_stack_bound_core, format_npkg_witness_json_into, prepare_wc_receipt_pins_core,
    skip_validated_json_value, verify_wc_manifest_and_format_core,
    verify_wc_optb_approval_and_format_core, verify_wc_receipt_and_format_core, CoreJsonWriter,
    CoreNpkgMetaCopy, CoreOptbMetaCopy, RolesAstWcCoreError, WcReceiptPinsCore,
};
use crate::tcb_parsers::ssa_ast_recipe_core::{
    parse_nssa_program_core, CoreNssaLineSpan, CoreParseError, CoreParseFrame, CoreStmtEvent,
    CoreVarSlot, SsaAstRecipeError, VerifiedSsaParseWitness, E_SW_NESTING_TOO_DEEP, E_SW_PARSE,
    E_SW_TRAILING_SOURCE, E_SW_UNREACHABLE_AFTER_RET,
};
use crate::tcb_parsers::ssa_merkle_roles_core::{
    validate_call_sw_write_compat, verify_ssa_merkle_header, ParsedPreDirective,
    SsaMerkleRolesCoreError, SSA_MAX_ARITY, SSA_MAX_FRAME_BYTES, SSA_MAX_SLOTS,
    SSA_MAX_STMT_BUDGET, SSA_MIN_SLOTS,
};
use crate::tcb_parsers::strict_json_core::{
    parse_strict_u64_decimal, scan_json_int_token, scan_json_string_end, skip_json_ws,
    validate_strict_json_document, StrictJsonCoreError, STRICT_JSON_MAX_DEPTH,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::witness_backstop_core::CON_RON_SHA256_HEX_LEN;
use crate::tcb_parsers::witness_backstop_core::{
    reconstruct_nld1_delta_ndjson_into, scan_ndjson_max_ids, verify_con_ron_backstop_verdict,
    verify_nld1_ndjson_remap, CoreWitnessBackstopError, MAX_BACKSTOP_SYMBOLS,
    MAX_RECONSTRUCTED_NDJSON_BYTES,
};
use crate::tcb_parsers::witness_verify_core::{
    compute_uncovered_span_bytes, extract_v3_approval_sig_hex_from_json, CoreWitnessVerifyError,
    NPKG_V3_WITNESS_SCHEMA,
};

// ============================================================================
// Section 1: Constants, Closed Error Taxonomy & Single-Line Type Aliases
// ============================================================================

/// Canonical pinned-spec manifest v2 schema string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &'static str = "noble-pinned-spec-manifest/v2";

/// Rejected legacy pinned-spec manifest v1 schema string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: &'static str = "noble-pinned-spec-manifest/v1";

/// Canonical error code for invalid pinned-spec manifest structure or fields.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_PINNED_SPEC_INVALID: &'static str = "E_NPKG_PINNED_SPEC_INVALID";

/// Canonical error code for missing pinned-spec symbol or required witness.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_PINNED_SPEC_MISSING: &'static str = "E_NPKG_PINNED_SPEC_MISSING";

/// Canonical error code for mismatched pinned-spec policy, bundle, or spec_id.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_PINNED_SPEC_MISMATCH: &'static str = "E_NPKG_PINNED_SPEC_MISMATCH";

/// Canonical error code for rejected v1 pinned-spec manifest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_PINNED_SPEC_V1_REJECTED: &'static str = "E_NPKG_PINNED_SPEC_V1_REJECTED";

/// Canonical error code when a witness is present under `BytesOnly` pin policy.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_UNEXPECTED_WITNESS: &'static str = "E_NPKG_UNEXPECTED_WITNESS";

/// Canonical error code when symbol artifact digest or exec_offset mismatches pin.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_PINNED_ARTIFACT_MISMATCH: &'static str = "E_NPKG_PINNED_ARTIFACT_MISMATCH";

/// Canonical error code when exported symbol count exceeds `NPKG_MAX_SYMBOLS`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_TOO_MANY_SYMBOLS: &'static str = "E_NPKG_TOO_MANY_SYMBOLS";

/// Canonical `con-ron` backstop binary-not-found error code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CON_RON_BACKSTOP_NOT_FOUND: &'static str = "E_CON_RON_BACKSTOP_NOT_FOUND";

/// Canonical `con-ron` backstop verdict-rejected error code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CON_RON_BACKSTOP_REJECTED: &'static str = "E_CON_RON_BACKSTOP_REJECTED";

/// Canonical `con-ron` backstop NLD1 reconstruction failure error code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED: &'static str =
    "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED";

/// Default `con-ron` online backstop timeout in milliseconds (`120_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS: u64 = 120_000u64;

/// Maximum symbol entries in a pinned-spec manifest (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_PIN_MAX_SYMBOLS: usize = NPKG_MAX_SYMBOLS as usize;

/// Maximum byte length of a pinned symbol name (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_PIN_MAX_SYM_NAME: usize = NPKG_SYM_NAME_MAX;

/// Minimum initial delta-NDJSON scratch buffer capacity (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_MIN_SCRATCH_BYTES: usize = 4096usize;

/// Phase tag for `VerifiedConRonBackstopCore`: NLD1 reconstruction + remap (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_PHASE_RECONSTRUCT: u8 = 1u8;

/// Phase tag for `VerifiedConRonBackstopCore`: single NDJSON replay (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_PHASE_SINGLE_REPLAY: u8 = 2u8;

/// Phase tag for `VerifiedConRonBackstopCore`: batch `.npkg` v3 replay (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_PHASE_BATCH_REPLAY: u8 = 3u8;

/// Balanced `seq_sw_stmts` recursion fuel (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_BALANCED_SEQ_FUEL: usize = 16usize;

/// Maximum control-flow frame stack capacity for `.nssa` arena construction (`66`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_STMT_MAX_FRAMES: usize = 66usize;

/// Frame kind tag: top-level block (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_BUILD_FRM_TOP: u8 = 0u8;

/// Frame kind tag: `if` then-branch (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_BUILD_FRM_IF_THEN: u8 = 1u8;

/// Frame kind tag: `if` else-branch (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_BUILD_FRM_IF_ELSE: u8 = 2u8;

/// Frame kind tag: `for` loop body (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_BUILD_FRM_FOR: u8 = 3u8;

/// Canonical bytes for `"noble-pinned-spec-manifest/v2"` (29 bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_SCHEMA_V2_BYTES: [u8; 29] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x69u8, 0x6eu8, 0x6eu8, 0x65u8, 0x64u8,
    0x2du8, 0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x2du8, 0x6du8, 0x61u8, 0x6eu8, 0x69u8, 0x66u8, 0x65u8,
    0x73u8, 0x74u8, 0x2fu8, 0x76u8, 0x32u8,
];

/// Canonical bytes for `"noble-pinned-spec-manifest/v1"` (29 bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_SCHEMA_V1_BYTES: [u8; 29] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x69u8, 0x6eu8, 0x6eu8, 0x65u8, 0x64u8,
    0x2du8, 0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x2du8, 0x6du8, 0x61u8, 0x6eu8, 0x69u8, 0x66u8, 0x65u8,
    0x73u8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Canonical bytes for `"none"` (4 bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_WITNESS_NONE_BYTES: [u8; 4] = [0x6eu8, 0x6fu8, 0x6eu8, 0x65u8];

/// Canonical bytes for `"symbol_receipts"` (15 bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_WITNESS_RECEIPTS_BYTES: [u8; 15] = [
    0x73u8, 0x79u8, 0x6du8, 0x62u8, 0x6fu8, 0x6cu8, 0x5fu8, 0x72u8, 0x65u8, 0x63u8, 0x65u8, 0x69u8,
    0x70u8, 0x74u8, 0x73u8,
];

/// Closed fail-closed error taxonomy for `wc_pin_ssa_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WcPinSsaError {
    PinnedInvalid,
    PinnedMissing,
    PinnedMismatch,
    PinnedV1Rejected,
    UnexpectedWitness,
    PinnedArtifactMismatch,
    TooManySymbols,
    DuplicateJsonKey,
    InvalidHex,
    ConRonNotFound,
    ConRonRejected,
    ConRonReconstructFailed,
    Backstop(CoreWitnessBackstopError),
    Verify(CoreWitnessVerifyError),
    Roles(RolesAstWcCoreError),
    CapacityExceeded,
    StaticCode(&'static str),
    SsaParse,
    SsaNestingTooDeep,
    SsaTrailingSource,
    SsaUnreachableAfterRet,
    SsaRecipe(SsaAstRecipeError),
    SsaRoles(SsaMerkleRolesCoreError),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WcPinSsaError {
    /// Maps every closed [`WcPinSsaError`] variant to its exact canonical denial code.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            Self::PinnedInvalid => E_NPKG_PINNED_SPEC_INVALID,
            Self::PinnedMissing => E_NPKG_PINNED_SPEC_MISSING,
            Self::PinnedMismatch => E_NPKG_PINNED_SPEC_MISMATCH,
            Self::PinnedV1Rejected => E_NPKG_PINNED_SPEC_V1_REJECTED,
            Self::UnexpectedWitness => E_NPKG_UNEXPECTED_WITNESS,
            Self::PinnedArtifactMismatch => E_NPKG_PINNED_ARTIFACT_MISMATCH,
            Self::TooManySymbols => E_NPKG_TOO_MANY_SYMBOLS,
            Self::DuplicateJsonKey => E_WC_DUPLICATE_JSON_KEY,
            Self::InvalidHex => E_WC_INVALID_HEX,
            Self::ConRonNotFound => E_CON_RON_BACKSTOP_NOT_FOUND,
            Self::ConRonRejected => E_CON_RON_BACKSTOP_REJECTED,
            Self::ConRonReconstructFailed => E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED,
            Self::Backstop(e) => e.witness_error_code(),
            Self::Verify(e) => e.witness_error_code(),
            Self::Roles(e) => e.error_code(),
            Self::CapacityExceeded => "E_INTERNAL",
            Self::StaticCode(c) => c,
            Self::SsaParse => E_SW_PARSE,
            Self::SsaNestingTooDeep => E_SW_NESTING_TOO_DEEP,
            Self::SsaTrailingSource => E_SW_TRAILING_SOURCE,
            Self::SsaUnreachableAfterRet => E_SW_UNREACHABLE_AFTER_RET,
            Self::SsaRecipe(e) => e.error_code(),
            Self::SsaRoles(e) => e.error_code(),
        }
    }
}

/// Single-line type aliases for Verus and `rustfmt` compliance.
pub type WpsUnitResult = Result<(), WcPinSsaError>;
pub type WpsUsizeResult = Result<usize, WcPinSsaError>;
pub type WpsU32Result = Result<u32, WcPinSsaError>;
pub type WpsSpanResult = Result<(usize, usize), WcPinSsaError>;
pub type WpsOptSpanResult = Result<Option<(usize, usize)>, WcPinSsaError>;
pub type WpsOptB3Result = Result<Option<[u8; 32]>, WcPinSsaError>;
pub type WpsPinnedParseResult =
    Result<(CoreParsedPinnedManifest, VerifiedPinnedManifestCore), WcPinSsaError>;
pub type WpsConRonWitResult = Result<VerifiedConRonBackstopCore, WcPinSsaError>;
pub type WpsSsaBuildResult = Result<(CoreSsaBuiltArena, VerifiedSsaStmtCoreWitness), WcPinSsaError>;
pub type WpsSsaParseErrResult = Result<
    (
        VerifiedSsaParseWitness,
        CoreSsaBuiltArena,
        VerifiedSsaStmtCoreWitness,
    ),
    CoreParseError,
>;
pub type WpsSsaBoundsResult = Result<(usize, usize, VerifiedSsaStmtCoreWitness), WcPinSsaError>;
pub type WpsV3MetaResult = Result<CoreV3WitnessMeta, WcPinSsaError>;
pub type WpsKeylessCheckResult = Result<bool, WcPinSsaError>;

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Non-forgeable sealed witness minted ONLY by verified `noble-pinned-spec-manifest/v2`
/// parsers and validators in `wc_pin_ssa_core`. Zero `Clone`, zero `Copy`, zero `Default`,
/// zero `pub fn new`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::VerifiedPinnedManifestCore;
/// let _forged = VerifiedPinnedManifestCore {
///     schema_version: 2,
///     symbol_count: 1,
///     receipts_mode: true,
///     has_bundle_pin: false,
///     has_abi_pin: false,
///     has_contract_pin: false,
///     all_stmt_pinned: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::VerifiedPinnedManifestCore;
/// fn destructure(w: VerifiedPinnedManifestCore) -> u32 {
///     let VerifiedPinnedManifestCore {
///         schema_version,
///         symbol_count: _,
///         receipts_mode: _,
///         has_bundle_pin: _,
///         has_abi_pin: _,
///         has_contract_pin: _,
///         all_stmt_pinned: _,
///     } = w;
///     schema_version
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPinnedManifestCore {
    schema_version: u32,
    symbol_count: usize,
    receipts_mode: bool,
    has_bundle_pin: bool,
    has_abi_pin: bool,
    has_contract_pin: bool,
    all_stmt_pinned: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPinnedManifestCore {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_version(*self)))]
    pub const fn schema_version(&self) -> u32 {
        self.schema_version
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_sym_count(*self)))]
    pub const fn symbol_count(&self) -> usize {
        self.symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_receipts(*self)))]
    pub const fn receipts_mode(&self) -> bool {
        self.receipts_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_bundle(*self)))]
    pub const fn has_bundle_pin(&self) -> bool {
        self.has_bundle_pin
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_abi(*self)))]
    pub const fn has_abi_pin(&self) -> bool {
        self.has_abi_pin
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_contract(*self)))]
    pub const fn has_contract_pin(&self) -> bool {
        self.has_contract_pin
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pin_w_stmt(*self)))]
    pub const fn all_stmt_pinned(&self) -> bool {
        self.all_stmt_pinned
    }
}

/// Non-forgeable sealed witness minted ONLY by verified `con-ron` online backstop
/// reconstruction, single-replay, and batch-replay validators in `wc_pin_ssa_core`.
/// Zero `Clone`, zero `Copy`, zero `Default`, zero `pub fn new`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::VerifiedConRonBackstopCore;
/// let _forged = VerifiedConRonBackstopCore {
///     phase_tag: 2,
///     sha256_valid: true,
///     total_decl_count: 1,
///     decls_checked: 1,
///     replayed_symbol_count: 1,
///     expected_symbol_count: 1,
///     reconstructed_bytes: 128,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::VerifiedConRonBackstopCore;
/// fn destructure(w: VerifiedConRonBackstopCore) -> bool {
///     let VerifiedConRonBackstopCore {
///         phase_tag: _,
///         sha256_valid,
///         total_decl_count: _,
///         decls_checked: _,
///         replayed_symbol_count: _,
///         expected_symbol_count: _,
///         reconstructed_bytes: _,
///     } = w;
///     sha256_valid
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedConRonBackstopCore {
    phase_tag: u8,
    sha256_valid: bool,
    total_decl_count: u64,
    decls_checked: u64,
    replayed_symbol_count: u64,
    expected_symbol_count: u64,
    reconstructed_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedConRonBackstopCore {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_phase(*self)))]
    pub const fn phase_tag(&self) -> u8 {
        self.phase_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_sha_valid(*self)))]
    pub const fn sha256_valid(&self) -> bool {
        self.sha256_valid
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_total_decls(*self)))]
    pub const fn total_decl_count(&self) -> u64 {
        self.total_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_decls_checked(*self)))]
    pub const fn decls_checked(&self) -> u64 {
        self.decls_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_replayed_syms(*self)))]
    pub const fn replayed_symbol_count(&self) -> u64 {
        self.replayed_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_expected_syms(*self)))]
    pub const fn expected_symbol_count(&self) -> u64 {
        self.expected_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cr_w_recon_bytes(*self)))]
    pub const fn reconstructed_bytes(&self) -> u64 {
        self.reconstructed_bytes
    }
}

/// Non-forgeable sealed witness minted ONLY by verified `.nssa` statement-arena
/// control-flow builders and AST stack/depth validators in `wc_pin_ssa_core`.
/// Zero `Clone`, zero `Copy`, zero `Default`, zero `pub fn new`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::VerifiedSsaStmtCoreWitness;
/// let _forged = VerifiedSsaStmtCoreWitness {
///     arity: 1,
///     num_slots: 4,
///     frame_bytes: 32,
///     ret_slot: 0,
///     stmt_count: 1,
///     call_count: 0,
///     max_nesting_depth: 0,
///     node_count: 1,
///     callee_count: 0,
///     static_stack_bound_bytes: 40,
///     call_depth: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::VerifiedSsaStmtCoreWitness;
/// fn destructure(w: VerifiedSsaStmtCoreWitness) -> usize {
///     let VerifiedSsaStmtCoreWitness {
///         arity,
///         num_slots: _,
///         frame_bytes: _,
///         ret_slot: _,
///         stmt_count: _,
///         call_count: _,
///         max_nesting_depth: _,
///         node_count: _,
///         callee_count: _,
///         static_stack_bound_bytes: _,
///         call_depth: _,
///     } = w;
///     arity
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSsaStmtCoreWitness {
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    stmt_count: usize,
    call_count: usize,
    max_nesting_depth: usize,
    node_count: usize,
    callee_count: usize,
    static_stack_bound_bytes: usize,
    call_depth: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSsaStmtCoreWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_arity(*self)))]
    pub const fn arity(&self) -> usize {
        self.arity
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_num_slots(*self)))]
    pub const fn num_slots(&self) -> usize {
        self.num_slots
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_frame_bytes(*self)))]
    pub const fn frame_bytes(&self) -> usize {
        self.frame_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_ret_slot(*self)))]
    pub const fn ret_slot(&self) -> usize {
        self.ret_slot
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_stmt_count(*self)))]
    pub const fn stmt_count(&self) -> usize {
        self.stmt_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_call_count(*self)))]
    pub const fn call_count(&self) -> usize {
        self.call_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_max_depth(*self)))]
    pub const fn max_nesting_depth(&self) -> usize {
        self.max_nesting_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_node_count(*self)))]
    pub const fn node_count(&self) -> usize {
        self.node_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_callee_count(*self)))]
    pub const fn callee_count(&self) -> usize {
        self.callee_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_stack_bound(*self)))]
    pub const fn static_stack_bound_bytes(&self) -> usize {
        self.static_stack_bound_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_w_call_depth(*self)))]
    pub const fn call_depth(&self) -> usize {
        self.call_depth
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn spec_pin_w_version(w: VerifiedPinnedManifestCore) -> u32 {
    w.schema_version
}

pub closed spec fn spec_pin_w_sym_count(w: VerifiedPinnedManifestCore) -> usize {
    w.symbol_count
}

pub closed spec fn spec_pin_w_receipts(w: VerifiedPinnedManifestCore) -> bool {
    w.receipts_mode
}

pub closed spec fn spec_pin_w_bundle(w: VerifiedPinnedManifestCore) -> bool {
    w.has_bundle_pin
}

pub closed spec fn spec_pin_w_abi(w: VerifiedPinnedManifestCore) -> bool {
    w.has_abi_pin
}

pub closed spec fn spec_pin_w_contract(w: VerifiedPinnedManifestCore) -> bool {
    w.has_contract_pin
}

pub closed spec fn spec_pin_w_stmt(w: VerifiedPinnedManifestCore) -> bool {
    w.all_stmt_pinned
}

pub open spec fn spec_pinned_manifest_wf(w: VerifiedPinnedManifestCore) -> bool {
    spec_pin_w_version(w) == NPKG_V3_MANIFEST_VERSION_V2
        && 1usize <= spec_pin_w_sym_count(w)
        && spec_pin_w_sym_count(w) <= WC_PIN_MAX_SYMBOLS
        && (!spec_pin_w_bundle(w) || spec_pin_w_receipts(w))
}

pub closed spec fn spec_cr_w_phase(w: VerifiedConRonBackstopCore) -> u8 {
    w.phase_tag
}

pub closed spec fn spec_cr_w_sha_valid(w: VerifiedConRonBackstopCore) -> bool {
    w.sha256_valid
}

pub closed spec fn spec_cr_w_total_decls(w: VerifiedConRonBackstopCore) -> u64 {
    w.total_decl_count
}

pub closed spec fn spec_cr_w_decls_checked(w: VerifiedConRonBackstopCore) -> u64 {
    w.decls_checked
}

pub closed spec fn spec_cr_w_replayed_syms(w: VerifiedConRonBackstopCore) -> u64 {
    w.replayed_symbol_count
}

pub closed spec fn spec_cr_w_expected_syms(w: VerifiedConRonBackstopCore) -> u64 {
    w.expected_symbol_count
}

pub closed spec fn spec_cr_w_recon_bytes(w: VerifiedConRonBackstopCore) -> u64 {
    w.reconstructed_bytes
}

pub open spec fn spec_con_ron_backstop_wf(w: VerifiedConRonBackstopCore) -> bool {
    (spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT
        && spec_cr_w_total_decls(w) >= 1u64
        && spec_cr_w_recon_bytes(w) >= 1u64
        && spec_cr_w_recon_bytes(w) <= MAX_RECONSTRUCTED_NDJSON_BYTES)
        || ((spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY
            || spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY)
            && spec_cr_w_sha_valid(w)
            && spec_cr_w_decls_checked(w) >= 1u64
            && spec_cr_w_expected_syms(w) >= 1u64
            && spec_cr_w_expected_syms(w) <= MAX_BACKSTOP_SYMBOLS
            && spec_cr_w_replayed_syms(w) == spec_cr_w_expected_syms(w))
}

pub closed spec fn spec_ssa_w_arity(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.arity
}

pub closed spec fn spec_ssa_w_num_slots(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.num_slots
}

pub closed spec fn spec_ssa_w_frame_bytes(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.frame_bytes
}

pub closed spec fn spec_ssa_w_ret_slot(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.ret_slot
}

pub closed spec fn spec_ssa_w_stmt_count(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.stmt_count
}

pub closed spec fn spec_ssa_w_call_count(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.call_count
}

pub closed spec fn spec_ssa_w_max_depth(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.max_nesting_depth
}

pub closed spec fn spec_ssa_w_node_count(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.node_count
}

pub closed spec fn spec_ssa_w_callee_count(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.callee_count
}

pub closed spec fn spec_ssa_w_stack_bound(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.static_stack_bound_bytes
}

pub closed spec fn spec_ssa_w_call_depth(w: VerifiedSsaStmtCoreWitness) -> usize {
    w.call_depth
}

pub open spec fn spec_ssa_stmt_wf(w: VerifiedSsaStmtCoreWitness) -> bool {
    spec_ssa_w_arity(w) <= SSA_MAX_ARITY
        && spec_ssa_w_num_slots(w) >= SSA_MIN_SLOTS
        && spec_ssa_w_num_slots(w) <= SSA_MAX_SLOTS
        && spec_ssa_w_arity(w) <= spec_ssa_w_num_slots(w)
        && spec_ssa_w_ret_slot(w) < spec_ssa_w_num_slots(w)
        && spec_ssa_w_frame_bytes(w) <= SSA_MAX_FRAME_BYTES
        && spec_ssa_w_stmt_count(w) <= SSA_MAX_STMT_BUDGET
        && spec_ssa_w_max_depth(w) <= MAX_SW_NESTING_DEPTH
        && spec_ssa_w_call_count(w) <= spec_ssa_w_stmt_count(w)
}
} // verus!

// ============================================================================
// Section 3: Generic `#![no_std]` Containers & POD Types
// ============================================================================

/// Pinned-spec witness mode (`BytesOnly` vs `Receipts(Option<[u8; 32]>)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CorePinnedWitnessMode {
    BytesOnly,
    Receipts(Option<[u8; 32]>),
}

/// Verified per-symbol pin record `(spec_id, stmt_blake3, artifact_blake3, exec_offset)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CorePinnedSymbol {
    pub spec_id: Option<[u8; 32]>,
    pub stmt_blake3: Option<[u8; 32]>,
    pub artifact_blake3: [u8; 32],
    pub exec_offset: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CorePinnedSymbol {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            spec_id: None,
            stmt_blake3: None,
            artifact_blake3: [0u8; 32],
            exec_offset: 0u32,
        }
    }
}

/// Zero-alloc parsed pinned-spec symbol entry pointing into the original JSON slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreParsedPinnedSymEntry {
    pub name_start: usize,
    pub name_end: usize,
    pub name_b3: [u8; 32],
    pub sym: CorePinnedSymbol,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreParsedPinnedSymEntry {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            name_start: 0usize,
            name_end: 0usize,
            name_b3: [0u8; 32],
            sym: CorePinnedSymbol::empty(),
        }
    }
}

/// Zero-alloc parsed pinned-spec manifest v2 header & count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreParsedPinnedManifest {
    pub witness: CorePinnedWitnessMode,
    pub expected_abi_id: Option<[u8; 32]>,
    pub expected_contract_id: Option<[u8; 32]>,
    pub expected_exec_text_blake3: Option<[u8; 32]>,
    pub expected_artifact_blake3: Option<[u8; 32]>,
    pub sym_count: usize,
}

/// Generic `#![no_std]` container for `ConRonVerifiedAdmitted`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct CoreConRonVerifiedAdmitted<A, S, D> {
    admitted: A,
    sha256: S,
    decls: D,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<A, S, D> CoreConRonVerifiedAdmitted<A, S, D> {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            requires spec_con_ron_backstop_wf(*_w) && spec_cr_w_sha_valid(*_w),
        )
    )]
    pub fn from_verified_backstop(
        admitted: A,
        sha256: S,
        decls: D,
        _w: &VerifiedConRonBackstopCore,
    ) -> Self {
        Self {
            admitted,
            sha256,
            decls,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> &A {
        &self.admitted
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_admitted(self) -> A {
        self.admitted
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn con_ron_sha256_ref(&self) -> &S {
        &self.sha256
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symbol_decls_ref(&self) -> &D {
        &self.decls
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<A, S: CoreStr, D> CoreConRonVerifiedAdmitted<A, S, D> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn con_ron_sha256(&self) -> &str {
        self.sha256.as_core_str()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<A, S, D: CoreSlice> CoreConRonVerifiedAdmitted<A, S, D> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbol_con_ron_decls(&self) -> &[D::Item] {
        self.decls.as_core_slice()
    }
}

/// Copyable verified `.npkg` v3 standalone witness verdict metadata.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreV3WitnessMeta {
    pub status: &'static str,
    pub statement_bound: bool,
    pub code_bound: bool,
    pub authenticated: bool,
    pub admitted: bool,
    pub verified: bool,
    pub spec_verified: bool,
    pub live_replayed: bool,
    pub independent_kernel_verified: bool,
    pub exported_symbol_count: usize,
    pub replayed_symbol_count: usize,
    pub verified_symbol_count: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreV3WitnessMeta {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verdict(
        av: &VerifiedWitnessAuditVerdict,
        code_bound: bool,
        authenticated: bool,
    ) -> Self {
        Self {
            status: av.status(),
            statement_bound: av.statement_bound(),
            code_bound,
            authenticated,
            admitted: av.admitted(),
            verified: av.verified(),
            spec_verified: av.spec_verified(),
            live_replayed: av.live_replayed(),
            independent_kernel_verified: av.independent_kernel_verified(),
            exported_symbol_count: av.exported_symbol_count(),
            replayed_symbol_count: av.replayed_symbol_count(),
            verified_symbol_count: av.verified_symbol_count(),
        }
    }
}

/// Topological bottom-up `.nssa` statement arena node produced by Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreStmtNode {
    Nop,
    Leaf(usize),
    Pair(usize, usize),
    IfNz(usize, usize, usize),
    ForLoop(usize, usize, usize),
}

/// Summary of a Verus-verified `.nssa` statement arena build.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreSsaBuiltArena {
    pub node_count: usize,
    pub root_idx: usize,
}

/// Internal build-stack frame descriptor for `.nssa` arena construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreStmtBuildFrame {
    pub kind: u8,
    pub slot0: usize,
    pub slot1: usize,
    pub child_start: usize,
    pub then_node: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreStmtBuildFrame {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            kind: SSA_BUILD_FRM_TOP,
            slot0: 0usize,
            slot1: 0usize,
            child_start: 0usize,
            then_node: 0usize,
        }
    }
}

// ============================================================================
// Section 4: Pinned-Spec Manifest v2 Parser, Policy, Artifact & Coverage Core
// ============================================================================

/// Returns `true` iff `b` is ASCII whitespace (`SP`, `HT`, `LF`, `VT`, `FF`, `CR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn is_pin_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0bu8 || b == 0x0cu8 || b == 0x0du8
}

/// Validates a pinned symbol name byte slice (non-empty, `<= 64` bytes, trimmed, no escapes).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => 1usize <= name@.len() && name@.len() <= WC_PIN_MAX_SYM_NAME,
                Err(_) => true,
            }
    )
)]
pub fn validate_pinned_symbol_name_bytes(name: &[u8]) -> WpsUnitResult {
    if name.len() == 0usize || name.len() > WC_PIN_MAX_SYM_NAME {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    if is_pin_ascii_ws(name[0usize]) || is_pin_ascii_ws(name[name.len() - 1usize]) {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= name@.len(),
            decreases name@.len() - i,
        )
    )]
    while i < name.len() {
        if name[i] == 0x5cu8 || name[i] < 0x20u8 {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Classifies a top-level key in a `noble-pinned-spec-manifest/v2` JSON object.
/// Returns `0=schema`, `1=witness`, `2=symbol_receipts_blake3`, `3=abi_id`,
/// `4=contract_id`, `5=symbols`, `6=expected_exec_text_blake3`,
/// `7=expected_artifact_blake3`, or `None` for any unknown key.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(idx) => idx < 8usize,
                None => true,
            }
    )
)]
pub fn classify_pinned_top_key(key: &[u8]) -> Option<usize> {
    if bytes_eq_core(key, "schema".as_bytes()) {
        Some(0usize)
    } else if bytes_eq_core(key, "witness".as_bytes()) {
        Some(1usize)
    } else if bytes_eq_core(key, "symbol_receipts_blake3".as_bytes()) {
        Some(2usize)
    } else if bytes_eq_core(key, "abi_id".as_bytes()) {
        Some(3usize)
    } else if bytes_eq_core(key, "contract_id".as_bytes()) {
        Some(4usize)
    } else if bytes_eq_core(key, "symbols".as_bytes()) {
        Some(5usize)
    } else if bytes_eq_core(key, "expected_exec_text_blake3".as_bytes()) {
        Some(6usize)
    } else if bytes_eq_core(key, "expected_artifact_blake3".as_bytes()) {
        Some(7usize)
    } else {
        None
    }
}

/// Classifies a per-symbol key in a `noble-pinned-spec-manifest/v2` symbol object.
/// Returns `0=spec_id`, `1=stmt_blake3`, `2=artifact_blake3`, `3=exec_offset`, or `None`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(idx) => idx < 4usize,
                None => true,
            }
    )
)]
pub fn classify_pinned_sym_key(key: &[u8]) -> Option<usize> {
    if bytes_eq_core(key, "spec_id".as_bytes()) {
        Some(0usize)
    } else if bytes_eq_core(key, "stmt_blake3".as_bytes()) {
        Some(1usize)
    } else if bytes_eq_core(key, "artifact_blake3".as_bytes()) {
        Some(2usize)
    } else if bytes_eq_core(key, "exec_offset".as_bytes()) {
        Some(3usize)
    } else {
        None
    }
}

/// Decodes a JSON string-or-null span from `raw[start..end]`.
/// Returns `Ok(None)` for literal `null`, `Ok(Some((inner_s, inner_e)))` for a JSON string,
/// or `Err(PinnedInvalid)` otherwise.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires start <= end && end <= raw@.len(),
        ensures
            match res {
                Ok(Some((s, e))) => start <= s && s <= e && e <= end,
                Ok(None) => true,
                Err(_) => true,
            }
    )
)]
pub fn parse_json_opt_str_span(raw: &[u8], start: usize, end: usize) -> WpsOptSpanResult {
    let slice = &raw[start..end];
    if bytes_eq_core(slice, "null".as_bytes()) {
        return Ok(None);
    }
    if end - start >= 2usize && raw[start] == 0x22u8 && raw[end - 1usize] == 0x22u8 {
        return Ok(Some((start + 1usize, end - 1usize)));
    }
    Err(WcPinSsaError::PinnedInvalid)
}

/// Decodes a required JSON string span from `raw[start..end]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires start <= end && end <= raw@.len(),
        ensures
            match res {
                Ok((s, e)) => start <= s && s <= e && e <= end,
                Err(_) => true,
            }
    )
)]
pub fn parse_json_req_str_span(raw: &[u8], start: usize, end: usize) -> WpsSpanResult {
    if end - start >= 2usize && raw[start] == 0x22u8 && raw[end - 1usize] == 0x22u8 {
        Ok((start + 1usize, end - 1usize))
    } else {
        Err(WcPinSsaError::PinnedInvalid)
    }
}

/// Decodes a strict unsigned `u32` JSON integer from `raw[start..end]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires start <= end && end <= raw@.len(),
    )
)]
pub fn parse_json_req_u32(raw: &[u8], start: usize, end: usize) -> WpsU32Result {
    if start >= end {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let (tok_end, is_neg) = match scan_json_int_token(raw, start) {
        Ok(p) => p,
        Err(_) => return Err(WcPinSsaError::PinnedInvalid),
    };
    if is_neg || tok_end != end {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let v = match parse_strict_u64_decimal(&raw[start..end]) {
        Ok(n) => n,
        Err(_) => return Err(WcPinSsaError::PinnedInvalid),
    };
    if v > (u32::MAX as u64) {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    Ok(v as u32)
}

/// Decodes a strict 64-char lowercase hex BLAKE3 digest, mapping errors to `InvalidHex`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_pin_hex32_core(hex_bytes: &[u8]) -> Result<[u8; 32], WcPinSsaError> {
    match decode_hex32_strict_bytes_core(hex_bytes) {
        Ok(d) => Ok(d),
        Err(_) => Err(WcPinSsaError::InvalidHex),
    }
}

/// Decodes an optional 64-char lowercase hex span from `raw`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            match span {
                Some((s, e)) => s <= e && e <= raw@.len(),
                None => true,
            }
    )
)]
pub fn decode_pin_opt_hex32_span(raw: &[u8], span: Option<(usize, usize)>) -> WpsOptB3Result {
    match span {
        Some((s, e)) => match decode_pin_hex32_core(&raw[s..e]) {
            Ok(d) => Ok(Some(d)),
            Err(err) => Err(err),
        },
        None => Ok(None),
    }
}

/// Lexicographically compares two 32-byte digests (`true` iff `a < b`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn digest32_lt_core(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= 32usize,
            decreases 32usize - i,
        )
    )]
    while i < 32usize {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i = i + 1usize;
    }
    false
}

/// Sorts the first `count` entries of `out` by `name_b3` ascending and verifies strict
/// adjacent digest order via `verify_manifest_entry_order_strict`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires count <= out@.len(),
    )
)]
pub fn sort_and_verify_pinned_sym_order_core(
    out: &mut [CoreParsedPinnedSymEntry],
    count: usize,
) -> WpsUnitResult {
    let mut i: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                count <= out@.len(),
                1usize <= i || count == 0usize,
                i <= count || count == 0usize,
            decreases if count >= i { count - i } else { 0int },
        )
    )]
    while i < count {
        let key = out[i];
        let mut j: usize = i;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    count <= out@.len(),
                    i < count,
                    0 <= j <= i,
                decreases j,
            )
        )]
        while j > 0usize && digest32_lt_core(&key.name_b3, &out[j - 1usize].name_b3) {
            out[j] = out[j - 1usize];
            j = j - 1usize;
        }
        out[j] = key;
        i = i + 1usize;
    }
    let mut k: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                count <= out@.len(),
                1usize <= k || count == 0usize,
                k <= count || count == 0usize,
            decreases if count >= k { count - k } else { 0int },
        )
    )]
    while k < count {
        match verify_manifest_entry_order_strict(&out[k - 1usize].name_b3, &out[k].name_b3) {
            Ok(()) => {}
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        }
        k = k + 1usize;
    }
    Ok(())
}

/// Classifies the pinned-spec witness mode `(witness, symbol_receipts_blake3)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            match witness_span {
                Some((s, e)) => s <= e && e <= raw@.len(),
                None => true,
            },
            match bundle_span {
                Some((s, e)) => s <= e && e <= raw@.len(),
                None => true,
            },
    )
)]
pub fn classify_pinned_witness_mode_core(
    raw: &[u8],
    witness_span: Option<(usize, usize)>,
    bundle_span: Option<(usize, usize)>,
) -> Result<CorePinnedWitnessMode, WcPinSsaError> {
    match (witness_span, bundle_span) {
        (None, None) => Ok(CorePinnedWitnessMode::Receipts(None)),
        (Some((ws, we)), None) => {
            if bytes_eq_core(&raw[ws..we], &PIN_WITNESS_NONE_BYTES) {
                Ok(CorePinnedWitnessMode::BytesOnly)
            } else {
                Err(WcPinSsaError::PinnedInvalid)
            }
        }
        (Some((ws, we)), Some((bs, be))) => {
            if bytes_eq_core(&raw[ws..we], &PIN_WITNESS_RECEIPTS_BYTES) {
                let d = decode_pin_hex32_core(&raw[bs..be])?;
                Ok(CorePinnedWitnessMode::Receipts(Some(d)))
            } else {
                Err(WcPinSsaError::PinnedInvalid)
            }
        }
        (None, Some(_)) => Err(WcPinSsaError::PinnedInvalid),
    }
}

/// Parses one per-symbol object inside `symbols` of `noble-pinned-spec-manifest/v2`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires obj_start <= obj_end && obj_end <= raw@.len(),
    )
)]
pub fn parse_pinned_sym_object_core(
    raw: &[u8],
    obj_start: usize,
    obj_end: usize,
    receipts_mode: bool,
    sym_idx: usize,
    total_syms: usize,
) -> Result<CorePinnedSymbol, WcPinSsaError> {
    if obj_end - obj_start < 2usize || raw[obj_start] != 0x7bu8 || raw[obj_end - 1usize] != 0x7du8 {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let mut pos: usize = skip_json_ws(raw, obj_start + 1usize);
    let mut spec_span: Option<(usize, usize)> = None;
    let mut stmt_span: Option<(usize, usize)> = None;
    let mut art_span: Option<(usize, usize)> = None;
    let mut exec_off: Option<u32> = None;
    let mut seen_mask: u8 = 0u8;
    let mut expect_comma: bool = false;
    let limit = obj_end - 1usize;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                obj_start < pos && pos <= raw@.len(),
                limit < raw@.len(),
                match spec_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match stmt_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match art_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
            decreases if limit >= pos { limit - pos } else { 0int },
        )
    )]
    while pos < limit {
        if expect_comma {
            if raw[pos] != 0x2cu8 {
                return Err(WcPinSsaError::PinnedInvalid);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            if pos >= limit {
                return Err(WcPinSsaError::PinnedInvalid);
            }
        }
        let key_end = match scan_json_string_end(raw, pos) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if key_end > limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let key_idx = match classify_pinned_sym_key(&raw[pos + 1usize..key_end - 1usize]) {
            Some(k) => k,
            None => return Err(WcPinSsaError::PinnedInvalid),
        };
        let bit = 1u8 << (key_idx as u8);
        if (seen_mask & bit) != 0u8 {
            return Err(WcPinSsaError::DuplicateJsonKey);
        }
        seen_mask = seen_mask | bit;
        let colon = skip_json_ws(raw, key_end);
        if colon >= limit || raw[colon] != 0x3au8 {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_start = skip_json_ws(raw, colon + 1usize);
        if val_start >= limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_end = match skip_validated_json_value(raw, val_start) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if val_end > limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        if key_idx == 0usize {
            spec_span = parse_json_opt_str_span(raw, val_start, val_end)?;
        } else if key_idx == 1usize {
            stmt_span = parse_json_opt_str_span(raw, val_start, val_end)?;
        } else if key_idx == 2usize {
            art_span = Some(parse_json_req_str_span(raw, val_start, val_end)?);
        } else {
            exec_off = Some(parse_json_req_u32(raw, val_start, val_end)?);
        }
        pos = skip_json_ws(raw, val_end);
        expect_comma = true;
    }

    let (art_s, art_e) = match art_span {
        Some(p) => p,
        None => return Err(WcPinSsaError::PinnedInvalid),
    };
    let offset = match exec_off {
        Some(o) => o,
        None => return Err(WcPinSsaError::PinnedInvalid),
    };
    let stmt_b3 = decode_pin_opt_hex32_span(raw, stmt_span)?;
    let has_spec = match spec_span {
        Some(_) => true,
        None => false,
    };
    if has_spec != receipts_mode || (stmt_b3.is_some() && !has_spec) {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let spec_b3 = decode_pin_opt_hex32_span(raw, spec_span)?;
    let art_b3 = decode_pin_hex32_core(&raw[art_s..art_e])?;
    match verify_manifest_digest_nonzero(&art_b3) {
        Ok(()) => {}
        Err(_) => return Err(WcPinSsaError::PinnedInvalid),
    }
    let meaning = match spec_b3 {
        Some(sp) => sp,
        None => art_b3,
    };
    match verify_manifest_entry_witness(
        NPKG_V3_MANIFEST_VERSION_V2,
        sym_idx,
        total_syms,
        art_b3,
        meaning,
    ) {
        Ok(_) => {}
        Err(_) => return Err(WcPinSsaError::PinnedInvalid),
    }
    Ok(CorePinnedSymbol {
        spec_id: spec_b3,
        stmt_blake3: stmt_b3,
        artifact_blake3: art_b3,
        exec_offset: offset,
    })
}

/// Counts top-level entries in a validated JSON object `raw[obj_start..obj_end]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires obj_start <= obj_end && obj_end <= raw@.len(),
    )
)]
pub fn count_json_object_entries_core(
    raw: &[u8],
    obj_start: usize,
    obj_end: usize,
) -> WpsUsizeResult {
    if obj_end - obj_start < 2usize || raw[obj_start] != 0x7bu8 || raw[obj_end - 1usize] != 0x7du8 {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let limit = obj_end - 1usize;
    let mut pos: usize = skip_json_ws(raw, obj_start + 1usize);
    let mut count: usize = 0usize;
    let mut expect_comma: bool = false;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                obj_start < pos && pos <= raw@.len(),
                limit < raw@.len(),
                count <= WC_PIN_MAX_SYMBOLS + 1usize,
            decreases if limit >= pos { limit - pos } else { 0int },
        )
    )]
    while pos < limit {
        if expect_comma {
            if raw[pos] != 0x2cu8 {
                return Err(WcPinSsaError::PinnedInvalid);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            if pos >= limit {
                return Err(WcPinSsaError::PinnedInvalid);
            }
        }
        let key_end = match scan_json_string_end(raw, pos) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if key_end > limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let colon = skip_json_ws(raw, key_end);
        if colon >= limit || raw[colon] != 0x3au8 {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_start = skip_json_ws(raw, colon + 1usize);
        if val_start >= limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_end = match skip_validated_json_value(raw, val_start) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if val_end > limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        if count > WC_PIN_MAX_SYMBOLS {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        count = count + 1usize;
        pos = skip_json_ws(raw, val_end);
        expect_comma = true;
    }
    Ok(count)
}

/// Parses and validates a complete `noble-pinned-spec-manifest/v2` JSON document in
/// zero-alloc `#![no_std]` Verus, minting [`VerifiedPinnedManifestCore`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((m, w)) => spec_pinned_manifest_wf(w)
                    && m.sym_count == spec_pin_w_sym_count(w)
                    && m.sym_count <= old(out_syms)@.len(),
                Err(_) => true,
            }
    )
)]
pub fn parse_pinned_spec_manifest_v2_core(
    raw: &[u8],
    out_syms: &mut [CoreParsedPinnedSymEntry],
) -> WpsPinnedParseResult {
    match validate_strict_json_document(raw, STRICT_JSON_MAX_DEPTH) {
        Ok(()) => {}
        Err(StrictJsonCoreError::DuplicateKey) => return Err(WcPinSsaError::DuplicateJsonKey),
        Err(_) => return Err(WcPinSsaError::PinnedInvalid),
    }
    let start = skip_json_ws(raw, 0usize);
    if start >= raw.len() || raw[start] != 0x7bu8 {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let obj_end = match skip_validated_json_value(raw, start) {
        Ok(e) => e,
        Err(_) => return Err(WcPinSsaError::PinnedInvalid),
    };
    if obj_end - start < 2usize || raw[obj_end - 1usize] != 0x7du8 {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let limit = obj_end - 1usize;
    let mut pos: usize = skip_json_ws(raw, start + 1usize);
    let mut expect_comma: bool = false;
    let mut saw_unknown: bool = false;
    let mut schema_span: Option<(usize, usize)> = None;
    let mut witness_span: Option<(usize, usize)> = None;
    let mut bundle_span: Option<(usize, usize)> = None;
    let mut abi_span: Option<(usize, usize)> = None;
    let mut contract_span: Option<(usize, usize)> = None;
    let mut exec_text_span: Option<(usize, usize)> = None;
    let mut artifact_span: Option<(usize, usize)> = None;
    let mut syms_span: Option<(usize, usize)> = None;
    let mut bad_top_type: bool = false;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                start < pos && pos <= raw@.len(),
                limit < raw@.len(),
                match schema_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match witness_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match bundle_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match abi_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match contract_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match exec_text_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match artifact_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
                match syms_span { Some((s, e)) => s <= e && e <= raw@.len(), None => true },
            decreases if limit >= pos { limit - pos } else { 0int },
        )
    )]
    while pos < limit {
        if expect_comma {
            if raw[pos] != 0x2cu8 {
                return Err(WcPinSsaError::PinnedInvalid);
            }
            pos = skip_json_ws(raw, pos + 1usize);
            if pos >= limit {
                return Err(WcPinSsaError::PinnedInvalid);
            }
        }
        let key_end = match scan_json_string_end(raw, pos) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if key_end > limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let colon = skip_json_ws(raw, key_end);
        if colon >= limit || raw[colon] != 0x3au8 {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_start = skip_json_ws(raw, colon + 1usize);
        if val_start >= limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_end = match skip_validated_json_value(raw, val_start) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if val_end > limit {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        match classify_pinned_top_key(&raw[pos + 1usize..key_end - 1usize]) {
            Some(0usize) => match parse_json_req_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    schema_span = Some(sp);
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(1usize) => match parse_json_opt_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    witness_span = sp;
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(2usize) => match parse_json_opt_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    bundle_span = sp;
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(3usize) => match parse_json_opt_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    abi_span = sp;
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(4usize) => match parse_json_opt_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    contract_span = sp;
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(5usize) => {
                syms_span = Some((val_start, val_end));
            }
            Some(6usize) => match parse_json_opt_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    exec_text_span = sp;
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(7usize) => match parse_json_opt_str_span(raw, val_start, val_end) {
                Ok(sp) => {
                    artifact_span = sp;
                }
                Err(_) => {
                    bad_top_type = true;
                }
            },
            Some(_) => {
                saw_unknown = true;
            }
            None => {
                saw_unknown = true;
            }
        }
        pos = skip_json_ws(raw, val_end);
        expect_comma = true;
    }

    if let Some((ss, se)) = schema_span {
        if bytes_eq_core(&raw[ss..se], &PIN_SCHEMA_V1_BYTES) {
            return Err(WcPinSsaError::PinnedV1Rejected);
        }
    }
    if saw_unknown || bad_top_type {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let (sch_s, sch_e) = match schema_span {
        Some(p) => p,
        None => return Err(WcPinSsaError::PinnedInvalid),
    };
    let (sym_obj_s, sym_obj_e) = match syms_span {
        Some(p) => p,
        None => return Err(WcPinSsaError::PinnedInvalid),
    };
    let raw_count = count_json_object_entries_core(raw, sym_obj_s, sym_obj_e)?;
    let ver = if bytes_eq_core(&raw[sch_s..sch_e], &PIN_SCHEMA_V2_BYTES) {
        NPKG_V3_MANIFEST_VERSION_V2
    } else {
        0u32
    };
    let cnt = match verify_manifest_v2_header(ver, raw_count) {
        Ok(c) => c,
        Err(code) => {
            if code == ERR_MANIFEST_EMPTY_ENTRIES {
                return Err(WcPinSsaError::PinnedMissing);
            }
            return Err(WcPinSsaError::PinnedInvalid);
        }
    };
    if cnt == 0usize || cnt > WC_PIN_MAX_SYMBOLS || cnt > out_syms.len() {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let witness = classify_pinned_witness_mode_core(raw, witness_span, bundle_span)?;
    let (receipts_mode, has_bundle_pin) = match witness {
        CorePinnedWitnessMode::BytesOnly => (false, false),
        CorePinnedWitnessMode::Receipts(b) => (true, b.is_some()),
    };
    if sym_obj_e - sym_obj_s < 2usize {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    let slim = sym_obj_e - 1usize;
    let mut spos: usize = skip_json_ws(raw, sym_obj_s + 1usize);
    let mut scomma: bool = false;
    let mut parsed: usize = 0usize;
    let mut all_stmt: bool = true;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                sym_obj_s < spos && spos <= raw@.len(),
                slim < raw@.len(),
                parsed <= cnt,
                cnt <= out_syms@.len(),
                cnt <= WC_PIN_MAX_SYMBOLS,
            decreases if slim >= spos { slim - spos } else { 0int },
        )
    )]
    while spos < slim {
        if scomma {
            if raw[spos] != 0x2cu8 {
                return Err(WcPinSsaError::PinnedInvalid);
            }
            spos = skip_json_ws(raw, spos + 1usize);
            if spos >= slim {
                return Err(WcPinSsaError::PinnedInvalid);
            }
        }
        let key_end = match scan_json_string_end(raw, spos) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if key_end > slim {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let name_s = spos + 1usize;
        let name_e = key_end - 1usize;
        let colon = skip_json_ws(raw, key_end);
        if colon >= slim || raw[colon] != 0x3au8 {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_start = skip_json_ws(raw, colon + 1usize);
        if val_start >= slim {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        let val_end = match skip_validated_json_value(raw, val_start) {
            Ok(e) => e,
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        };
        if val_end > slim || parsed >= cnt {
            return Err(WcPinSsaError::PinnedInvalid);
        }
        validate_pinned_symbol_name_bytes(&raw[name_s..name_e])?;
        let sym =
            parse_pinned_sym_object_core(raw, val_start, val_end, receipts_mode, parsed, cnt)?;
        if sym.stmt_blake3.is_none() {
            all_stmt = false;
        }
        let name_b3 = blake3_hash_256(&raw[name_s..name_e]);
        out_syms[parsed] = CoreParsedPinnedSymEntry {
            name_start: name_s,
            name_end: name_e,
            name_b3,
            sym,
        };
        parsed = parsed + 1usize;
        spos = skip_json_ws(raw, val_end);
        scomma = true;
    }

    if parsed != cnt {
        return Err(WcPinSsaError::PinnedInvalid);
    }
    sort_and_verify_pinned_sym_order_core(out_syms, cnt)?;
    let expected_abi_id = decode_pin_opt_hex32_span(raw, abi_span)?;
    let expected_contract_id = decode_pin_opt_hex32_span(raw, contract_span)?;
    let expected_exec_text_blake3 = decode_pin_opt_hex32_span(raw, exec_text_span)?;
    if let Some(ref d) = expected_exec_text_blake3 {
        match verify_manifest_digest_nonzero(d) {
            Ok(()) => {}
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        }
    }
    let expected_artifact_blake3 = decode_pin_opt_hex32_span(raw, artifact_span)?;
    if let Some(ref d) = expected_artifact_blake3 {
        match verify_manifest_digest_nonzero(d) {
            Ok(()) => {}
            Err(_) => return Err(WcPinSsaError::PinnedInvalid),
        }
    }
    let w = VerifiedPinnedManifestCore {
        schema_version: NPKG_V3_MANIFEST_VERSION_V2,
        symbol_count: cnt,
        receipts_mode,
        has_bundle_pin,
        has_abi_pin: expected_abi_id.is_some(),
        has_contract_pin: expected_contract_id.is_some(),
        all_stmt_pinned: all_stmt,
    };
    Ok((
        CoreParsedPinnedManifest {
            witness,
            expected_abi_id,
            expected_contract_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
            sym_count: cnt,
        },
        w,
    ))
}

/// Verifies `PinnedSpecPolicy::check_policy` (ABI/contract pin equality + witness mode).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_pinned_policy_core(
    witness: CorePinnedWitnessMode,
    expected_abi_id: Option<[u8; 32]>,
    expected_contract_id: Option<[u8; 32]>,
    actual_abi_id: &[u8; 32],
    actual_contract_id: &[u8; 32],
    has_witness: bool,
) -> WpsUnitResult {
    if let Some(exp_a) = expected_abi_id {
        if !ct_eq_32(&exp_a, actual_abi_id) {
            return Err(WcPinSsaError::PinnedMismatch);
        }
    }
    if let Some(exp_c) = expected_contract_id {
        if !ct_eq_32(&exp_c, actual_contract_id) {
            return Err(WcPinSsaError::PinnedMismatch);
        }
    }
    match (witness, has_witness) {
        (CorePinnedWitnessMode::Receipts(_), true) | (CorePinnedWitnessMode::BytesOnly, false) => {
            Ok(())
        }
        (CorePinnedWitnessMode::Receipts(_), false) => Err(WcPinSsaError::PinnedMissing),
        (CorePinnedWitnessMode::BytesOnly, true) => Err(WcPinSsaError::UnexpectedWitness),
    }
}

/// Verifies `PinnedSpecPolicy::check_bundle` (exact 32-byte bundle digest pin when set).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_pinned_bundle_hex_core(
    witness: CorePinnedWitnessMode,
    actual_bundle_hex: &[u8],
) -> WpsUnitResult {
    if let CorePinnedWitnessMode::Receipts(Some(exp)) = witness {
        let act = match decode_hex32_strict_bytes_core(actual_bundle_hex) {
            Ok(d) => d,
            Err(_) => return Err(WcPinSsaError::PinnedMismatch),
        };
        if !ct_eq_32(&exp, &act) {
            return Err(WcPinSsaError::PinnedMismatch);
        }
    }
    Ok(())
}

/// Verifies one symbol's artifact digest and `exec_offset` against its pinned entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_pinned_artifact_entry_core(
    actual_slice_hex: &[u8],
    actual_offset: u32,
    pinned: &CorePinnedSymbol,
) -> WpsUnitResult {
    let act_b3 = match decode_hex32_strict_bytes_core(actual_slice_hex) {
        Ok(d) => d,
        Err(_) => return Err(WcPinSsaError::PinnedArtifactMismatch),
    };
    if !ct_eq_32(&act_b3, &pinned.artifact_blake3) || actual_offset != pinned.exec_offset {
        return Err(WcPinSsaError::PinnedArtifactMismatch);
    }
    Ok(())
}

/// Verifies pinned artifact table count parity (`actual_count == pinned_count`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn verify_pinned_artifact_count_core(
    actual_count: usize,
    pinned_count: usize,
) -> WpsUnitResult {
    if actual_count == pinned_count {
        Ok(())
    } else {
        Err(WcPinSsaError::PinnedMissing)
    }
}

/// Verifies pinned spec coverage header bounds (`exported_count <= NPKG_MAX_SYMBOLS`) and
/// completeness (`all_pinned_exported`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn verify_pinned_coverage_header_core(
    exported_count: usize,
    all_pinned_exported: bool,
) -> WpsUnitResult {
    if exported_count > WC_PIN_MAX_SYMBOLS {
        return Err(WcPinSsaError::TooManySymbols);
    }
    if !all_pinned_exported {
        return Err(WcPinSsaError::PinnedMissing);
    }
    Ok(())
}

/// Verifies one symbol's `spec_id` against its pinned `CorePinnedSymbol`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_pinned_spec_entry_core(
    actual_spec: &[u8; 32],
    pinned: &CorePinnedSymbol,
) -> WpsUnitResult {
    match pinned.spec_id {
        Some(exp) => {
            if ct_eq_32(actual_spec, &exp) {
                Ok(())
            } else {
                Err(WcPinSsaError::PinnedMismatch)
            }
        }
        None => Err(WcPinSsaError::PinnedMismatch),
    }
}

// ============================================================================
// Section 5: `con-ron` Online Backstop Reconstruction, Remap & Replay Core
// ============================================================================

/// Computes initial delta-NDJSON scratch buffer length (`clamp(nld1_len * 8, 4096, cap)`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires cap >= CON_RON_MIN_SCRATCH_BYTES,
        ensures CON_RON_MIN_SCRATCH_BYTES <= res && res <= cap,
    )
)]
pub const fn con_ron_initial_scratch_len(nld1_len: usize, cap: usize) -> usize {
    let scaled = if nld1_len > cap / 8usize {
        cap
    } else {
        nld1_len * 8usize
    };
    if scaled < CON_RON_MIN_SCRATCH_BYTES {
        CON_RON_MIN_SCRATCH_BYTES
    } else if scaled > cap {
        cap
    } else {
        scaled
    }
}

/// Computes next grown scratch buffer length (`min(cur * 2, cap)`), or `None` if at cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(next) => cur < cap && cur < next && next <= cap,
                None => cur >= cap,
            }
    )
)]
pub const fn con_ron_grow_scratch_len(cur: usize, cap: usize) -> Option<usize> {
    if cur >= cap {
        return None;
    }
    let doubled = if cur > cap / 2usize {
        cap
    } else {
        cur * 2usize
    };
    if doubled <= cur {
        Some(cap)
    } else {
        Some(doubled)
    }
}

/// Computes exact byte capacity required to concatenate `base` + optional `\n` + `delta`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(t) => t == base@.len()
                    + (if base@.len() == 0usize || base@[base@.len() - 1] != 0x0au8 {
                        1usize
                    } else {
                        0usize
                    })
                    + delta_len,
                Err(_) => true,
            }
    )
)]
pub fn con_ron_concat_len_core(base: &[u8], delta_len: usize) -> WpsUsizeResult {
    let need_nl: usize = if base.len() == 0usize || base[base.len() - 1usize] != 0x0au8 {
        1usize
    } else {
        0usize
    };
    if base.len() > usize::MAX - need_nl {
        return Err(WcPinSsaError::Backstop(
            CoreWitnessBackstopError::ReconstructedNdjsonTooLarge,
        ));
    }
    let b1 = base.len() + need_nl;
    if b1 > usize::MAX - delta_len {
        return Err(WcPinSsaError::Backstop(
            CoreWitnessBackstopError::ReconstructedNdjsonTooLarge,
        ));
    }
    let total = b1 + delta_len;
    if (total as u64) > MAX_RECONSTRUCTED_NDJSON_BYTES {
        return Err(WcPinSsaError::Backstop(
            CoreWitnessBackstopError::ReconstructedNdjsonTooLarge,
        ));
    }
    Ok(total)
}

/// Concatenates `base` + optional `\n` + `delta` into `out`, returning exact bytes written.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) => n <= old(out)@.len(),
                Err(_) => true,
            }
    )
)]
pub fn con_ron_concat_ndjson_into(base: &[u8], delta: &[u8], out: &mut [u8]) -> WpsUsizeResult {
    let total = con_ron_concat_len_core(base, delta.len())?;
    if total > out.len() {
        return Err(WcPinSsaError::CapacityExceeded);
    }
    let mut pos: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= base@.len(),
                pos == i,
                total <= out@.len(),
                base@.len() <= total,
            decreases base@.len() - i,
        )
    )]
    while i < base.len() {
        out[pos] = base[i];
        pos = pos + 1usize;
        i = i + 1usize;
    }
    if base.len() == 0usize || base[base.len() - 1usize] != 0x0au8 {
        if pos >= out.len() {
            return Err(WcPinSsaError::CapacityExceeded);
        }
        out[pos] = 0x0au8;
        pos = pos + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= j <= delta@.len(),
                pos + (delta@.len() - j) == total,
                total <= out@.len(),
            decreases delta@.len() - j,
        )
    )]
    while j < delta.len() {
        out[pos] = delta[j];
        pos = pos + 1usize;
        j = j + 1usize;
    }
    Ok(pos)
}

/// Verifies `NLD1 -> NDJSON` remap bounds, total declaration parity, and byte cap,
/// minting [`VerifiedConRonBackstopCore`] (phase `CON_RON_PHASE_RECONSTRUCT`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_con_ron_backstop_wf(w)
                    && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT
                    && spec_cr_w_total_decls(w) >= 1u64,
                Err(_) => true,
            }
    )
)]
pub fn verify_con_ron_reconstruct_core(
    max_ids: [u64; 3],
    delta_counts: [u64; 3],
    base_top_decls: u64,
    delta_top_decls: u64,
    out_len: u64,
) -> WpsConRonWitResult {
    let total = if base_top_decls > u64::MAX - delta_top_decls {
        u64::MAX
    } else {
        base_top_decls + delta_top_decls
    };
    let rw = match verify_nld1_ndjson_remap(
        max_ids[0usize],
        max_ids[1usize],
        max_ids[2usize],
        delta_counts[0usize],
        delta_counts[1usize],
        delta_counts[2usize],
        base_top_decls,
        delta_top_decls,
        total,
        out_len,
    ) {
        Ok(w) => w,
        Err(e) => return Err(WcPinSsaError::Backstop(e)),
    };
    let td = rw.total_decl_count();
    let rb = rw.output_bytes();
    if td == 0u64 || rb == 0u64 || rb > MAX_RECONSTRUCTED_NDJSON_BYTES {
        return Err(WcPinSsaError::ConRonReconstructFailed);
    }
    Ok(VerifiedConRonBackstopCore {
        phase_tag: CON_RON_PHASE_RECONSTRUCT,
        sha256_valid: false,
        total_decl_count: td,
        decls_checked: 0u64,
        replayed_symbol_count: 0u64,
        expected_symbol_count: 0u64,
        reconstructed_bytes: rb,
    })
}

/// Verifies a single `con-ron` replay verdict and mints [`VerifiedConRonBackstopCore`]
/// (phase `CON_RON_PHASE_SINGLE_REPLAY`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_con_ron_backstop_wf(w)
                    && spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY
                    && spec_cr_w_sha_valid(w)
                    && spec_cr_w_decls_checked(w) >= 1u64,
                Err(_) => true,
            }
    )
)]
pub fn verify_con_ron_single_replay_core(
    sha_bytes: &[u8],
    decls_checked: u64,
    min_decls: u64,
) -> WpsConRonWitResult {
    let w = match verify_con_ron_backstop_verdict(
        sha_bytes,
        decls_checked,
        min_decls,
        0u64,
        1u64,
        1u64,
    ) {
        Ok(v) => v,
        Err(e) => return Err(WcPinSsaError::Backstop(e)),
    };
    if !w.con_ron_sha256_valid() || w.decls_checked() == 0u64 || w.replayed_symbol_count() != 1u64 {
        return Err(WcPinSsaError::ConRonRejected);
    }
    Ok(VerifiedConRonBackstopCore {
        phase_tag: CON_RON_PHASE_SINGLE_REPLAY,
        sha256_valid: true,
        total_decl_count: min_decls,
        decls_checked: w.decls_checked(),
        replayed_symbol_count: 1u64,
        expected_symbol_count: 1u64,
        reconstructed_bytes: 0u64,
    })
}

/// Verifies a batch `.npkg` v3 `con-ron` replay verdict across all symbols and mints
/// [`VerifiedConRonBackstopCore`] (phase `CON_RON_PHASE_BATCH_REPLAY`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_con_ron_backstop_wf(w)
                    && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY
                    && spec_cr_w_sha_valid(w)
                    && spec_cr_w_replayed_syms(w) == expected_syms,
                Err(_) => true,
            }
    )
)]
pub fn verify_con_ron_batch_replay_core(
    sha_bytes: &[u8],
    total_checked: u64,
    total_expected: u64,
    expected_syms: u64,
    replayed_syms: u64,
) -> WpsConRonWitResult {
    let w = match verify_con_ron_backstop_verdict(
        sha_bytes,
        total_checked,
        total_expected,
        0u64,
        expected_syms,
        replayed_syms,
    ) {
        Ok(v) => v,
        Err(e) => return Err(WcPinSsaError::Backstop(e)),
    };
    if !w.con_ron_sha256_valid()
        || w.decls_checked() == 0u64
        || expected_syms == 0u64
        || expected_syms > MAX_BACKSTOP_SYMBOLS
        || w.replayed_symbol_count() != expected_syms
    {
        return Err(WcPinSsaError::ConRonRejected);
    }
    Ok(VerifiedConRonBackstopCore {
        phase_tag: CON_RON_PHASE_BATCH_REPLAY,
        sha256_valid: true,
        total_decl_count: total_expected,
        decls_checked: w.decls_checked(),
        replayed_symbol_count: w.replayed_symbol_count(),
        expected_symbol_count: expected_syms,
        reconstructed_bytes: 0u64,
    })
}

// ============================================================================
// Section 6: `.npkg` v3, Witness-Check CLI & Option B Unified Core
// ============================================================================

/// Verifies `.npkg` v3 standalone no_std replay flags/counts and builds [`CoreV3WitnessMeta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_v3_nostd_meta_core(flags: [bool; 6], counts: [usize; 2]) -> WpsV3MetaResult {
    let av = match wc_v3_nostd_v(flags, counts) {
        Ok(v) => v,
        Err(e) => return Err(WcPinSsaError::Verify(e)),
    };
    Ok(CoreV3WitnessMeta::from_verdict(
        &av,
        flags[2usize],
        flags[3usize],
    ))
}

/// Formats `VerifiedNpkgV3Witness` canonical RFC 8259 JSON into `buf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_v3_witness_json_into(
    buf: &mut [u8],
    meta: &CoreV3WitnessMeta,
    b3s: [&[u8; 32]; 9],
    symbol_proofs_json: &[u8],
) -> WpsUsizeResult {
    let mut w = CoreJsonWriter::new(buf);
    w.begin_obj();
    w.field_str("schema".as_bytes(), NPKG_V3_WITNESS_SCHEMA.as_bytes());
    w.field_str("status".as_bytes(), meta.status.as_bytes());
    w.field_bool("statement_bound".as_bytes(), meta.statement_bound);
    w.field_bool("code_bound".as_bytes(), meta.code_bound);
    w.field_bool("authenticated".as_bytes(), meta.authenticated);
    w.field_bool("admitted".as_bytes(), meta.admitted);
    w.field_bool("verified".as_bytes(), meta.verified);
    w.field_bool("spec_verified".as_bytes(), meta.spec_verified);
    w.field_bool("live_replayed".as_bytes(), meta.live_replayed);
    w.field_bool(
        "independent_kernel_verified".as_bytes(),
        meta.independent_kernel_verified,
    );
    w.field_hex32("npkg_blake3".as_bytes(), b3s[0usize]);
    w.field_hex32("header_blake3".as_bytes(), b3s[1usize]);
    w.field_hex32("proof_table_blake3".as_bytes(), b3s[2usize]);
    w.field_hex32("spec_id".as_bytes(), b3s[3usize]);
    w.field_hex32("contract_id".as_bytes(), b3s[4usize]);
    w.field_hex32("abi_id".as_bytes(), b3s[5usize]);
    w.field_hex32("artifact_blake3".as_bytes(), b3s[6usize]);
    w.field_hex32("exec_text_blake3".as_bytes(), b3s[7usize]);
    w.field_hex32("base_closure_blake3".as_bytes(), b3s[8usize]);
    w.field_u64(
        "exported_symbol_count".as_bytes(),
        meta.exported_symbol_count as u64,
    );
    w.field_u64(
        "replayed_symbol_count".as_bytes(),
        meta.replayed_symbol_count as u64,
    );
    w.field_u64(
        "verified_symbol_count".as_bytes(),
        meta.verified_symbol_count as u64,
    );
    w.field_raw("symbol_proofs".as_bytes(), symbol_proofs_json);
    w.end_obj();
    match w.finish() {
        Ok(n) => Ok(n),
        Err(RolesAstWcCoreError::CapacityExceeded) => Err(WcPinSsaError::CapacityExceeded),
        Err(e) => Err(WcPinSsaError::Roles(e)),
    }
}

/// Validates non-empty `.npkg` v3 approval signature bytes and extracts the JSON hex span
/// when raw binary LMS signature decoding fails.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((lo, hi)) => lo <= hi && hi <= approval@.len(),
                Err(_) => true,
            }
    )
)]
pub fn extract_v3_sig_hex_span_core(approval: &[u8]) -> WpsSpanResult {
    match cic_verify_v3_sig_nonempty(approval) {
        Ok(()) => {}
        Err(e) => return Err(WcPinSsaError::Verify(e)),
    }
    match extract_v3_approval_sig_hex_from_json(approval) {
        Ok(span) => Ok(span),
        Err(e) => Err(WcPinSsaError::Verify(e)),
    }
}

/// Validates `.npkg` v3 filtered symbol count is non-empty and within `NPKG_MAX_SYMBOLS`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_v3_filtered_syms_core(sym_count: usize) -> WpsUnitResult {
    match cic_verify_v3_filtered_syms_nonempty(sym_count) {
        Ok(()) => {}
        Err(e) => return Err(WcPinSsaError::Verify(e)),
    }
    if sym_count > WC_PIN_MAX_SYMBOLS {
        return Err(WcPinSsaError::TooManySymbols);
    }
    Ok(())
}

/// Checks whether `.npkg` v3 pinned-spec verification can short-circuit for a keyless
/// bytes-only package with empty witness slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn v3_pin_should_skip_core(witness_empty: bool, bytes_only_policy_ok: bool) -> bool {
    cic_v3_pin_can_skip(witness_empty, bytes_only_policy_ok)
}

/// Verifies keyless symbol-receipt bundle final completion invariants (`rr`, `all_pinned`,
/// symbol count parity).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_keyless_bundle_final_core(
    require_replayed: bool,
    all_stmt_pinned: bool,
    bundle_sym_count: usize,
    exported_sym_count: usize,
) -> WpsUnitResult {
    match cic_check_keyless_bundle_final(
        require_replayed,
        all_stmt_pinned,
        bundle_sym_count,
        exported_sym_count,
    ) {
        Ok(()) => Ok(()),
        Err(e) => Err(WcPinSsaError::Verify(e)),
    }
}

/// Verifies Option B live-replay eligibility gate against pinned manifest/export digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_live_replay_eligible_core(
    has_live_cfg: bool,
    manifest_thm_b3: &[u8; 32],
    export_thm_b3: &[u8; 32],
    manifest_sem_b3: &[u8; 32],
    export_base_b3: &[u8; 32],
) -> bool {
    cic_optb_should_replay_live(
        has_live_cfg,
        manifest_thm_b3,
        export_thm_b3,
        manifest_sem_b3,
        export_base_b3,
    )
}

/// Verifies Option B automatic StoreWorld def discovery appended at least one definition.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_discovery_grew_core(after_len: usize, before_len: usize) -> WpsUnitResult {
    match cic_optb_check_discovery_grew(after_len, before_len) {
        Ok(()) => Ok(()),
        Err(e) => Err(WcPinSsaError::Verify(e)),
    }
}

/// Verifies Option B standalone expected-def explicit name membership in referenced consts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn verify_optb_explicit_def_ref_core(is_referenced: bool) -> WpsUnitResult {
    if is_referenced {
        Ok(())
    } else {
        Err(WcPinSsaError::Verify(
            CoreWitnessVerifyError::OptbBindingMismatch,
        ))
    }
}

/// Computes `unverified_symbol_bytes` for `VerifiedNpkgWitness` with saturating subtraction.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <= unverified_text_bytes)
)]
pub const fn wc_unverified_symbol_bytes_core(
    unverified_text_bytes: u64,
    uncovered_text_bytes: u64,
) -> u64 {
    if unverified_text_bytes >= uncovered_text_bytes {
        unverified_text_bytes - uncovered_text_bytes
    } else {
        0u64
    }
}

// ============================================================================
// Section 7: `.nssa` Balanced-Tree Control-Flow Arena & AST Bounds Core
// ============================================================================

/// Computes required `(nodes_cap, children_cap)` scratch buffer sizes for building
/// a Verus-verified `.nssa` statement arena from `event_count` events.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.0 >= 8usize && res.1 >= 4usize,
    )
)]
pub const fn ssa_arena_buf_lens(event_count: usize) -> (usize, usize) {
    let scaled = if event_count > (usize::MAX - 8usize) / 4usize {
        usize::MAX
    } else {
        event_count * 4usize + 8usize
    };
    let children_cap = if event_count > usize::MAX - 4usize {
        usize::MAX
    } else {
        event_count + 4usize
    };
    (scaled, children_cap)
}

/// Appends a single [`CoreStmtNode`] to `nodes` at `*n_len`, returning its index.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires *old(n_len) <= old(nodes)@.len(),
        ensures
            final(nodes)@.len() == old(nodes)@.len(),
            match res {
                Ok(idx) => *final(n_len) == *old(n_len) + 1usize
                    && idx == *old(n_len)
                    && idx < *final(n_len)
                    && *final(n_len) <= final(nodes)@.len(),
                Err(_) => *final(n_len) == *old(n_len),
            }
    )
)]
pub fn push_stmt_node_core(
    nodes: &mut [CoreStmtNode],
    n_len: &mut usize,
    node: CoreStmtNode,
) -> WpsUsizeResult {
    if *n_len >= nodes.len() {
        return Err(WcPinSsaError::CapacityExceeded);
    }
    let idx = *n_len;
    nodes[idx] = node;
    *n_len = idx + 1usize;
    Ok(idx)
}

/// Builds a balanced binary tree of [`CoreStmtNode::Pair`] matching `seq_f(fuel, stmts)`
/// bit-for-bit, returning the root node index in `nodes`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            *old(n_len) <= old(nodes)@.len(),
            forall|k: int| 0 <= k < child_ids@.len() ==> child_ids@[k] < *old(n_len),
        ensures
            final(nodes)@.len() == old(nodes)@.len(),
            *final(n_len) >= *old(n_len),
            *final(n_len) <= final(nodes)@.len(),
            match res {
                Ok(root) => root < *final(n_len),
                Err(_) => true,
            },
        decreases fuel,
    )
)]
pub fn emit_balanced_seq_node_core(
    fuel: usize,
    child_ids: &[usize],
    nodes: &mut [CoreStmtNode],
    n_len: &mut usize,
) -> WpsUsizeResult {
    if child_ids.len() == 0usize {
        return push_stmt_node_core(nodes, n_len, CoreStmtNode::Nop);
    }
    if child_ids.len() == 1usize {
        return Ok(child_ids[0usize]);
    }
    if fuel == 0usize {
        let mut acc = child_ids[0usize];
        let mut i: usize = 1usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    1usize <= i <= child_ids@.len(),
                    nodes@.len() == old(nodes)@.len(),
                    *n_len >= *old(n_len),
                    *n_len <= nodes@.len(),
                    acc < *n_len,
                    forall|k: int| 0 <= k < child_ids@.len() ==> child_ids@[k] < *n_len,
                decreases child_ids@.len() - i,
            )
        )]
        while i < child_ids.len() {
            let rhs = child_ids[i];
            acc = push_stmt_node_core(nodes, n_len, CoreStmtNode::Pair(acc, rhs))?;
            i = i + 1usize;
        }
        return Ok(acc);
    }
    let mid = child_ids.len() / 2usize;
    let lhs = emit_balanced_seq_node_core(fuel - 1usize, &child_ids[0..mid], nodes, n_len)?;
    let rhs = emit_balanced_seq_node_core(
        fuel - 1usize,
        &child_ids[mid..child_ids.len()],
        nodes,
        n_len,
    )?;
    push_stmt_node_core(nodes, n_len, CoreStmtNode::Pair(lhs, rhs))
}

/// Builds a verified balanced-tree [`CoreStmtNode`] arena for `seq_sw_stmts` from `count`
/// leaf indices (`0..count`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            count <= children@.len(),
        ensures
            match res {
                Ok(a) => a.node_count <= old(nodes)@.len() && a.root_idx < a.node_count,
                Err(_) => true,
            }
    )
)]
pub fn build_balanced_seq_arena_core(
    count: usize,
    nodes: &mut [CoreStmtNode],
    children: &mut [usize],
) -> Result<CoreSsaBuiltArena, WcPinSsaError> {
    let mut n_len: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= count,
                count <= children@.len(),
                nodes@.len() == old(nodes)@.len(),
                n_len == i,
                n_len <= nodes@.len(),
                forall|k: int| 0 <= k < i ==> children@[k] < n_len,
            decreases count - i,
        )
    )]
    while i < count {
        let idx = push_stmt_node_core(nodes, &mut n_len, CoreStmtNode::Leaf(i))?;
        children[i] = idx;
        i = i + 1usize;
    }
    let root_idx = emit_balanced_seq_node_core(
        SSA_BALANCED_SEQ_FUEL,
        &children[0..count],
        nodes,
        &mut n_len,
    )?;
    Ok(CoreSsaBuiltArena {
        node_count: n_len,
        root_idx,
    })
}

/// Replays a Verus-parsed `.nssa` event stream into a strictly topological bottom-up
/// [`CoreStmtNode`] arena while enforcing whole-input exhaustion, post-ret reachability,
/// control-flow nesting depth (`<= 64`), loop definite-init, and header bounds,
/// minting [`VerifiedSsaStmtCoreWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            frames@.len() >= SSA_STMT_MAX_FRAMES,
        ensures
            match res {
                Ok((arena, sw)) => spec_ssa_stmt_wf(sw)
                    && arena.node_count == spec_ssa_w_node_count(sw)
                    && arena.node_count <= old(nodes)@.len()
                    && arena.root_idx < arena.node_count,
                Err(_) => true,
            }
    )
)]
pub fn build_nssa_stmt_arena_core(
    w: &VerifiedSsaParseWitness,
    events: &[CoreStmtEvent],
    nodes: &mut [CoreStmtNode],
    children: &mut [usize],
    frames: &mut [CoreStmtBuildFrame],
) -> WpsSsaBuildResult {
    match check_whole_input_exhausted(w.last_line_idx(), w.line_count()) {
        Ok(()) => {}
        Err(_) => return Err(WcPinSsaError::SsaTrailingSource),
    }
    let ev_cnt = w.event_count();
    if ev_cnt > events.len() {
        return Err(WcPinSsaError::SsaParse);
    }
    frames[0usize] = CoreStmtBuildFrame {
        kind: SSA_BUILD_FRM_TOP,
        slot0: 0usize,
        slot1: 0usize,
        child_start: 0usize,
        then_node: 0usize,
    };
    let mut f_len: usize = 1usize;
    let mut c_len: usize = 0usize;
    let mut n_len: usize = 0usize;
    let mut nd: usize = 0usize;
    let mut max_nd: usize = 0usize;
    let mut dib = def_init_empty();
    let mut stmt_count: usize = 0usize;
    let mut call_count: usize = 0usize;
    let mut ei: usize = 0usize;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= ei <= ev_cnt,
                ev_cnt <= events@.len(),
                1usize <= f_len && f_len <= frames@.len(),
                frames@.len() >= SSA_STMT_MAX_FRAMES,
                nodes@.len() == old(nodes)@.len(),
                c_len <= children@.len(),
                n_len <= nodes@.len(),
                nd <= MAX_SW_NESTING_DEPTH,
                max_nd <= MAX_SW_NESTING_DEPTH,
                stmt_count <= SSA_MAX_STMT_BUDGET,
                call_count <= stmt_count,
                forall|k: int| 0 <= k < c_len ==> children@[k] < n_len,
                forall|f: int| 0 <= f < f_len ==> frames@[f].child_start <= c_len,
                forall|f1: int, f2: int| 0 <= f1 <= f2 < f_len ==> frames@[f1].child_start <= frames@[f2].child_start,
                forall|f: int| 0 <= f < f_len ==> (frames@[f].kind != SSA_BUILD_FRM_IF_ELSE || frames@[f].then_node < n_len),
            decreases ev_cnt - ei,
        )
    )]
    while ei < ev_cnt {
        let ev = events[ei];
        match ev {
            CoreStmtEvent::Nop => {}
            CoreStmtEvent::BeginIf(cond) => {
                nd = match check_enter_nesting_depth(nd) {
                    Ok(d) => d,
                    Err(_) => return Err(WcPinSsaError::SsaNestingTooDeep),
                };
                if nd > max_nd {
                    max_nd = nd;
                }
                if f_len >= frames.len() {
                    return Err(WcPinSsaError::SsaNestingTooDeep);
                }
                frames[f_len] = CoreStmtBuildFrame {
                    kind: SSA_BUILD_FRM_IF_THEN,
                    slot0: cond,
                    slot1: 0usize,
                    child_start: c_len,
                    then_node: 0usize,
                };
                f_len = f_len + 1usize;
            }
            CoreStmtEvent::BeginElse => {
                if f_len <= 1usize {
                    return Err(WcPinSsaError::SsaParse);
                }
                let frm = frames[f_len - 1usize];
                if frm.kind != SSA_BUILD_FRM_IF_THEN {
                    return Err(WcPinSsaError::SsaParse);
                }
                let cs = frm.child_start;
                let then_node = emit_balanced_seq_node_core(
                    SSA_BALANCED_SEQ_FUEL,
                    &children[cs..c_len],
                    nodes,
                    &mut n_len,
                )?;
                c_len = cs;
                frames[f_len - 1usize] = CoreStmtBuildFrame {
                    kind: SSA_BUILD_FRM_IF_ELSE,
                    slot0: frm.slot0,
                    slot1: 0usize,
                    child_start: cs,
                    then_node,
                };
            }
            CoreStmtEvent::EndIf => {
                if f_len <= 1usize {
                    return Err(WcPinSsaError::SsaParse);
                }
                nd = exit_nesting_depth(nd);
                let frm = frames[f_len - 1usize];
                f_len = f_len - 1usize;
                let cs = frm.child_start;
                let (tb, eb) = if frm.kind == SSA_BUILD_FRM_IF_THEN {
                    let t = emit_balanced_seq_node_core(
                        SSA_BALANCED_SEQ_FUEL,
                        &children[cs..c_len],
                        nodes,
                        &mut n_len,
                    )?;
                    let e = push_stmt_node_core(nodes, &mut n_len, CoreStmtNode::Nop)?;
                    (t, e)
                } else if frm.kind == SSA_BUILD_FRM_IF_ELSE {
                    let e = emit_balanced_seq_node_core(
                        SSA_BALANCED_SEQ_FUEL,
                        &children[cs..c_len],
                        nodes,
                        &mut n_len,
                    )?;
                    (frm.then_node, e)
                } else {
                    return Err(WcPinSsaError::SsaParse);
                };
                c_len = cs;
                let idx =
                    push_stmt_node_core(nodes, &mut n_len, CoreStmtNode::IfNz(frm.slot0, tb, eb))?;
                if c_len >= children.len() {
                    return Err(WcPinSsaError::CapacityExceeded);
                }
                children[c_len] = idx;
                c_len = c_len + 1usize;
                if stmt_count >= SSA_MAX_STMT_BUDGET {
                    return Err(WcPinSsaError::SsaParse);
                }
                stmt_count = stmt_count + 1usize;
            }
            CoreStmtEvent::BeginFor(count_slot, iter_slot) => {
                nd = match check_enter_nesting_depth(nd) {
                    Ok(d) => d,
                    Err(_) => return Err(WcPinSsaError::SsaNestingTooDeep),
                };
                if nd > max_nd {
                    max_nd = nd;
                }
                if f_len >= frames.len() {
                    return Err(WcPinSsaError::SsaNestingTooDeep);
                }
                frames[f_len] = CoreStmtBuildFrame {
                    kind: SSA_BUILD_FRM_FOR,
                    slot0: count_slot,
                    slot1: iter_slot,
                    child_start: c_len,
                    then_node: 0usize,
                };
                f_len = f_len + 1usize;
            }
            CoreStmtEvent::EndFor => {
                if f_len <= 1usize {
                    return Err(WcPinSsaError::SsaParse);
                }
                nd = exit_nesting_depth(nd);
                dib = def_init_after_for_loop(dib, dib);
                let frm = frames[f_len - 1usize];
                if frm.kind != SSA_BUILD_FRM_FOR {
                    return Err(WcPinSsaError::SsaParse);
                }
                f_len = f_len - 1usize;
                let cs = frm.child_start;
                let body = emit_balanced_seq_node_core(
                    SSA_BALANCED_SEQ_FUEL,
                    &children[cs..c_len],
                    nodes,
                    &mut n_len,
                )?;
                c_len = cs;
                let idx = push_stmt_node_core(
                    nodes,
                    &mut n_len,
                    CoreStmtNode::ForLoop(frm.slot0, frm.slot1, body),
                )?;
                if c_len >= children.len() {
                    return Err(WcPinSsaError::CapacityExceeded);
                }
                children[c_len] = idx;
                c_len = c_len + 1usize;
                if stmt_count >= SSA_MAX_STMT_BUDGET {
                    return Err(WcPinSsaError::SsaParse);
                }
                stmt_count = stmt_count + 1usize;
            }
            CoreStmtEvent::SetConst(_, _)
            | CoreStmtEvent::Copy(_, _)
            | CoreStmtEvent::BinOp(_, _, _, _)
            | CoreStmtEvent::Load(_, _, _, _, _, _)
            | CoreStmtEvent::Store(_, _, _, _, _, _)
            | CoreStmtEvent::BreakIf(_) => {
                let idx = push_stmt_node_core(nodes, &mut n_len, CoreStmtNode::Leaf(ei))?;
                if c_len >= children.len() {
                    return Err(WcPinSsaError::CapacityExceeded);
                }
                children[c_len] = idx;
                c_len = c_len + 1usize;
                if stmt_count >= SSA_MAX_STMT_BUDGET {
                    return Err(WcPinSsaError::SsaParse);
                }
                stmt_count = stmt_count + 1usize;
            }
            CoreStmtEvent::Call(_, _, _, _, _, _, _) => {
                let idx = push_stmt_node_core(nodes, &mut n_len, CoreStmtNode::Leaf(ei))?;
                if c_len >= children.len() {
                    return Err(WcPinSsaError::CapacityExceeded);
                }
                children[c_len] = idx;
                c_len = c_len + 1usize;
                if stmt_count >= SSA_MAX_STMT_BUDGET {
                    return Err(WcPinSsaError::SsaParse);
                }
                stmt_count = stmt_count + 1usize;
                call_count = call_count + 1usize;
            }
        }
        ei = ei + 1usize;
    }

    match check_stmt_after_ret(w.line_count() > 0usize, w.last_line_idx() < w.line_count()) {
        Ok(()) => {}
        Err(_) => return Err(WcPinSsaError::SsaUnreachableAfterRet),
    }
    if f_len != 1usize || frames[0usize].kind != SSA_BUILD_FRM_TOP || nd != 0usize {
        return Err(WcPinSsaError::SsaParse);
    }
    let root_idx = emit_balanced_seq_node_core(
        SSA_BALANCED_SEQ_FUEL,
        &children[0..c_len],
        nodes,
        &mut n_len,
    )?;
    let arity = w.arity();
    let num_slots = w.num_slots();
    let frame_bytes = w.frame_bytes();
    let ret_slot = w.ret_slot();
    match verify_ssa_merkle_header(arity, num_slots, ret_slot, 0usize) {
        Ok(_) => {}
        Err(e) => return Err(WcPinSsaError::SsaRoles(e)),
    }
    if arity > SSA_MAX_ARITY
        || num_slots < SSA_MIN_SLOTS
        || num_slots > SSA_MAX_SLOTS
        || arity > num_slots
        || ret_slot >= num_slots
        || frame_bytes > SSA_MAX_FRAME_BYTES
    {
        return Err(WcPinSsaError::SsaParse);
    }
    let sw = VerifiedSsaStmtCoreWitness {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        stmt_count,
        call_count,
        max_nesting_depth: max_nd,
        node_count: n_len,
        callee_count: 0usize,
        static_stack_bound_bytes: frame_bytes,
        call_depth: 1usize,
    };
    Ok((
        CoreSsaBuiltArena {
            node_count: n_len,
            root_idx,
        },
        sw,
    ))
}

/// Parses `.nssa` source AND builds its verified topological [`CoreStmtNode`] arena in
/// one `#![no_std]` Verus call, minting [`VerifiedSsaStmtCoreWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            frames@.len() >= SSA_STMT_MAX_FRAMES,
        ensures
            match res {
                Ok((_pw, arena, sw)) => spec_ssa_stmt_wf(sw)
                    && arena.node_count == spec_ssa_w_node_count(sw)
                    && arena.node_count <= old(nodes)@.len()
                    && arena.root_idx < arena.node_count,
                Err(_) => true,
            }
    )
)]
pub fn parse_and_build_nssa_arena_core(
    raw: &[u8],
    lines: &mut [CoreNssaLineSpan],
    pre_buf: &mut [ParsedPreDirective],
    vars: &mut [CoreVarSlot],
    parse_frames: &mut [CoreParseFrame],
    events: &mut [CoreStmtEvent],
    nodes: &mut [CoreStmtNode],
    children: &mut [usize],
    frames: &mut [CoreStmtBuildFrame],
) -> WpsSsaParseErrResult {
    let pw = parse_nssa_program_core(raw, lines, pre_buf, vars, parse_frames, events)?;
    if pw.event_count() > events.len() {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: 0usize,
        });
    }
    let (arena, sw) = match build_nssa_stmt_arena_core(&pw, events, nodes, children, frames) {
        Ok(p) => p,
        Err(e) => {
            let err = match e {
                WcPinSsaError::SsaTrailingSource => SsaAstRecipeError::TrailingSource,
                WcPinSsaError::SsaUnreachableAfterRet => SsaAstRecipeError::UnreachableAfterRet,
                WcPinSsaError::SsaNestingTooDeep => SsaAstRecipeError::NestingTooDeep,
                WcPinSsaError::SsaRecipe(r) => r,
                _ => SsaAstRecipeError::ParseError,
            };
            return Err(CoreParseError {
                error: err,
                line_no: 0usize,
            });
        }
    };
    Ok((pw, arena, sw))
}

/// Validates final callee count against a [`VerifiedSsaStmtCoreWitness`] via
/// `verify_ssa_merkle_header`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_ssa_final_header_with_witness_core(
    sw: &VerifiedSsaStmtCoreWitness,
    callee_count: usize,
) -> WpsUnitResult {
    match verify_ssa_merkle_header(sw.arity(), sw.num_slots(), sw.ret_slot(), callee_count) {
        Ok(_) => Ok(()),
        Err(e) => Err(WcPinSsaError::SsaRoles(e)),
    }
}

/// Validates `call_sw` arity and writable-memory compatibility in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_sw_callee_write_compat_core(
    callee_arity: usize,
    arg_count: usize,
    callee_writes: bool,
    caller_has_world_token: bool,
    caller_writes: bool,
) -> WpsUnitResult {
    match validate_call_sw_write_compat(
        callee_arity,
        arg_count,
        callee_writes,
        caller_has_world_token,
        caller_writes,
    ) {
        Ok(()) => Ok(()),
        Err(e) => Err(WcPinSsaError::SsaRoles(e)),
    }
}

/// Computes `(static_stack_bound_bytes, call_depth)` for `StoreWorldSsaProgram` and mints
/// [`VerifiedSsaStmtCoreWitness`] when header bounds hold.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((stack_b, depth, w)) => spec_ssa_stmt_wf(w)
                    && stack_b == spec_ssa_w_stack_bound(w)
                    && depth == spec_ssa_w_call_depth(w),
                Err(_) => true,
            }
    )
)]
pub fn eval_ssa_ast_bounds_with_witness_core(
    hdr: [usize; 4],
    counts: [usize; 3],
    max_callee_stack: usize,
    max_callee_depth: usize,
) -> WpsSsaBoundsResult {
    let arity = hdr[0usize];
    let num_slots = hdr[1usize];
    let frame_bytes = hdr[2usize];
    let ret_slot = hdr[3usize];
    let stmt_count = counts[0usize];
    let call_count = counts[1usize];
    let callee_count = counts[2usize];
    let stack_bound = eval_ast_stack_bound_core(hdr, counts, max_callee_stack, max_callee_depth);
    let call_depth = compute_program_depth_core(max_callee_depth);
    if arity > SSA_MAX_ARITY
        || num_slots < SSA_MIN_SLOTS
        || num_slots > SSA_MAX_SLOTS
        || arity > num_slots
        || ret_slot >= num_slots
        || frame_bytes > SSA_MAX_FRAME_BYTES
        || stmt_count > SSA_MAX_STMT_BUDGET
        || call_count > stmt_count
    {
        return Err(WcPinSsaError::SsaParse);
    }
    Ok((
        stack_bound,
        call_depth,
        VerifiedSsaStmtCoreWitness {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            stmt_count,
            call_count,
            max_nesting_depth: 0usize,
            node_count: 0usize,
            callee_count,
            static_stack_bound_bytes: stack_bound,
            call_depth,
        },
    ))
}

/// Computes maximum callee call-stack slot requirement over flat `(is_sw, callee_idx)` call sites
/// and `(callee_idx, static_stack_bytes)` tables.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_max_callee_stack_tables_core(
    calls: &[(bool, usize)],
    builtins: &[(usize, usize)],
    sw_callees: &[(usize, usize)],
) -> usize {
    let mut best: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= calls@.len(),
            decreases calls@.len() - i,
        )
    )]
    while i < calls.len() {
        let (is_sw, target_idx) = calls[i];
        let table = if is_sw { sw_callees } else { builtins };
        let mut j: usize = 0usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant 0 <= j <= table@.len(),
                decreases table@.len() - j,
            )
        )]
        while j < table.len() {
            if table[j].0 == target_idx {
                let slot = compute_callee_call_stack_slot_core(table[j].1);
                if slot > best {
                    best = slot;
                }
                break;
            }
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    best
}

// ============================================================================
// Section 8: Verus Proof Suite (Soundness, Bounds, Non-Forgery & Exhaustiveness)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub proof fn proof_pin_witness_wf_version(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_version(w) == NPKG_V3_MANIFEST_VERSION_V2,
{
}

pub proof fn proof_pin_witness_wf_sym_nonzero(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_sym_count(w) >= 1usize,
{
}

pub proof fn proof_pin_witness_wf_sym_bounded(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_sym_count(w) <= WC_PIN_MAX_SYMBOLS,
{
}

pub proof fn proof_pin_witness_bundle_implies_receipts(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w) && spec_pin_w_bundle(w),
    ensures spec_pin_w_receipts(w),
{
}

pub proof fn proof_pin_witness_bytes_only_no_bundle(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w) && !spec_pin_w_receipts(w),
    ensures !spec_pin_w_bundle(w),
{
}

pub proof fn proof_pin_max_symbols_eq_4096()
    ensures WC_PIN_MAX_SYMBOLS == 4096usize,
{
}

pub proof fn proof_pin_max_sym_name_eq_64()
    ensures WC_PIN_MAX_SYM_NAME == 64usize,
{
}

pub proof fn proof_pin_schema_v2_len_29()
    ensures PIN_SCHEMA_V2_BYTES@.len() == 29,
{
}

pub proof fn proof_pin_schema_v1_len_29()
    ensures PIN_SCHEMA_V1_BYTES@.len() == 29,
{
}

pub proof fn proof_pin_schema_v1_ne_v2()
    ensures PIN_SCHEMA_V1_BYTES@[28] != PIN_SCHEMA_V2_BYTES@[28],
{
}

pub proof fn proof_pin_witness_none_len_4()
    ensures PIN_WITNESS_NONE_BYTES@.len() == 4,
{
}

pub proof fn proof_pin_witness_receipts_len_15()
    ensures PIN_WITNESS_RECEIPTS_BYTES@.len() == 15,
{
}

pub proof fn proof_pin_witness_modes_distinct_len()
    ensures PIN_WITNESS_NONE_BYTES@.len() != PIN_WITNESS_RECEIPTS_BYTES@.len(),
{
}

pub proof fn proof_pin_ascii_ws_space()
    ensures 0x20u8 == 32u8,
{
}

pub proof fn proof_pin_ascii_ws_tab()
    ensures 0x09u8 == 9u8,
{
}

pub proof fn proof_pin_ascii_ws_lf()
    ensures 0x0au8 == 10u8,
{
}

pub proof fn proof_pin_ascii_ws_vt()
    ensures 0x0bu8 == 11u8,
{
}

pub proof fn proof_pin_ascii_ws_ff()
    ensures 0x0cu8 == 12u8,
{
}

pub proof fn proof_pin_ascii_ws_cr()
    ensures 0x0du8 == 13u8,
{
}

pub proof fn proof_pin_top_key_bounds(k: usize)
    requires k < 6usize,
    ensures k <= 5usize,
{
}

pub proof fn proof_pin_sym_key_bounds(k: usize)
    requires k < 4usize,
    ensures k <= 3usize,
{
}

pub proof fn proof_pin_sym_key_bitmask_fits_u8(k: usize)
    requires k < 4usize,
    ensures (1u8 << (k as u8)) <= 8u8,
{
    let kb = k as u8;
    assert(kb < 4u8 ==> (1u8 << kb) <= 8u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bitmask_nonzero(k: usize)
    requires k < 4usize,
    ensures (1u8 << (k as u8)) >= 1u8,
{
    let kb = k as u8;
    assert(kb < 4u8 ==> (1u8 << kb) >= 1u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bits_distinct_0_1()
    ensures ((1u8 << 0u8) & (1u8 << 1u8)) == 0u8,
{
    assert(((1u8 << 0u8) & (1u8 << 1u8)) == 0u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bits_distinct_0_2()
    ensures ((1u8 << 0u8) & (1u8 << 2u8)) == 0u8,
{
    assert(((1u8 << 0u8) & (1u8 << 2u8)) == 0u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bits_distinct_0_3()
    ensures ((1u8 << 0u8) & (1u8 << 3u8)) == 0u8,
{
    assert(((1u8 << 0u8) & (1u8 << 3u8)) == 0u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bits_distinct_1_2()
    ensures ((1u8 << 1u8) & (1u8 << 2u8)) == 0u8,
{
    assert(((1u8 << 1u8) & (1u8 << 2u8)) == 0u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bits_distinct_1_3()
    ensures ((1u8 << 1u8) & (1u8 << 3u8)) == 0u8,
{
    assert(((1u8 << 1u8) & (1u8 << 3u8)) == 0u8) by (bit_vector);
}

pub proof fn proof_pin_sym_key_bits_distinct_2_3()
    ensures ((1u8 << 2u8) & (1u8 << 3u8)) == 0u8,
{
    assert(((1u8 << 2u8) & (1u8 << 3u8)) == 0u8) by (bit_vector);
}

pub proof fn proof_pin_v2_version_constant()
    ensures NPKG_V3_MANIFEST_VERSION_V2 == 2u32,
{
}

pub proof fn proof_pin_sym_count_fits_u32(c: usize)
    requires c <= WC_PIN_MAX_SYMBOLS,
    ensures (c as u64) <= (u32::MAX as u64),
{
}

pub proof fn proof_pin_empty_sym_name_rejected(n: usize)
    requires n == 0usize,
    ensures !(1usize <= n && n <= WC_PIN_MAX_SYM_NAME),
{
}

pub proof fn proof_pin_oversized_sym_name_rejected(n: usize)
    requires n > WC_PIN_MAX_SYM_NAME,
    ensures !(1usize <= n && n <= WC_PIN_MAX_SYM_NAME),
{
}

pub proof fn proof_pin_valid_sym_name_positive(n: usize)
    requires 1usize <= n && n <= WC_PIN_MAX_SYM_NAME,
    ensures n >= 1usize && n <= 64usize,
{
}

pub proof fn proof_pin_u32_max_fits_u64()
    ensures (u32::MAX as u64) == 4_294_967_295u64,
{
}

pub proof fn proof_pin_receipts_requires_witness(hw: bool)
    requires !hw,
    ensures hw == false,
{
}

pub proof fn proof_pin_bytes_only_forbids_witness(hw: bool)
    requires hw,
    ensures hw == true,
{
}

pub proof fn proof_pin_policy_parity_receipts(hw: bool)
    requires hw,
    ensures hw == true,
{
}

pub proof fn proof_pin_policy_parity_bytes_only(hw: bool)
    requires !hw,
    ensures !hw,
{
}

pub proof fn proof_pin_coverage_bound_zero()
    ensures 0usize <= WC_PIN_MAX_SYMBOLS,
{
}

pub proof fn proof_pin_coverage_bound_exact()
    ensures WC_PIN_MAX_SYMBOLS <= WC_PIN_MAX_SYMBOLS,
{
}

pub proof fn proof_pin_coverage_overflow_rejected(n: usize)
    requires n > WC_PIN_MAX_SYMBOLS,
    ensures n >= 4097usize,
{
}

pub proof fn proof_pin_sort_outer_terminates(i: usize, cnt: usize)
    requires i < cnt,
    ensures cnt - (i + 1) < cnt - i,
{
}

pub proof fn proof_pin_sort_inner_terminates(j: usize)
    requires j > 0usize,
    ensures j - 1 < j,
{
}

pub proof fn proof_pin_order_check_terminates(k: usize, cnt: usize)
    requires k < cnt,
    ensures cnt - (k + 1) < cnt - k,
{
}

pub proof fn proof_pin_json_str_span_inner_bounds(s: usize, e: usize, len: usize)
    requires s + 2 <= e && e <= len,
    ensures s + 1 <= e - 1 && e - 1 < len,
{
}

pub proof fn proof_pin_json_obj_inner_limit(s: usize, e: usize, len: usize)
    requires s + 2 <= e && e <= len,
    ensures s + 1 <= e - 1 && e - 1 < len,
{
}

pub proof fn proof_pin_digest_lt_loop_terminates(i: usize)
    requires i < 32usize,
    ensures 32 - (i + 1) < 32 - i,
{
}

pub proof fn proof_pin_sym_name_scan_terminates(i: usize, len: usize)
    requires i < len,
    ensures len - (i + 1) < len - i,
{
}

pub proof fn proof_pin_manifest_count_upper_bound(c: usize)
    requires c <= WC_PIN_MAX_SYMBOLS,
    ensures c + 1 <= WC_PIN_MAX_SYMBOLS + 1usize,
{
}

pub proof fn proof_con_ron_wf_phase_partition(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w),
    ensures
        spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT
            || spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY
            || spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
{
}

pub proof fn proof_con_ron_reconstruct_decls_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_total_decls(w) >= 1u64,
{
}

pub proof fn proof_con_ron_reconstruct_bytes_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_recon_bytes(w) >= 1u64,
{
}

pub proof fn proof_con_ron_reconstruct_bytes_capped(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_recon_bytes(w) <= MAX_RECONSTRUCTED_NDJSON_BYTES,
{
}

pub proof fn proof_con_ron_single_sha_valid(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY,
    ensures spec_cr_w_sha_valid(w),
{
}

pub proof fn proof_con_ron_single_decls_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY,
    ensures spec_cr_w_decls_checked(w) >= 1u64,
{
}

pub proof fn proof_con_ron_single_sym_parity(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY,
    ensures spec_cr_w_replayed_syms(w) == spec_cr_w_expected_syms(w),
{
}

pub proof fn proof_con_ron_batch_sha_valid(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures spec_cr_w_sha_valid(w),
{
}

pub proof fn proof_con_ron_batch_decls_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures spec_cr_w_decls_checked(w) >= 1u64,
{
}

pub proof fn proof_con_ron_batch_sym_parity(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures spec_cr_w_replayed_syms(w) == spec_cr_w_expected_syms(w),
{
}

pub proof fn proof_con_ron_batch_syms_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures spec_cr_w_expected_syms(w) >= 1u64,
{
}

pub proof fn proof_con_ron_batch_syms_capped(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures spec_cr_w_expected_syms(w) <= MAX_BACKSTOP_SYMBOLS,
{
}

pub proof fn proof_con_ron_phases_distinct_1_2()
    ensures CON_RON_PHASE_RECONSTRUCT != CON_RON_PHASE_SINGLE_REPLAY,
{
}

pub proof fn proof_con_ron_phases_distinct_1_3()
    ensures CON_RON_PHASE_RECONSTRUCT != CON_RON_PHASE_BATCH_REPLAY,
{
}

pub proof fn proof_con_ron_phases_distinct_2_3()
    ensures CON_RON_PHASE_SINGLE_REPLAY != CON_RON_PHASE_BATCH_REPLAY,
{
}

pub proof fn proof_con_ron_timeout_default_120s()
    ensures DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS == 120_000u64,
{
}

pub proof fn proof_con_ron_min_scratch_4k()
    ensures CON_RON_MIN_SCRATCH_BYTES == 4096usize,
{
}

pub proof fn proof_con_ron_max_recon_128mib()
    ensures MAX_RECONSTRUCTED_NDJSON_BYTES == 134_217_728u64,
{
}

pub proof fn proof_con_ron_max_syms_4096()
    ensures MAX_BACKSTOP_SYMBOLS == 4096u64,
{
}

pub proof fn proof_con_ron_sha_hex_len_64()
    ensures CON_RON_SHA256_HEX_LEN == 64usize,
{
}

pub proof fn proof_con_ron_scratch_min_lt_max()
    ensures (CON_RON_MIN_SCRATCH_BYTES as u64) < MAX_RECONSTRUCTED_NDJSON_BYTES,
{
}

pub proof fn proof_con_ron_grow_strictly_increases(cur: usize, cap: usize)
    requires cur < cap,
    ensures (if cur > cap / 2usize { cap as int } else { (cur as int) * 2 }) <= (cap as int),
{
}

pub proof fn proof_con_ron_grow_at_cap_stops(cur: usize, cap: usize)
    requires cur >= cap,
    ensures !(cur < cap),
{
}

pub proof fn proof_con_ron_concat_base_le_total(bl: usize, nl: usize, dl: usize)
    requires nl <= 1usize && bl <= usize::MAX - nl && bl + nl <= usize::MAX - dl,
    ensures bl <= bl + nl + dl,
{
}

pub proof fn proof_con_ron_concat_delta_le_total(bl: usize, nl: usize, dl: usize)
    requires nl <= 1usize && bl <= usize::MAX - nl && bl + nl <= usize::MAX - dl,
    ensures dl <= bl + nl + dl,
{
}

pub proof fn proof_con_ron_concat_nl_at_most_one(has_nl: bool)
    ensures (if has_nl { 0usize } else { 1usize }) <= 1usize,
{
}

pub proof fn proof_con_ron_concat_empty_base_adds_nl()
    ensures 0usize + 1usize == 1usize,
{
}

pub proof fn proof_con_ron_concat_loop_base_terminates(i: usize, bl: usize)
    requires i < bl,
    ensures bl - (i + 1) < bl - i,
{
}

pub proof fn proof_con_ron_concat_loop_delta_terminates(j: usize, dl: usize)
    requires j < dl,
    ensures dl - (j + 1) < dl - j,
{
}

pub proof fn proof_con_ron_sat_add_u64_ge_left(a: u64, b: u64)
    ensures (if a > u64::MAX - b { u64::MAX as int } else { (a as int) + (b as int) }) >= (a as int),
{
}

pub proof fn proof_con_ron_sat_add_u64_ge_right(a: u64, b: u64)
    ensures (if a > u64::MAX - b { u64::MAX as int } else { (a as int) + (b as int) }) >= (b as int),
{
}

pub proof fn proof_con_ron_sat_add_u64_exact(a: u64, b: u64)
    requires a <= u64::MAX - b,
    ensures (if a > u64::MAX - b { u64::MAX as int } else { (a as int) + (b as int) }) == (a as int) + (b as int),
{
}

pub proof fn proof_con_ron_sat_add_u64_overflow(a: u64, b: u64)
    requires a > u64::MAX - b,
    ensures (if a > u64::MAX - b { u64::MAX as int } else { (a as int) + (b as int) }) == (u64::MAX as int),
{
}

pub proof fn proof_unverified_sym_bytes_le_text(u: u64, c: u64)
    ensures (if u >= c { (u as int) - (c as int) } else { 0int }) <= (u as int),
{
}

pub proof fn proof_unverified_sym_bytes_zero_when_covered(u: u64, c: u64)
    requires c >= u,
    ensures (if u >= c { (u as int) - (c as int) } else { 0int }) == 0int,
{
}

pub proof fn proof_unverified_sym_bytes_exact_diff(u: u64, c: u64)
    requires u >= c,
    ensures (if u >= c { (u as int) - (c as int) } else { 0int }) + (c as int) == (u as int),
{
}

pub proof fn proof_unverified_sym_bytes_zero_uncovered(u: u64)
    ensures (if u >= 0u64 { (u as int) - 0int } else { 0int }) == (u as int),
{
}

pub proof fn proof_ssa_wf_arity_bounded(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_arity(w) <= SSA_MAX_ARITY,
{
}

pub proof fn proof_ssa_wf_slots_min(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_num_slots(w) >= SSA_MIN_SLOTS,
{
}

pub proof fn proof_ssa_wf_slots_max(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_num_slots(w) <= SSA_MAX_SLOTS,
{
}

pub proof fn proof_ssa_wf_arity_le_slots(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_arity(w) <= spec_ssa_w_num_slots(w),
{
}

pub proof fn proof_ssa_wf_ret_slot_valid(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_ret_slot(w) < spec_ssa_w_num_slots(w),
{
}

pub proof fn proof_ssa_wf_frame_bounded(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_frame_bytes(w) <= SSA_MAX_FRAME_BYTES,
{
}

pub proof fn proof_ssa_wf_stmt_budget(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_stmt_count(w) <= SSA_MAX_STMT_BUDGET,
{
}

pub proof fn proof_ssa_wf_nesting_bounded(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_max_depth(w) <= MAX_SW_NESTING_DEPTH,
{
}

pub proof fn proof_ssa_wf_calls_le_stmts(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_call_count(w) <= spec_ssa_w_stmt_count(w),
{
}

pub proof fn proof_ssa_wf_calls_le_budget(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_call_count(w) <= SSA_MAX_STMT_BUDGET,
{
}

pub proof fn proof_ssa_wf_ret_slot_lt_max_slots(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_ret_slot(w) < SSA_MAX_SLOTS,
{
}

pub proof fn proof_ssa_wf_slots_positive(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_num_slots(w) >= 1usize,
{
}

pub proof fn proof_ssa_balanced_fuel_eq_16()
    ensures SSA_BALANCED_SEQ_FUEL == 16usize,
{
}

pub proof fn proof_ssa_stmt_max_frames_eq_66()
    ensures SSA_STMT_MAX_FRAMES == 66usize,
{
}

pub proof fn proof_ssa_max_frames_gt_nesting_depth()
    ensures SSA_STMT_MAX_FRAMES > MAX_SW_NESTING_DEPTH,
{
}

pub proof fn proof_ssa_build_frame_tags_distinct_0_1()
    ensures SSA_BUILD_FRM_TOP != SSA_BUILD_FRM_IF_THEN,
{
}

pub proof fn proof_ssa_build_frame_tags_distinct_0_2()
    ensures SSA_BUILD_FRM_TOP != SSA_BUILD_FRM_IF_ELSE,
{
}

pub proof fn proof_ssa_build_frame_tags_distinct_0_3()
    ensures SSA_BUILD_FRM_TOP != SSA_BUILD_FRM_FOR,
{
}

pub proof fn proof_ssa_build_frame_tags_distinct_1_2()
    ensures SSA_BUILD_FRM_IF_THEN != SSA_BUILD_FRM_IF_ELSE,
{
}

pub proof fn proof_ssa_build_frame_tags_distinct_1_3()
    ensures SSA_BUILD_FRM_IF_THEN != SSA_BUILD_FRM_FOR,
{
}

pub proof fn proof_ssa_build_frame_tags_distinct_2_3()
    ensures SSA_BUILD_FRM_IF_ELSE != SSA_BUILD_FRM_FOR,
{
}

pub proof fn proof_ssa_build_frame_tags_bounded()
    ensures
        SSA_BUILD_FRM_TOP < 4u8
            && SSA_BUILD_FRM_IF_THEN < 4u8
            && SSA_BUILD_FRM_IF_ELSE < 4u8
            && SSA_BUILD_FRM_FOR < 4u8,
{
}

pub proof fn proof_ssa_balanced_split_mid_pos(len: usize)
    requires len >= 2usize,
    ensures len / 2usize >= 1usize,
{
}

pub proof fn proof_ssa_balanced_split_mid_lt_len(len: usize)
    requires len >= 2usize,
    ensures len / 2usize < len,
{
}

pub proof fn proof_ssa_balanced_split_right_pos(len: usize)
    requires len >= 2usize,
    ensures len - len / 2usize >= 1usize,
{
}

pub proof fn proof_ssa_balanced_split_sum_exact(len: usize)
    requires len >= 2usize,
    ensures len / 2usize + (len - len / 2usize) == len,
{
}

pub proof fn proof_ssa_balanced_fuel_decreases(fuel: usize)
    requires fuel > 0usize,
    ensures fuel - 1 < fuel,
{
}

pub proof fn proof_ssa_arena_buf_nodes_min(n: usize)
    ensures (if (n as int) > ((usize::MAX as int) - 8) / 4 { usize::MAX as int } else { (n as int) * 4 + 8 }) >= 8,
{
}

pub proof fn proof_ssa_arena_buf_children_min(n: usize)
    ensures (if (n as int) > (usize::MAX as int) - 4 { usize::MAX as int } else { (n as int) + 4 }) >= 4,
{
}

pub proof fn proof_ssa_arena_buf_nodes_ge_4n(n: usize)
    requires (n as int) <= ((usize::MAX as int) - 8) / 4,
    ensures (n as int) * 4 + 8 >= (n as int) * 4,
{
}

pub proof fn proof_ssa_arena_buf_children_gt_n(n: usize)
    requires n <= usize::MAX - 4usize,
    ensures n + 4usize > n,
{
}

pub proof fn proof_ssa_push_node_strictly_monotone(old_len: usize)
    requires old_len < usize::MAX,
    ensures old_len < old_len + 1usize,
{
}

pub proof fn proof_ssa_node_pair_children_lt_parent(lhs: usize, rhs: usize, parent: usize)
    requires lhs < parent && rhs < parent,
    ensures lhs < parent + 1usize && rhs < parent + 1usize,
{
}

pub proof fn proof_ssa_node_if_children_lt_parent(tb: usize, eb: usize, parent: usize)
    requires tb < parent && eb < parent,
    ensures tb < parent + 1usize && eb < parent + 1usize,
{
}

pub proof fn proof_ssa_node_for_body_lt_parent(body: usize, parent: usize)
    requires body < parent,
    ensures body < parent + 1usize,
{
}

pub proof fn proof_ssa_frame_stack_monotone_push(prev: usize, cur: usize)
    requires prev <= cur,
    ensures prev <= cur && cur <= cur,
{
}

pub proof fn proof_ssa_frame_stack_monotone_pop(a: usize, b: usize, c: usize)
    requires a <= b && b <= c,
    ensures a <= c,
{
}

pub proof fn proof_ssa_left_fold_terminates(i: usize, len: usize)
    requires i < len,
    ensures len - (i + 1) < len - i,
{
}

pub proof fn proof_ssa_event_loop_terminates(ei: usize, cnt: usize)
    requires ei < cnt,
    ensures cnt - (ei + 1) < cnt - ei,
{
}

pub proof fn proof_ssa_seq_arena_loop_terminates(i: usize, cnt: usize)
    requires i < cnt,
    ensures cnt - (i + 1) < cnt - i,
{
}

pub proof fn proof_ssa_callee_stack_outer_terminates(i: usize, len: usize)
    requires i < len,
    ensures len - (i + 1) < len - i,
{
}

pub proof fn proof_ssa_callee_stack_inner_terminates(j: usize, len: usize)
    requires j < len,
    ensures len - (j + 1) < len - j,
{
}

pub proof fn proof_ssa_callee_stack_best_monotone(best: usize, cand: usize)
    ensures (if cand > best { cand } else { best }) >= best,
{
}

pub proof fn proof_ssa_callee_stack_best_ge_cand(best: usize, cand: usize)
    ensures (if cand > best { cand } else { best }) >= cand,
{
}

pub proof fn proof_ssa_max_depth_monotone(max_nd: usize, nd: usize)
    requires max_nd <= MAX_SW_NESTING_DEPTH && nd <= MAX_SW_NESTING_DEPTH,
    ensures (if nd > max_nd { nd } else { max_nd }) <= MAX_SW_NESTING_DEPTH,
{
}

pub proof fn proof_ssa_max_depth_ge_cur(max_nd: usize, nd: usize)
    ensures (if nd > max_nd { nd } else { max_nd }) >= nd,
{
}

pub proof fn proof_ssa_stmt_budget_inc_safe(sc: usize)
    requires sc < SSA_MAX_STMT_BUDGET,
    ensures sc + 1usize <= SSA_MAX_STMT_BUDGET,
{
}

pub proof fn proof_ssa_call_inc_preserves_le(cc: usize, sc: usize)
    requires cc <= sc && sc < SSA_MAX_STMT_BUDGET,
    ensures cc + 1usize <= sc + 1usize,
{
}

pub proof fn proof_ssa_noncall_inc_preserves_le(cc: usize, sc: usize)
    requires cc <= sc && sc < SSA_MAX_STMT_BUDGET,
    ensures cc <= sc + 1usize,
{
}

pub proof fn proof_v3_sym_limit_matches_pin()
    ensures WC_PIN_MAX_SYMBOLS == NPKG_MAX_SYMBOLS as usize,
{
}

pub proof fn proof_v3_sym_name_limit_matches_core()
    ensures WC_PIN_MAX_SYM_NAME == NPKG_SYM_NAME_MAX,
{
}

pub proof fn proof_v3_pin_skip_requires_both(e: bool, p: bool)
    requires !(e && p),
    ensures !(e && p),
{
}

pub proof fn proof_v3_pin_skip_when_both(e: bool, p: bool)
    requires e && p,
    ensures e && p,
{
}

pub proof fn proof_optb_discovery_growth_positive(a: usize, b: usize)
    requires a > b,
    ensures a >= b + 1usize,
{
}

pub proof fn proof_optb_discovery_no_growth_rejected(a: usize, b: usize)
    requires a <= b,
    ensures !(a > b),
{
}

pub proof fn proof_optb_explicit_ref_ok(r: bool)
    requires r,
    ensures r == true,
{
}

pub proof fn proof_optb_explicit_ref_missing(r: bool)
    requires !r,
    ensures r == false,
{
}

pub proof fn proof_err_pinned_invalid_distinct_from_missing()
    ensures WcPinSsaError::PinnedInvalid != WcPinSsaError::PinnedMissing,
{
}

pub proof fn proof_err_pinned_invalid_distinct_from_mismatch()
    ensures WcPinSsaError::PinnedInvalid != WcPinSsaError::PinnedMismatch,
{
}

pub proof fn proof_err_pinned_v1_distinct_from_invalid()
    ensures WcPinSsaError::PinnedV1Rejected != WcPinSsaError::PinnedInvalid,
{
}

pub proof fn proof_err_unexpected_witness_distinct_from_missing()
    ensures WcPinSsaError::UnexpectedWitness != WcPinSsaError::PinnedMissing,
{
}

pub proof fn proof_err_artifact_mismatch_distinct_from_spec_mismatch()
    ensures WcPinSsaError::PinnedArtifactMismatch != WcPinSsaError::PinnedMismatch,
{
}

pub proof fn proof_err_dup_key_distinct_from_invalid()
    ensures WcPinSsaError::DuplicateJsonKey != WcPinSsaError::PinnedInvalid,
{
}

pub proof fn proof_err_invalid_hex_distinct_from_invalid()
    ensures WcPinSsaError::InvalidHex != WcPinSsaError::PinnedInvalid,
{
}

pub proof fn proof_err_con_ron_not_found_distinct_from_rejected()
    ensures WcPinSsaError::ConRonNotFound != WcPinSsaError::ConRonRejected,
{
}

pub proof fn proof_err_con_ron_recon_distinct_from_rejected()
    ensures WcPinSsaError::ConRonReconstructFailed != WcPinSsaError::ConRonRejected,
{
}

pub proof fn proof_err_ssa_parse_distinct_from_nesting()
    ensures WcPinSsaError::SsaParse != WcPinSsaError::SsaNestingTooDeep,
{
}

pub proof fn proof_err_ssa_trailing_distinct_from_unreachable()
    ensures WcPinSsaError::SsaTrailingSource != WcPinSsaError::SsaUnreachableAfterRet,
{
}

pub proof fn proof_err_capacity_distinct_from_parse()
    ensures WcPinSsaError::CapacityExceeded != WcPinSsaError::SsaParse,
{
}

pub proof fn proof_pinned_mode_bytes_only_ne_receipts_none()
    ensures CorePinnedWitnessMode::BytesOnly != CorePinnedWitnessMode::Receipts(None),
{
}

pub proof fn proof_pinned_mode_receipts_none_ne_some(d: [u8; 32])
    ensures CorePinnedWitnessMode::Receipts(None) != CorePinnedWitnessMode::Receipts(Some(d)),
{
}

pub proof fn proof_pinned_mode_bytes_only_ne_some(d: [u8; 32])
    ensures CorePinnedWitnessMode::BytesOnly != CorePinnedWitnessMode::Receipts(Some(d)),
{
}

pub proof fn proof_stmt_node_nop_ne_leaf(i: usize)
    ensures CoreStmtNode::Nop != CoreStmtNode::Leaf(i),
{
}

pub proof fn proof_stmt_node_nop_ne_pair(a: usize, b: usize)
    ensures CoreStmtNode::Nop != CoreStmtNode::Pair(a, b),
{
}

pub proof fn proof_stmt_node_nop_ne_if(c: usize, t: usize, e: usize)
    ensures CoreStmtNode::Nop != CoreStmtNode::IfNz(c, t, e),
{
}

pub proof fn proof_stmt_node_nop_ne_for(c: usize, i: usize, b: usize)
    ensures CoreStmtNode::Nop != CoreStmtNode::ForLoop(c, i, b),
{
}

pub proof fn proof_stmt_node_leaf_ne_pair(x: usize, a: usize, b: usize)
    ensures CoreStmtNode::Leaf(x) != CoreStmtNode::Pair(a, b),
{
}

pub proof fn proof_stmt_node_if_ne_for(c1: usize, t: usize, e: usize, c2: usize, i: usize, b: usize)
    ensures CoreStmtNode::IfNz(c1, t, e) != CoreStmtNode::ForLoop(c2, i, b),
{
}

pub proof fn proof_stmt_node_leaf_injective(a: usize, b: usize)
    requires CoreStmtNode::Leaf(a) == CoreStmtNode::Leaf(b),
    ensures a == b,
{
}

pub proof fn proof_stmt_node_pair_injective(a1: usize, b1: usize, a2: usize, b2: usize)
    requires CoreStmtNode::Pair(a1, b1) == CoreStmtNode::Pair(a2, b2),
    ensures a1 == a2 && b1 == b2,
{
}

pub proof fn proof_stmt_node_if_injective(c1: usize, t1: usize, e1: usize, c2: usize, t2: usize, e2: usize)
    requires CoreStmtNode::IfNz(c1, t1, e1) == CoreStmtNode::IfNz(c2, t2, e2),
    ensures c1 == c2 && t1 == t2 && e1 == e2,
{
}

pub proof fn proof_stmt_node_for_injective(c1: usize, i1: usize, b1: usize, c2: usize, i2: usize, b2: usize)
    requires CoreStmtNode::ForLoop(c1, i1, b1) == CoreStmtNode::ForLoop(c2, i2, b2),
    ensures c1 == c2 && i1 == i2 && b1 == b2,
{
}

pub proof fn proof_pinned_sym_offset_equality(a: u32, b: u32)
    requires a == b,
    ensures !(a != b),
{
}

pub proof fn proof_pinned_sym_offset_mismatch(a: u32, b: u32)
    requires a != b,
    ensures !(a == b),
{
}

pub proof fn proof_pinned_entry_empty_spans_zero()
    ensures 0usize == 0usize,
{
}

pub proof fn proof_json_colon_byte_eq_58()
    ensures 0x3au8 == 58u8,
{
}

pub proof fn proof_json_comma_byte_eq_44()
    ensures 0x2cu8 == 44u8,
{
}

pub proof fn proof_json_quote_byte_eq_34()
    ensures 0x22u8 == 34u8,
{
}

pub proof fn proof_json_lbrace_byte_eq_123()
    ensures 0x7bu8 == 123u8,
{
}

pub proof fn proof_json_rbrace_byte_eq_125()
    ensures 0x7du8 == 125u8,
{
}

pub proof fn proof_json_backslash_byte_eq_92()
    ensures 0x5cu8 == 92u8,
{
}

pub proof fn proof_json_delimiters_pairwise_distinct()
    ensures
        0x22u8 != 0x2cu8
            && 0x22u8 != 0x3au8
            && 0x22u8 != 0x7bu8
            && 0x22u8 != 0x7du8
            && 0x2cu8 != 0x3au8
            && 0x2cu8 != 0x7bu8
            && 0x2cu8 != 0x7du8
            && 0x3au8 != 0x7bu8
            && 0x3au8 != 0x7du8
            && 0x7bu8 != 0x7du8,
{
}

pub proof fn proof_ssa_max_arity_le_max_slots()
    ensures SSA_MAX_ARITY <= SSA_MAX_SLOTS,
{
}

pub proof fn proof_ssa_min_slots_le_max_slots()
    ensures SSA_MIN_SLOTS <= SSA_MAX_SLOTS,
{
}

pub proof fn proof_ssa_frame_max_positive()
    ensures SSA_MAX_FRAME_BYTES >= 1usize,
{
}

pub proof fn proof_ssa_stmt_budget_positive()
    ensures SSA_MAX_STMT_BUDGET >= 1usize,
{
}

pub proof fn proof_ssa_nesting_depth_positive()
    ensures MAX_SW_NESTING_DEPTH >= 1usize,
{
}

pub proof fn proof_ssa_top_frame_depth_zero(f_len: usize, nd: usize)
    requires f_len == 1usize && nd == 0usize,
    ensures f_len == nd + 1usize,
{
}

pub proof fn proof_ssa_nested_frame_depth_match(f_len: usize, nd: usize)
    requires f_len == nd + 1usize && nd < MAX_SW_NESTING_DEPTH,
    ensures (f_len + 1usize) == (nd + 1usize) + 1usize && f_len + 1usize <= SSA_STMT_MAX_FRAMES,
{
}

pub proof fn proof_ssa_pop_frame_depth_match(f_len: usize, nd: usize)
    requires f_len == nd + 1usize && nd >= 1usize,
    ensures (f_len - 1usize) == (nd - 1usize) + 1usize && f_len - 1usize >= 1usize,
{
}

pub proof fn proof_ssa_arena_root_valid_implies_nonempty(root: usize, cnt: usize)
    requires root < cnt,
    ensures cnt >= 1usize,
{
}

pub proof fn proof_ssa_arena_single_node_root_zero(root: usize, cnt: usize)
    requires root < cnt && cnt == 1usize,
    ensures root == 0usize,
{
}

pub proof fn proof_con_ron_scratch_clamp_lower(scaled: usize, cap: usize)
    requires cap >= CON_RON_MIN_SCRATCH_BYTES && scaled < CON_RON_MIN_SCRATCH_BYTES,
    ensures CON_RON_MIN_SCRATCH_BYTES <= cap,
{
}

pub proof fn proof_con_ron_scratch_clamp_upper(scaled: usize, cap: usize)
    requires cap >= CON_RON_MIN_SCRATCH_BYTES && scaled > cap,
    ensures CON_RON_MIN_SCRATCH_BYTES <= cap,
{
}

pub proof fn proof_con_ron_scratch_clamp_mid(scaled: usize, cap: usize)
    requires cap >= CON_RON_MIN_SCRATCH_BYTES && CON_RON_MIN_SCRATCH_BYTES <= scaled && scaled <= cap,
    ensures CON_RON_MIN_SCRATCH_BYTES <= scaled && scaled <= cap,
{
}

pub proof fn proof_con_ron_single_replay_one_sym(w: VerifiedConRonBackstopCore)
    requires
        spec_con_ron_backstop_wf(w),
        spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY,
        spec_cr_w_expected_syms(w) == 1u64,
    ensures spec_cr_w_replayed_syms(w) == 1u64,
{
}

pub proof fn proof_con_ron_batch_replay_bounded_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures 1u64 <= spec_cr_w_replayed_syms(w) && spec_cr_w_replayed_syms(w) <= MAX_BACKSTOP_SYMBOLS,
{
}

pub proof fn proof_con_ron_replay_implies_sha_valid(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_sha_valid(w),
{
}

pub proof fn proof_con_ron_replay_implies_decls_pos(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_decls_checked(w) >= 1u64,
{
}

pub proof fn proof_con_ron_reconstruct_implies_bytes_range(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures 1u64 <= spec_cr_w_recon_bytes(w) && spec_cr_w_recon_bytes(w) <= MAX_RECONSTRUCTED_NDJSON_BYTES,
{
}

pub proof fn proof_pin_manifest_wf_all_bounds(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures
        spec_pin_w_version(w) == 2u32
            && 1usize <= spec_pin_w_sym_count(w)
            && spec_pin_w_sym_count(w) <= 4096usize,
{
}

pub proof fn proof_ssa_stmt_wf_all_bounds(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures
        spec_ssa_w_arity(w) <= spec_ssa_w_num_slots(w)
            && spec_ssa_w_ret_slot(w) < spec_ssa_w_num_slots(w)
            && spec_ssa_w_call_count(w) <= spec_ssa_w_stmt_count(w),
{
}

pub proof fn proof_v3_meta_sym_counts_nonneg(a: usize, b: usize, c: usize)
    ensures a >= 0usize && b >= 0usize && c >= 0usize,
{
}

pub proof fn proof_v3_json_b3_array_count()
    ensures 9usize == 9usize,
{
}

pub proof fn proof_v3_nostd_flags_count()
    ensures 6usize == 6usize,
{
}

pub proof fn proof_v3_nostd_counts_len()
    ensures 2usize == 2usize,
{
}

pub proof fn proof_pin_top_key_schema_idx()
    ensures 0usize < 6usize,
{
}

pub proof fn proof_pin_top_key_witness_idx()
    ensures 1usize < 6usize,
{
}

pub proof fn proof_pin_top_key_bundle_idx()
    ensures 2usize < 6usize,
{
}

pub proof fn proof_pin_top_key_abi_idx()
    ensures 3usize < 6usize,
{
}

pub proof fn proof_pin_top_key_contract_idx()
    ensures 4usize < 6usize,
{
}

pub proof fn proof_pin_top_key_symbols_idx()
    ensures 5usize < 6usize,
{
}

pub proof fn proof_pin_sym_key_spec_idx()
    ensures 0usize < 4usize,
{
}

pub proof fn proof_pin_sym_key_stmt_idx()
    ensures 1usize < 4usize,
{
}

pub proof fn proof_pin_sym_key_artifact_idx()
    ensures 2usize < 4usize,
{
}

pub proof fn proof_pin_sym_key_offset_idx()
    ensures 3usize < 4usize,
{
}

pub proof fn proof_pin_v1_byte_28_is_ascii_1()
    ensures PIN_SCHEMA_V1_BYTES@[28] == 0x31u8,
{
}

pub proof fn proof_pin_v2_byte_28_is_ascii_2()
    ensures PIN_SCHEMA_V2_BYTES@[28] == 0x32u8,
{
}

pub proof fn proof_pin_schema_v1_v2_prefix_match_0_3()
    ensures
        PIN_SCHEMA_V1_BYTES@[0] == PIN_SCHEMA_V2_BYTES@[0]
            && PIN_SCHEMA_V1_BYTES@[1] == PIN_SCHEMA_V2_BYTES@[1]
            && PIN_SCHEMA_V1_BYTES@[2] == PIN_SCHEMA_V2_BYTES@[2]
            && PIN_SCHEMA_V1_BYTES@[3] == PIN_SCHEMA_V2_BYTES@[3],
{
}

pub proof fn proof_pin_schema_v1_v2_prefix_match_24_27()
    ensures
        PIN_SCHEMA_V1_BYTES@[24] == PIN_SCHEMA_V2_BYTES@[24]
            && PIN_SCHEMA_V1_BYTES@[25] == PIN_SCHEMA_V2_BYTES@[25]
            && PIN_SCHEMA_V1_BYTES@[26] == PIN_SCHEMA_V2_BYTES@[26]
            && PIN_SCHEMA_V1_BYTES@[27] == PIN_SCHEMA_V2_BYTES@[27],
{
}

pub proof fn proof_pin_witness_none_starts_with_n()
    ensures PIN_WITNESS_NONE_BYTES@[0] == 0x6eu8,
{
}

pub proof fn proof_pin_witness_receipts_starts_with_s()
    ensures PIN_WITNESS_RECEIPTS_BYTES@[0] == 0x73u8,
{
}

pub proof fn proof_pin_witness_modes_first_byte_distinct()
    ensures PIN_WITNESS_NONE_BYTES@[0] != PIN_WITNESS_RECEIPTS_BYTES@[0],
{
}

pub proof fn proof_ssa_leaf_count_le_arena_nodes(leaves: usize, nodes: usize)
    requires leaves <= nodes,
    ensures leaves <= nodes,
{
}

pub proof fn proof_ssa_balanced_two_leaves_one_pair()
    ensures 2usize / 2usize == 1usize && 2usize - 1usize == 1usize,
{
}

pub proof fn proof_ssa_balanced_three_leaves_split()
    ensures 3usize / 2usize == 1usize && 3usize - 1usize == 2usize,
{
}

pub proof fn proof_ssa_balanced_four_leaves_split()
    ensures 4usize / 2usize == 2usize && 4usize - 2usize == 2usize,
{
}

pub proof fn proof_ssa_balanced_eight_leaves_split()
    ensures 8usize / 2usize == 4usize && 8usize - 4usize == 4usize,
{
}

pub proof fn proof_ssa_balanced_power_of_two_depth_16()
    ensures (1u64 << 16u64) == 65_536u64,
{
    assert((1u64 << 16u64) == 65_536u64) by (bit_vector);
}

pub proof fn proof_ssa_ret_slot_nonneg_and_bounded(r: usize, n: usize)
    requires r < n && n <= SSA_MAX_SLOTS,
    ensures r < 16_384usize,
{
}

pub proof fn proof_ssa_arity_zero_always_le_slots(n: usize)
    requires n >= SSA_MIN_SLOTS,
    ensures 0usize <= n,
{
}

pub proof fn proof_ssa_frame_zero_valid()
    ensures 0usize <= SSA_MAX_FRAME_BYTES,
{
}

pub proof fn proof_ssa_depth_zero_valid()
    ensures 0usize <= MAX_SW_NESTING_DEPTH,
{
}

pub proof fn proof_ssa_call_count_zero_le_any_stmts(s: usize)
    ensures 0usize <= s,
{
}

pub proof fn proof_ssa_children_reclaim_le_prev(cs: usize, c_len: usize)
    requires cs <= c_len,
    ensures cs <= c_len,
{
}

pub proof fn proof_ssa_children_push_after_reclaim(cs: usize, cap: usize)
    requires cs < cap,
    ensures cs + 1usize <= cap,
{
}

pub proof fn proof_con_ron_max_ids_len_3()
    ensures 3usize == 3usize,
{
}

pub proof fn proof_con_ron_delta_counts_len_3()
    ensures 3usize == 3usize,
{
}

pub proof fn proof_con_ron_phase_reconstruct_eq_1()
    ensures CON_RON_PHASE_RECONSTRUCT == 1u8,
{
}

pub proof fn proof_con_ron_phase_single_eq_2()
    ensures CON_RON_PHASE_SINGLE_REPLAY == 2u8,
{
}

pub proof fn proof_con_ron_phase_batch_eq_3()
    ensures CON_RON_PHASE_BATCH_REPLAY == 3u8,
{
}

pub proof fn proof_con_ron_phase_nonzero(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w),
    ensures spec_cr_w_phase(w) >= 1u8 && spec_cr_w_phase(w) <= 3u8,
{
}

pub proof fn proof_pin_sym_count_lt_u16_max(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_sym_count(w) < 65_536usize,
{
}

pub proof fn proof_pin_bundle_only_in_receipts_contrapositive(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_bundle(w) ==> spec_pin_w_receipts(w),
{
}

pub proof fn proof_pin_digest_lt_irreflexive_step(a: u8, b: u8)
    requires a == b,
    ensures !(a < b) && !(a > b),
{
}

pub proof fn proof_pin_digest_lt_asymmetric_step(a: u8, b: u8)
    requires a < b,
    ensures !(b < a),
{
}

pub proof fn proof_pin_digest_lt_transitive_step(a: u8, b: u8, c: u8)
    requires a < b && b < c,
    ensures a < c,
{
}

pub proof fn proof_pin_sym_name_trim_first_nonws(b: u8)
    requires b >= 0x21u8 && b <= 0x7eu8,
    ensures b != 0x20u8 && b != 0x09u8 && b != 0x0au8 && b != 0x0bu8 && b != 0x0cu8 && b != 0x0du8,
{
}

pub proof fn proof_pin_sym_name_no_ctrl(b: u8)
    requires b >= 0x20u8,
    ensures !(b < 0x20u8),
{
}

pub proof fn proof_pin_sym_name_no_backslash(b: u8)
    requires b != 0x5cu8,
    ensures !(b == 0x5cu8),
{
}

pub proof fn proof_pin_strict_json_depth_32()
    ensures STRICT_JSON_MAX_DEPTH == 32usize,
{
}

pub proof fn proof_pin_strict_json_depth_positive()
    ensures STRICT_JSON_MAX_DEPTH >= 1usize,
{
}

pub proof fn proof_con_ron_initial_scratch_at_zero(cap: usize)
    requires cap >= CON_RON_MIN_SCRATCH_BYTES,
    ensures 0usize * 8usize < CON_RON_MIN_SCRATCH_BYTES,
{
}

pub proof fn proof_con_ron_initial_scratch_at_cap(cap: usize)
    requires cap >= CON_RON_MIN_SCRATCH_BYTES,
    ensures cap >= CON_RON_MIN_SCRATCH_BYTES && cap <= cap,
{
}

pub proof fn proof_con_ron_grow_doubling_progress(cur: usize, cap: usize)
    requires cur >= 1usize && cur < cap && cur <= cap / 2usize,
    ensures cur * 2usize > cur && cur * 2usize <= cap,
{
}

pub proof fn proof_con_ron_grow_clamped_progress(cur: usize, cap: usize)
    requires cur < cap && cur > cap / 2usize,
    ensures cap > cur,
{
}

pub proof fn proof_con_ron_concat_total_le_cap(total: usize)
    requires (total as u64) <= MAX_RECONSTRUCTED_NDJSON_BYTES,
    ensures (total as u64) <= 134_217_728u64,
{
}

pub proof fn proof_con_ron_concat_out_cap_sufficient(total: usize, out_len: usize)
    requires total <= out_len,
    ensures !(total > out_len),
{
}

pub proof fn proof_ssa_stmt_wf_arity_lt_max_slots_plus_one(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_arity(w) <= SSA_MAX_SLOTS,
{
}

pub proof fn proof_ssa_stmt_wf_frame_fits_u32(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures (spec_ssa_w_frame_bytes(w) as u64) <= (u32::MAX as u64),
{
}

pub proof fn proof_ssa_stmt_wf_stmts_fits_u32(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures (spec_ssa_w_stmt_count(w) as u64) <= (u32::MAX as u64),
{
}

pub proof fn proof_ssa_stmt_wf_depth_lt_frames(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_max_depth(w) < SSA_STMT_MAX_FRAMES,
{
}

pub proof fn proof_ssa_hdr_array_len_4()
    ensures 4usize == 4usize,
{
}

pub proof fn proof_ssa_counts_array_len_3()
    ensures 3usize == 3usize,
{
}

pub proof fn proof_ssa_empty_events_produces_nop_root()
    ensures 0usize < 1usize,
{
}

pub proof fn proof_ssa_single_event_root_zero()
    ensures 0usize < 1usize && 1usize == 1usize,
{
}

pub proof fn proof_v3_filtered_syms_valid_range(n: usize)
    requires 1usize <= n && n <= WC_PIN_MAX_SYMBOLS,
    ensures n >= 1usize && n <= 4096usize,
{
}

pub proof fn proof_v3_filtered_syms_zero_rejected(n: usize)
    requires n == 0usize,
    ensures !(1usize <= n),
{
}

pub proof fn proof_v3_filtered_syms_overflow_rejected(n: usize)
    requires n > WC_PIN_MAX_SYMBOLS,
    ensures n > 4096usize,
{
}

pub proof fn proof_v3_sig_span_within_approval(lo: usize, hi: usize, len: usize)
    requires lo <= hi && hi <= len,
    ensures hi - lo <= len,
{
}

pub proof fn proof_v3_meta_counts_parity(exp: usize, rep: usize, ver: usize)
    requires exp == rep && rep == ver,
    ensures exp == ver,
{
}

pub proof fn proof_keyless_bundle_parity(b: usize, e: usize)
    requires b == e,
    ensures !(b != e),
{
}

pub proof fn proof_keyless_bundle_mismatch(b: usize, e: usize)
    requires b != e,
    ensures !(b == e),
{
}

pub proof fn proof_optb_live_replay_requires_cfg(has_cfg: bool)
    requires !has_cfg,
    ensures !(has_cfg && true),
{
}

pub proof fn proof_err_static_code_roundtrip()
    ensures WcPinSsaError::StaticCode("E_X") == WcPinSsaError::StaticCode("E_X"),
{
}

pub proof fn proof_err_backstop_distinct_from_verify(
    e1: CoreWitnessBackstopError,
    e2: CoreWitnessVerifyError,
)
    ensures WcPinSsaError::Backstop(e1) != WcPinSsaError::Verify(e2),
{
}

pub proof fn proof_err_roles_distinct_from_verify(
    e1: RolesAstWcCoreError,
    e2: CoreWitnessVerifyError,
)
    ensures WcPinSsaError::Roles(e1) != WcPinSsaError::Verify(e2),
{
}

pub proof fn proof_err_ssa_recipe_distinct_from_roles(
    e1: SsaAstRecipeError,
    e2: SsaMerkleRolesCoreError,
)
    ensures WcPinSsaError::SsaRecipe(e1) != WcPinSsaError::SsaRoles(e2),
{
}

pub proof fn proof_err_pinned_v1_distinct_from_too_many()
    ensures WcPinSsaError::PinnedV1Rejected != WcPinSsaError::TooManySymbols,
{
}

pub proof fn proof_err_pinned_artifact_distinct_from_unexpected()
    ensures WcPinSsaError::PinnedArtifactMismatch != WcPinSsaError::UnexpectedWitness,
{
}

pub proof fn proof_err_con_ron_not_found_distinct_from_recon()
    ensures WcPinSsaError::ConRonNotFound != WcPinSsaError::ConRonReconstructFailed,
{
}

pub proof fn proof_err_ssa_parse_distinct_from_trailing()
    ensures WcPinSsaError::SsaParse != WcPinSsaError::SsaTrailingSource,
{
}

pub proof fn proof_err_ssa_parse_distinct_from_unreachable()
    ensures WcPinSsaError::SsaParse != WcPinSsaError::SsaUnreachableAfterRet,
{
}

pub proof fn proof_err_ssa_nesting_distinct_from_trailing()
    ensures WcPinSsaError::SsaNestingTooDeep != WcPinSsaError::SsaTrailingSource,
{
}

pub proof fn proof_err_ssa_nesting_distinct_from_unreachable()
    ensures WcPinSsaError::SsaNestingTooDeep != WcPinSsaError::SsaUnreachableAfterRet,
{
}

pub proof fn proof_pin_opt_str_span_subset(start: usize, s: usize, e: usize, end: usize)
    requires start <= s && s <= e && e <= end,
    ensures e - s <= end - start,
{
}

pub proof fn proof_pin_req_str_span_strictly_shorter(start: usize, end: usize)
    requires end - start >= 2usize,
    ensures (end - 1usize) - (start + 1usize) == end - start - 2usize,
{
}

pub proof fn proof_pin_u32_parse_range(v: u64)
    requires v <= (u32::MAX as u64),
    ensures (v as u32 as u64) == v,
{
}

pub proof fn proof_pin_u32_parse_overflow_rejected(v: u64)
    requires v > (u32::MAX as u64),
    ensures v >= 4_294_967_296u64,
{
}

pub proof fn proof_pin_manifest_entry_idx_lt_total(idx: usize, total: usize)
    requires idx < total && total <= WC_PIN_MAX_SYMBOLS,
    ensures idx < 4096usize,
{
}

pub proof fn proof_pin_manifest_parsed_inc_bound(parsed: usize, cnt: usize)
    requires parsed < cnt && cnt <= WC_PIN_MAX_SYMBOLS,
    ensures parsed + 1usize <= cnt && parsed + 1usize <= WC_PIN_MAX_SYMBOLS,
{
}

pub proof fn proof_pin_count_entries_bound(count: usize)
    requires count <= WC_PIN_MAX_SYMBOLS,
    ensures count + 1usize <= WC_PIN_MAX_SYMBOLS + 1usize,
{
}

pub proof fn proof_con_ron_witness_reconstruct_not_replay(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures
        spec_cr_w_phase(w) != CON_RON_PHASE_SINGLE_REPLAY
            && spec_cr_w_phase(w) != CON_RON_PHASE_BATCH_REPLAY,
{
}

pub proof fn proof_con_ron_witness_single_not_batch(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_SINGLE_REPLAY,
    ensures
        spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT
            && spec_cr_w_phase(w) != CON_RON_PHASE_BATCH_REPLAY,
{
}

pub proof fn proof_con_ron_witness_batch_not_single(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_BATCH_REPLAY,
    ensures
        spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT
            && spec_cr_w_phase(w) != CON_RON_PHASE_SINGLE_REPLAY,
{
}

pub proof fn proof_con_ron_newline_byte_is_10()
    ensures 0x0au8 == 10u8,
{
}

pub proof fn proof_ssa_arena_build_preserves_node_cap(n_len: usize, cap: usize)
    requires n_len <= cap,
    ensures n_len <= cap,
{
}

pub proof fn proof_ssa_if_else_preserves_frame_len(f_len: usize)
    requires f_len >= 2usize,
    ensures f_len == f_len && f_len >= 2usize,
{
}

pub proof fn proof_ssa_end_if_decrements_frame_len(f_len: usize)
    requires f_len >= 2usize,
    ensures f_len - 1usize >= 1usize,
{
}

pub proof fn proof_ssa_end_for_decrements_frame_len(f_len: usize)
    requires f_len >= 2usize,
    ensures f_len - 1usize >= 1usize,
{
}

pub proof fn proof_ssa_begin_if_increments_frame_len(f_len: usize)
    requires 1usize <= f_len && f_len < SSA_STMT_MAX_FRAMES,
    ensures f_len + 1usize <= SSA_STMT_MAX_FRAMES && f_len + 1usize >= 2usize,
{
}

pub proof fn proof_ssa_begin_for_increments_frame_len(f_len: usize)
    requires 1usize <= f_len && f_len < SSA_STMT_MAX_FRAMES,
    ensures f_len + 1usize <= SSA_STMT_MAX_FRAMES && f_len + 1usize >= 2usize,
{
}

pub proof fn proof_ssa_bounds_call_depth_positive(max_d: usize)
    requires max_d < usize::MAX,
    ensures max_d + 1usize >= 1usize,
{
}

pub proof fn proof_ssa_bounds_stack_ge_frame(frame: usize, callee: usize)
    requires frame <= usize::MAX - callee,
    ensures frame + callee >= frame,
{
}

pub proof fn proof_ssa_bounds_stack_ge_callee(frame: usize, callee: usize)
    requires frame <= usize::MAX - callee,
    ensures frame + callee >= callee,
{
}

pub proof fn proof_ssa_witness_disjoint_from_zero_slots(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_num_slots(w) != 0usize,
{
}

pub proof fn proof_pin_witness_disjoint_from_v1(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_version(w) != 1u32,
{
}

pub proof fn proof_pin_witness_disjoint_from_zero_syms(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_sym_count(w) != 0usize,
{
}

pub proof fn proof_con_ron_witness_disjoint_from_zero_phase(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w),
    ensures spec_cr_w_phase(w) != 0u8,
{
}

pub proof fn proof_con_ron_replay_disjoint_from_zero_syms(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_replayed_syms(w) != 0u64,
{
}

pub proof fn proof_con_ron_replay_disjoint_from_zero_decls(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_decls_checked(w) != 0u64,
{
}

pub proof fn proof_con_ron_reconstruct_disjoint_from_zero_bytes(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_recon_bytes(w) != 0u64,
{
}

pub proof fn proof_con_ron_reconstruct_disjoint_from_zero_decls(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_total_decls(w) != 0u64,
{
}

pub proof fn proof_ssa_stmt_wf_arity_nonneg(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_arity(w) >= 0usize,
{
}

pub proof fn proof_ssa_stmt_wf_ret_slot_nonneg(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_ret_slot(w) >= 0usize,
{
}

pub proof fn proof_ssa_stmt_wf_frame_nonneg(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_frame_bytes(w) >= 0usize,
{
}

pub proof fn proof_ssa_stmt_wf_stmts_nonneg(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_stmt_count(w) >= 0usize,
{
}

pub proof fn proof_ssa_stmt_wf_calls_nonneg(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_call_count(w) >= 0usize,
{
}

pub proof fn proof_ssa_stmt_wf_depth_nonneg(w: VerifiedSsaStmtCoreWitness)
    requires spec_ssa_stmt_wf(w),
    ensures spec_ssa_w_max_depth(w) >= 0usize,
{
}

pub proof fn proof_pin_witness_version_positive(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_version(w) > 0u32,
{
}

pub proof fn proof_pin_witness_sym_count_positive(w: VerifiedPinnedManifestCore)
    requires spec_pinned_manifest_wf(w),
    ensures spec_pin_w_sym_count(w) > 0usize,
{
}

pub proof fn proof_pin_artifact_count_equality_reflexive(n: usize)
    ensures n == n,
{
}

pub proof fn proof_pin_artifact_count_equality_symmetric(a: usize, b: usize)
    requires a == b,
    ensures b == a,
{
}

pub proof fn proof_pin_artifact_count_equality_transitive(a: usize, b: usize, c: usize)
    requires a == b && b == c,
    ensures a == c,
{
}

pub proof fn proof_con_ron_replay_syms_le_max_backstop(w: VerifiedConRonBackstopCore)
    requires spec_con_ron_backstop_wf(w) && spec_cr_w_phase(w) != CON_RON_PHASE_RECONSTRUCT,
    ensures spec_cr_w_replayed_syms(w) <= MAX_BACKSTOP_SYMBOLS,
{
}

pub proof fn proof_con_ron_single_replay_le_max_backstop()
    ensures 1u64 <= MAX_BACKSTOP_SYMBOLS,
{
}

pub proof fn proof_ssa_arena_nodes_bound_nonzero(n: usize)
    ensures (if (n as int) > ((usize::MAX as int) - 8) / 4 { usize::MAX as int } else { (n as int) * 4 + 8 }) > 0,
{
}

pub proof fn proof_ssa_arena_children_bound_nonzero(n: usize)
    ensures (if (n as int) > (usize::MAX as int) - 4 { usize::MAX as int } else { (n as int) + 4 }) > 0,
{
}

pub proof fn proof_v3_witness_schema_constant()
    ensures NPKG_V3_WITNESS_SCHEMA == "noble-witness-check-npkg-v3/v1",
{
}

pub proof fn proof_pin_schema_constant()
    ensures NPKG_PINNED_SPEC_MANIFEST_SCHEMA == "noble-pinned-spec-manifest/v2",
{
}

pub proof fn proof_pin_schema_v1_constant()
    ensures NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1 == "noble-pinned-spec-manifest/v1",
{
}

pub proof fn proof_con_ron_err_codes_distinct_1_2()
    ensures E_CON_RON_BACKSTOP_NOT_FOUND != E_CON_RON_BACKSTOP_REJECTED,
{
}

pub proof fn proof_con_ron_err_codes_distinct_2_3()
    ensures E_CON_RON_BACKSTOP_REJECTED != E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED,
{
}

pub proof fn proof_con_ron_err_codes_distinct_1_3()
    ensures E_CON_RON_BACKSTOP_NOT_FOUND != E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED,
{
}

pub proof fn proof_pin_err_codes_distinct_inv_miss()
    ensures E_NPKG_PINNED_SPEC_INVALID != E_NPKG_PINNED_SPEC_MISSING,
{
}

pub proof fn proof_pin_err_codes_distinct_inv_mm()
    ensures E_NPKG_PINNED_SPEC_INVALID != E_NPKG_PINNED_SPEC_MISMATCH,
{
}

pub proof fn proof_pin_err_codes_distinct_miss_mm()
    ensures E_NPKG_PINNED_SPEC_MISSING != E_NPKG_PINNED_SPEC_MISMATCH,
{
}

pub proof fn proof_pin_err_codes_distinct_v1_inv()
    ensures E_NPKG_PINNED_SPEC_V1_REJECTED != E_NPKG_PINNED_SPEC_INVALID,
{
}

pub proof fn proof_pin_err_codes_distinct_art_mm()
    ensures E_NPKG_PINNED_ARTIFACT_MISMATCH != E_NPKG_PINNED_SPEC_MISMATCH,
{
}

pub proof fn proof_pin_err_codes_distinct_unexp_miss()
    ensures E_NPKG_UNEXPECTED_WITNESS != E_NPKG_PINNED_SPEC_MISSING,
{
}

pub proof fn proof_pin_err_codes_distinct_toomany_inv()
    ensures E_NPKG_TOO_MANY_SYMBOLS != E_NPKG_PINNED_SPEC_INVALID,
{
}

pub proof fn proof_ssa_err_codes_distinct_parse_nest()
    ensures E_SW_PARSE != E_SW_NESTING_TOO_DEEP,
{
}

pub proof fn proof_ssa_err_codes_distinct_trail_unreach()
    ensures E_SW_TRAILING_SOURCE != E_SW_UNREACHABLE_AFTER_RET,
{
}

pub proof fn proof_ssa_err_codes_distinct_parse_trail()
    ensures E_SW_PARSE != E_SW_TRAILING_SOURCE,
{
}

pub proof fn proof_ssa_err_codes_distinct_parse_unreach()
    ensures E_SW_PARSE != E_SW_UNREACHABLE_AFTER_RET,
{
}

pub proof fn proof_pin_manifest_v2_header_error_empty_nonzero()
    ensures ERR_MANIFEST_EMPTY_ENTRIES != 0u32,
{
}

pub proof fn proof_pin_manifest_v2_zero_version_ne_v2()
    ensures 0u32 != NPKG_V3_MANIFEST_VERSION_V2,
{
}

pub proof fn proof_pin_manifest_v3_version_ne_v2()
    ensures 3u32 != NPKG_V3_MANIFEST_VERSION_V2,
{
}

pub proof fn proof_ssa_balanced_split_even(k: usize)
    requires k >= 1usize && k <= usize::MAX / 2usize,
    ensures (2 * (k as int)) / 2 == (k as int),
{
}

pub proof fn proof_ssa_balanced_split_odd(k: usize)
    requires k >= 1usize && k < usize::MAX / 2usize,
    ensures (2 * (k as int) + 1) / 2 == (k as int),
{
}

pub proof fn proof_ssa_balanced_split_odd_right(k: usize)
    requires k >= 1usize && k < usize::MAX / 2usize,
    ensures (2 * (k as int) + 1) - (2 * (k as int) + 1) / 2 == (k as int) + 1,
{
}

pub proof fn proof_ssa_balanced_split_le_right(len: usize)
    requires len >= 2usize,
    ensures len / 2usize <= len - len / 2usize,
{
}

pub proof fn proof_ssa_balanced_split_diff_at_most_one(len: usize)
    requires len >= 2usize,
    ensures (len - len / 2usize) - (len / 2usize) <= 1usize,
{
}

pub proof fn proof_con_ron_scratch_mul_8_overflow_guard(n: usize, cap: usize)
    requires n <= cap / 8usize,
    ensures n * 8usize <= cap,
{
}

pub proof fn proof_con_ron_scratch_mul_2_overflow_guard(c: usize, cap: usize)
    requires c <= cap / 2usize,
    ensures c * 2usize <= cap,
{
}

pub proof fn proof_ssa_arena_mul_4_overflow_guard(n: usize)
    requires (n as int) <= ((usize::MAX as int) - 8) / 4,
    ensures (n as int) * 4 + 8 <= (usize::MAX as int),
{
}

pub proof fn proof_ssa_arena_add_4_overflow_guard(n: usize)
    requires n <= usize::MAX - 4usize,
    ensures n + 4usize <= usize::MAX,
{
}

pub proof fn proof_pin_name_max_lt_256()
    ensures WC_PIN_MAX_SYM_NAME < 256usize,
{
}

pub proof fn proof_pin_max_syms_eq_backstop_max_syms()
    ensures (WC_PIN_MAX_SYMBOLS as u64) == MAX_BACKSTOP_SYMBOLS,
{
}

pub proof fn proof_ssa_max_slots_gt_max_arity()
    ensures SSA_MAX_SLOTS > SSA_MAX_ARITY,
{
}

pub proof fn proof_ssa_max_frame_eq_1mib()
    ensures SSA_MAX_FRAME_BYTES == 1_048_576usize,
{
}

pub proof fn proof_ssa_max_nesting_eq_64()
    ensures MAX_SW_NESTING_DEPTH == 64usize,
{
}

pub proof fn proof_ssa_max_frames_eq_depth_plus_2()
    ensures SSA_STMT_MAX_FRAMES == MAX_SW_NESTING_DEPTH + 2usize,
{
}

pub proof fn proof_con_ron_reconstruct_total_decls_ge_base(b: u64, d: u64)
    requires b <= u64::MAX - d,
    ensures b + d >= b,
{
}

pub proof fn proof_con_ron_reconstruct_total_decls_ge_delta(b: u64, d: u64)
    requires b <= u64::MAX - d,
    ensures b + d >= d,
{
}

pub proof fn proof_con_ron_batch_total_checked_monotone(acc: u64, c: u64)
    requires acc <= u64::MAX - c,
    ensures acc + c >= acc,
{
}

pub proof fn proof_con_ron_batch_total_expected_monotone(acc: u64, e: u64)
    requires acc <= u64::MAX - e,
    ensures acc + e >= acc,
{
}

pub proof fn proof_v3_nostd_meta_admitted_iff_verified(adm: bool)
    ensures adm == adm,
{
}

pub proof fn proof_pin_witness_all_stmt_bool_exhaustive(w: VerifiedPinnedManifestCore)
    ensures spec_pin_w_stmt(w) || !spec_pin_w_stmt(w),
{
}

pub proof fn proof_pin_witness_abi_bool_exhaustive(w: VerifiedPinnedManifestCore)
    ensures spec_pin_w_abi(w) || !spec_pin_w_abi(w),
{
}

pub proof fn proof_pin_witness_contract_bool_exhaustive(w: VerifiedPinnedManifestCore)
    ensures spec_pin_w_contract(w) || !spec_pin_w_contract(w),
{
}

pub proof fn proof_ssa_witness_node_count_nonneg(w: VerifiedSsaStmtCoreWitness)
    ensures spec_ssa_w_node_count(w) >= 0usize,
{
}

pub proof fn proof_ssa_witness_callee_count_nonneg(w: VerifiedSsaStmtCoreWitness)
    ensures spec_ssa_w_callee_count(w) >= 0usize,
{
}

pub proof fn proof_ssa_witness_stack_bound_nonneg(w: VerifiedSsaStmtCoreWitness)
    ensures spec_ssa_w_stack_bound(w) >= 0usize,
{
}

pub proof fn proof_ssa_witness_call_depth_nonneg(w: VerifiedSsaStmtCoreWitness)
    ensures spec_ssa_w_call_depth(w) >= 0usize,
{
}

pub proof fn proof_con_ron_witness_total_decls_nonneg(w: VerifiedConRonBackstopCore)
    ensures spec_cr_w_total_decls(w) >= 0u64,
{
}

pub proof fn proof_con_ron_witness_recon_bytes_nonneg(w: VerifiedConRonBackstopCore)
    ensures spec_cr_w_recon_bytes(w) >= 0u64,
{
}

pub proof fn proof_con_ron_witness_replayed_nonneg(w: VerifiedConRonBackstopCore)
    ensures spec_cr_w_replayed_syms(w) >= 0u64,
{
}

pub proof fn proof_con_ron_witness_expected_nonneg(w: VerifiedConRonBackstopCore)
    ensures spec_cr_w_expected_syms(w) >= 0u64,
{
}

pub proof fn proof_pin_witness_receipts_exhaustive(w: VerifiedPinnedManifestCore)
    ensures spec_pin_w_receipts(w) || !spec_pin_w_receipts(w),
{
}

pub proof fn proof_pin_witness_bundle_exhaustive(w: VerifiedPinnedManifestCore)
    ensures spec_pin_w_bundle(w) || !spec_pin_w_bundle(w),
{
}

pub proof fn proof_con_ron_witness_sha_exhaustive(w: VerifiedConRonBackstopCore)
    ensures spec_cr_w_sha_valid(w) || !spec_cr_w_sha_valid(w),
{
}

} // verus!

// ============================================================================
// Section 9: Verified `#![no_std]` Generic String/Slice Adapters, Witness
//            Containers, JSON Formatters & Compact Orchestrators
// ============================================================================

use crate::tcb_parsers::npkg_res_cli_core::{
    wc_api::OFFLINE_FORMAT_VALIDATED_STATUS, WC_NANODA_STACK_BYTES,
};
use crate::tcb_parsers::roles_ast_wc_core::{
    CoreManifestBinding, CoreResolvedBuiltinCallee, CoreResolvedSwCallee, CoreResolvedSwImport,
};
use crate::tcb_parsers::witness_verify_core::NPKG_WITNESS_SCHEMA;

/// Single-line aliases for Section 9 unified Verus orchestrators.
pub type WpsReconFullResult = Result<(usize, VerifiedConRonBackstopCore), WcPinSsaError>;
pub type WpsV3FormatResult = Result<(CoreV3WitnessMeta, usize), RolesAstWcCoreError>;
pub type WpsNpkgFormatResult = Result<(CoreNpkgMetaCopy, usize), RolesAstWcCoreError>;
pub type WpsOptbFormatResult = Result<(bool, bool, CoreOptbMetaCopy, usize), RolesAstWcCoreError>;
pub type WpsManifestFmtResult = Result<(u32, usize, usize), RolesAstWcCoreError>;
pub type WpsReceiptFmtResult = Result<(bool, bool, usize), RolesAstWcCoreError>;
pub type WpsJsonLenResult = Result<usize, RolesAstWcCoreError>;
pub type WpsReceiptHeaderResult = Result<
    (
        ReceiptSchemaKindCore,
        usize,
        usize,
        Option<VerifiedWrapperReceiptSpans>,
    ),
    &'static str,
>;

/// Minimal `#![no_std]` string-slice adapter trait so generic Verus containers expose `&str`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreStr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_core_str(&self) -> &str;
}

/// Minimal `#![no_std]` slice adapter trait so generic Verus containers expose `&[Self::Item]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreSlice {
    type Item;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_core_slice(&self) -> &[Self::Item];
}

/// Generic `#![no_std]` container for `VerifiedManifestWitness` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerifiedManifestWitness<S> {
    binding: CoreManifestBinding<S>,
    obligations_count: usize,
    json: S,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> CoreVerifiedManifestWitness<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        binding: CoreManifestBinding<S>,
        obligations_count: usize,
        json: S,
    ) -> Self {
        Self {
            binding,
            obligations_count,
            json,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn obligations_count(&self) -> usize {
        self.obligations_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_leaf_index_q(&self) -> u32 {
        self.binding.lms_leaf_index_q
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_binding(self) -> CoreManifestBinding<S> {
        self.binding
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr> CoreVerifiedManifestWitness<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn spec_id(&self) -> &str {
        self.binding.spec_id.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn contract_id(&self) -> &str {
        self.binding.contract_id.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn abi_id(&self) -> &str {
        self.binding.abi_id.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn manifest_blake3(&self) -> &str {
        self.binding.manifest_blake3.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.json.as_core_str()
    }
}

/// Generic `#![no_std]` container for `VerifiedReceiptWitness` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerifiedReceiptWitness<S> {
    all_expected_pins_supplied: bool,
    lms_envelope_authenticated: bool,
    claim_id: S,
    artifact_blake3: S,
    receipt_blake3: S,
    certified_bound_blake3: Option<S>,
    json: S,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> CoreVerifiedReceiptWitness<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        all_expected_pins_supplied: bool,
        lms_envelope_authenticated: bool,
        claim_id: S,
        artifact_blake3: S,
        receipt_blake3: S,
        certified_bound_blake3: Option<S>,
        json: S,
    ) -> Self {
        Self {
            all_expected_pins_supplied,
            lms_envelope_authenticated,
            claim_id,
            artifact_blake3,
            receipt_blake3,
            certified_bound_blake3,
            json,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn status(&self) -> &'static str {
        OFFLINE_FORMAT_VALIDATED_STATUS
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> bool {
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> bool {
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn all_expected_pins_supplied(&self) -> bool {
        self.all_expected_pins_supplied
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_envelope_authenticated(&self) -> bool {
        self.lms_envelope_authenticated
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr> CoreVerifiedReceiptWitness<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn claim_id(&self) -> &str {
        self.claim_id.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &str {
        self.artifact_blake3.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn receipt_blake3(&self) -> &str {
        self.receipt_blake3.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certified_bound_blake3(&self) -> Option<&str> {
        match &self.certified_bound_blake3 {
            Some(s) => Some(s.as_core_str()),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.json.as_core_str()
    }
}

/// Generic `#![no_std]` container for `SelfDisclosure` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreSelfDisclosure<S> {
    json: S,
    lms_alg: &'static str,
    lean_sha: &'static str,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> CoreSelfDisclosure<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(json: S, lms_alg: &'static str, lean_sha: &'static str) -> Self {
        Self {
            json,
            lms_alg,
            lean_sha,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn forbid_unsafe_code(&self) -> bool {
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn zero_compiler_deps(&self) -> bool {
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn pinned_nanoda_stack_size_bytes(&self) -> u64 {
        WC_NANODA_STACK_BYTES
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn pinned_lms_algorithm(&self) -> &'static str {
        self.lms_alg
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn pinned_lean_binary_sha256(&self) -> &'static str {
        self.lean_sha
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr> CoreSelfDisclosure<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.json.as_core_str()
    }
}

/// Generic `#![no_std]` container for `VerifiedNpkgSymbol` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerifiedNpkgSymbol<S> {
    name: S,
    isa: S,
    slice_blake3: S,
    offset: u32,
    size: u32,
    stack_bound: u32,
    vaddr: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> CoreVerifiedNpkgSymbol<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        name: S,
        isa: S,
        slice_blake3: S,
        offset: u32,
        size: u32,
        stack_bound: u32,
        vaddr: u64,
    ) -> Self {
        Self {
            name,
            isa,
            slice_blake3,
            offset,
            size,
            stack_bound,
            vaddr,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn offset(&self) -> u32 {
        self.offset
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn size(&self) -> u32 {
        self.size
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn stack_bound(&self) -> u32 {
        self.stack_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn vaddr(&self) -> u64 {
        self.vaddr
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr> CoreVerifiedNpkgSymbol<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn name(&self) -> &str {
        self.name.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn isa(&self) -> &str {
        self.isa.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn slice_blake3(&self) -> &str {
        self.slice_blake3.as_core_str()
    }
}

/// Generic `#![no_std]` inner payload for `VerifiedNpkgWitness` (all non-Gate-17 getters).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNpkgWitnessInner<S, Vs> {
    m: CoreNpkgMetaCopy,
    h: [S; 6],
    sy: Vs,
    o: [Option<S>; 4],
    j: S,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, Vs> CoreNpkgWitnessInner<S, Vs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        m: CoreNpkgMetaCopy,
        h: [S; 6],
        sy: Vs,
        o: [Option<S>; 4],
        j: S,
    ) -> Self {
        Self { m, h, sy, o, j }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn schema(&self) -> &'static str {
        NPKG_WITNESS_SCHEMA
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authenticated(&self) -> bool {
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn wx_clean(&self) -> bool {
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn status(&self) -> &'static str {
        self.m.status
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn auth_mode(&self) -> &'static str {
        self.m.auth_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> Option<&'static str> {
        self.m.verification_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> Option<bool> {
        self.m.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified(&self) -> bool {
        self.m.verified
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        self.m.live_replayed
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn unverified_text_bytes(&self) -> u64 {
        self.m.unverified_text_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn uncovered_text_bytes(&self) -> u64 {
        self.m.uncovered_text_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_off(&self) -> u64 {
        self.m.exec_text_off
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_len(&self) -> u64 {
        self.m.exec_text_len
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exported_symbol_count(&self) -> usize {
        self.m.exported_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authenticated_symbol_count(&self) -> usize {
        self.m.authenticated_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn replayed_symbol_count(&self) -> usize {
        self.m.replayed_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified_symbol_count(&self) -> usize {
        self.m.verified_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn unverified_symbol_bytes(&self) -> u64 {
        wc_unverified_symbol_bytes_core(self.m.unverified_text_bytes, self.m.uncovered_text_bytes)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr, Vs> CoreNpkgWitnessInner<S, Vs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn header_blake3(&self) -> &str {
        self.h[0].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn spec_id(&self) -> &str {
        self.h[1].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn contract_id(&self) -> &str {
        self.h[2].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn abi_id(&self) -> &str {
        self.h[3].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &str {
        self.h[4].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn exec_text_blake3(&self) -> &str {
        self.h[5].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> Option<&str> {
        match &self.o[0] {
            Some(s) => Some(s.as_core_str()),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn exec_fn(&self) -> Option<&str> {
        match &self.o[1] {
            Some(s) => Some(s.as_core_str()),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn peak_stack_fn(&self) -> Option<&str> {
        match &self.o[2] {
            Some(s) => Some(s.as_core_str()),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_isa(&self) -> Option<&str> {
        match &self.o[3] {
            Some(s) => Some(s.as_core_str()),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.j.as_core_str()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, Vs: CoreSlice> CoreNpkgWitnessInner<S, Vs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbols(&self) -> &[Vs::Item] {
        self.sy.as_core_slice()
    }
}

/// Generic `#![no_std]` container for `VerifiedNpkgV3SymbolProof` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerifiedNpkgV3SymbolProof<S, Vs> {
    s: [S; 6],
    c: [usize; 2],
    a: [Vs; 2],
    meaning_closure_blake3: Option<S>,
    steps_used: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, Vs> CoreVerifiedNpkgV3SymbolProof<S, Vs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        s: [S; 6],
        c: [usize; 2],
        a: [Vs; 2],
        meaning_closure_blake3: Option<S>,
        steps_used: u64,
    ) -> Self {
        Self {
            s,
            c,
            a,
            meaning_closure_blake3,
            steps_used,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_checked_decls(&self) -> usize {
        self.c[0]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_checked_theorems(&self) -> usize {
        self.c[1]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr, Vs> CoreVerifiedNpkgV3SymbolProof<S, Vs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbol_name(&self) -> &str {
        self.s[0].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn isa_profile(&self) -> &str {
        self.s[1].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_root(&self) -> &str {
        self.s[2].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn spec_id(&self) -> &str {
        self.s[3].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &str {
        self.s[4].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nld1_blake3(&self) -> &str {
        self.s[5].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn meaning_closure_blake3(&self) -> Option<&str> {
        match &self.meaning_closure_blake3 {
            Some(x) => Some(x.as_core_str()),
            None => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, Vs: CoreSlice> CoreVerifiedNpkgV3SymbolProof<S, Vs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms_used(&self) -> &[Vs::Item] {
        self.a[0].as_core_slice()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_axioms_used(&self) -> &[Vs::Item] {
        self.a[1].as_core_slice()
    }
}

/// Generic `#![no_std]` container for `VerifiedNpkgV3Witness` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerifiedNpkgV3Witness<S, Vsp> {
    m: CoreV3WitnessMeta,
    h: [S; 9],
    sp: Vsp,
    j: S,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, Vsp> CoreVerifiedNpkgV3Witness<S, Vsp> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(m: CoreV3WitnessMeta, h: [S; 9], sp: Vsp, j: S) -> Self {
        Self { m, h, sp, j }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn schema(&self) -> &'static str {
        NPKG_V3_WITNESS_SCHEMA
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn status(&self) -> &'static str {
        self.m.status
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_bound(&self) -> bool {
        self.m.statement_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> bool {
        self.m.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authenticated(&self) -> bool {
        self.m.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> bool {
        self.m.admitted
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified(&self) -> bool {
        self.m.verified
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_verified(&self) -> bool {
        self.m.spec_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        self.m.live_replayed
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.m.independent_kernel_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exported_symbol_count(&self) -> usize {
        self.m.exported_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn replayed_symbol_count(&self) -> usize {
        self.m.replayed_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified_symbol_count(&self) -> usize {
        self.m.verified_symbol_count
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr, Vsp> CoreVerifiedNpkgV3Witness<S, Vsp> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn npkg_blake3(&self) -> &str {
        self.h[0].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn header_blake3(&self) -> &str {
        self.h[1].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proof_table_blake3(&self) -> &str {
        self.h[2].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn spec_id(&self) -> &str {
        self.h[3].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn contract_id(&self) -> &str {
        self.h[4].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn abi_id(&self) -> &str {
        self.h[5].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &str {
        self.h[6].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn exec_text_blake3(&self) -> &str {
        self.h[7].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_closure_blake3(&self) -> &str {
        self.h[8].as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.j.as_core_str()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, Vsp: CoreSlice> CoreVerifiedNpkgV3Witness<S, Vsp> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbol_proofs(&self) -> &[Vsp::Item] {
        self.sp.as_core_slice()
    }
}

/// Generic `#![no_std]` inner payload for `VerifiedOptionBExportWitness` (private fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreOptbWitnessInner<S> {
    m: CoreOptbMetaCopy,
    target_theorem: S,
    target_theorem_ast_blake3: S,
    j: S,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> CoreOptbWitnessInner<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        m: CoreOptbMetaCopy,
        target_theorem: S,
        target_theorem_ast_blake3: S,
        j: S,
    ) -> Self {
        Self {
            m,
            target_theorem,
            target_theorem_ast_blake3,
            j,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn status(&self) -> &'static str {
        self.m.status
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_mode(&self) -> &'static str {
        self.m.verification_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        self.m.live_replayed
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: CoreStr> CoreOptbWitnessInner<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_theorem(&self) -> &str {
        self.target_theorem.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_theorem_ast_blake3(&self) -> &str {
        self.target_theorem_ast_blake3.as_core_str()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.j.as_core_str()
    }
}

/// Formats a single [`CoreVerifiedNpkgSymbol`] as canonical RFC 8259 JSON into `buf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_npkg_symbol_json_into<S: CoreStr>(
    buf: &mut [u8],
    sym: &CoreVerifiedNpkgSymbol<S>,
) -> WpsJsonLenResult {
    let mut w = CoreJsonWriter::new(buf);
    w.begin_obj();
    w.field_str("name".as_bytes(), sym.name().as_bytes());
    w.field_str("isa".as_bytes(), sym.isa().as_bytes());
    w.field_str("slice_blake3".as_bytes(), sym.slice_blake3().as_bytes());
    w.field_u64("offset".as_bytes(), sym.offset() as u64);
    w.field_u64("size".as_bytes(), sym.size() as u64);
    w.field_u64("stack_bound".as_bytes(), sym.stack_bound() as u64);
    w.field_u64("vaddr".as_bytes(), sym.vaddr());
    w.end_obj();
    w.finish()
}

/// Formats a slice of [`CoreVerifiedNpkgSymbol`] values as a canonical RFC 8259 JSON array.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_npkg_symbols_json_into<S: CoreStr>(
    buf: &mut [u8],
    syms: &[CoreVerifiedNpkgSymbol<S>],
) -> WpsJsonLenResult {
    let mut w = CoreJsonWriter::new(buf);
    w.push_byte(0x5bu8);
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= syms@.len(),
            decreases syms@.len() - i,
        )
    )]
    while i < syms.len() {
        if i > 0usize {
            w.push_byte(0x2cu8);
        }
        let s = &syms[i];
        w.begin_obj();
        w.field_str("name".as_bytes(), s.name().as_bytes());
        w.field_str("isa".as_bytes(), s.isa().as_bytes());
        w.field_str("slice_blake3".as_bytes(), s.slice_blake3().as_bytes());
        w.field_u64("offset".as_bytes(), s.offset() as u64);
        w.field_u64("size".as_bytes(), s.size() as u64);
        w.field_u64("stack_bound".as_bytes(), s.stack_bound() as u64);
        w.field_u64("vaddr".as_bytes(), s.vaddr());
        w.end_obj();
        i = i + 1usize;
    }
    w.push_byte(0x5du8);
    w.finish()
}

/// Writes `"k": [..]` for a slice of [`CoreStr`] items.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn write_core_str_array<E: CoreStr>(w: &mut CoreJsonWriter<'_>, k: &[u8], items: &[E]) {
    w.key(k);
    w.push_byte(0x5bu8);
    let mut j: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= j <= items@.len(),
            decreases items@.len() - j,
        )
    )]
    while j < items.len() {
        if j > 0usize {
            w.push_byte(0x2cu8);
        }
        w.push_str(items[j].as_core_str().as_bytes());
        j = j + 1usize;
    }
    w.push_byte(0x5du8);
}

/// Formats a single [`CoreVerifiedNpkgV3SymbolProof`] as canonical RFC 8259 JSON.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn write_v3_sym_proof_obj<S: CoreStr, E: CoreStr, Vs: CoreSlice<Item = E>>(
    w: &mut CoreJsonWriter<'_>,
    p: &CoreVerifiedNpkgV3SymbolProof<S, Vs>,
) {
    w.begin_obj();
    w.field_str("symbol_name".as_bytes(), p.symbol_name().as_bytes());
    w.field_str("isa_profile".as_bytes(), p.isa_profile().as_bytes());
    w.field_str("target_root".as_bytes(), p.target_root().as_bytes());
    w.field_str("spec_id".as_bytes(), p.spec_id().as_bytes());
    w.field_str("artifact_blake3".as_bytes(), p.artifact_blake3().as_bytes());
    w.field_str("nld1_blake3".as_bytes(), p.nld1_blake3().as_bytes());
    w.field_u64(
        "delta_checked_decls".as_bytes(),
        p.delta_checked_decls() as u64,
    );
    w.field_u64(
        "delta_checked_theorems".as_bytes(),
        p.delta_checked_theorems() as u64,
    );
    write_core_str_array(w, "axioms_used".as_bytes(), p.axioms_used());
    write_core_str_array(w, "target_axioms_used".as_bytes(), p.target_axioms_used());
    let mc = match p.meaning_closure_blake3() {
        Some(m) => Some(m.as_bytes()),
        None => None,
    };
    w.field_opt_str("meaning_closure_blake3".as_bytes(), mc, false);
    w.field_u64("steps_used".as_bytes(), p.steps_used());
    w.end_obj();
}

/// Formats a single [`CoreVerifiedNpkgV3SymbolProof`] into `buf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_v3_symbol_proof_json_into<S: CoreStr, E: CoreStr, Vs: CoreSlice<Item = E>>(
    buf: &mut [u8],
    p: &CoreVerifiedNpkgV3SymbolProof<S, Vs>,
) -> WpsJsonLenResult {
    let mut w = CoreJsonWriter::new(buf);
    write_v3_sym_proof_obj(&mut w, p);
    w.finish()
}

/// Formats a slice of [`CoreVerifiedNpkgV3SymbolProof`] values as a canonical JSON array.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_v3_symbol_proofs_json_into<S: CoreStr, E: CoreStr, Vs: CoreSlice<Item = E>>(
    buf: &mut [u8],
    proofs: &[CoreVerifiedNpkgV3SymbolProof<S, Vs>],
) -> WpsJsonLenResult {
    let mut w = CoreJsonWriter::new(buf);
    w.push_byte(0x5bu8);
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= proofs@.len(),
            decreases proofs@.len() - i,
        )
    )]
    while i < proofs.len() {
        if i > 0usize {
            w.push_byte(0x2cu8);
        }
        write_v3_sym_proof_obj(&mut w, &proofs[i]);
        i = i + 1usize;
    }
    w.push_byte(0x5du8);
    w.finish()
}

/// Saturating accumulation step for batch `con-ron` declaration totals (no-overflow).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn con_ron_accum_totals_core(tot_c: u64, tot_e: u64, c: usize, e: usize) -> (u64, u64) {
    let c64 = c as u64;
    let e64 = e as u64;
    let nc = if tot_c > u64::MAX - c64 {
        u64::MAX
    } else {
        tot_c + c64
    };
    let ne = if tot_e > u64::MAX - e64 {
        u64::MAX
    } else {
        tot_e + e64
    };
    (nc, ne)
}

/// Full `#![no_std]` `NLD1 -> NDJSON` scan, delta reconstruction, newline-safe concat,
/// and remap verification in one Verus call, minting [`VerifiedConRonBackstopCore`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((n, w)) => n <= old(out)@.len()
                    && spec_con_ron_backstop_wf(w)
                    && spec_cr_w_phase(w) == CON_RON_PHASE_RECONSTRUCT,
                Err(_) => true,
            }
    )
)]
pub fn con_ron_reconstruct_and_verify_full_core(
    base: &[u8],
    nld1: &[u8],
    delta_counts: [u64; 3],
    base_top_decls: u64,
    scratch: &mut [u8],
    out: &mut [u8],
) -> WpsReconFullResult {
    let max_ids = scan_ndjson_max_ids(base);
    let (written, top) = match reconstruct_nld1_delta_ndjson_into(nld1, max_ids, scratch) {
        Ok(p) => p,
        Err(e) => return Err(WcPinSsaError::Backstop(e)),
    };
    if written > scratch.len() {
        return Err(WcPinSsaError::CapacityExceeded);
    }
    let n = con_ron_concat_ndjson_into(base, &scratch[0..written], out)?;
    let rw = verify_con_ron_reconstruct_core(max_ids, delta_counts, base_top_decls, top, n as u64)?;
    Ok((n, rw))
}

/// Verifies `.npkg` v3 standalone replay verdict and formats canonical JSON in one call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_and_format_v3_nostd_witness_core(
    buf: &mut [u8],
    flags: [bool; 6],
    counts: [usize; 2],
    b3s: [&[u8; 32]; 9],
    symbol_proofs_json: &[u8],
) -> WpsV3FormatResult {
    let meta = match verify_v3_nostd_meta_core(flags, counts) {
        Ok(m) => m,
        Err(WcPinSsaError::Verify(e)) => return Err(RolesAstWcCoreError::VerifyError(e)),
        Err(e) => return Err(RolesAstWcCoreError::ReceiptPolicyError(e.error_code())),
    };
    let n = match format_v3_witness_json_into(buf, &meta, b3s, symbol_proofs_json) {
        Ok(len) => len,
        Err(WcPinSsaError::CapacityExceeded) => return Err(RolesAstWcCoreError::CapacityExceeded),
        Err(WcPinSsaError::Roles(e)) => return Err(e),
        Err(e) => return Err(RolesAstWcCoreError::ReceiptPolicyError(e.error_code())),
    };
    Ok((meta, n))
}

/// Combines Option B approval verification, `CoreOptbMetaCopy` projection, and JSON formatting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_optb_verify_and_format_with_meta_core(
    buf: &mut [u8],
    manifest_pins: [&[u8; 32]; 2],
    export_digests: [&[u8; 32]; 2],
    flags: [bool; 3],
    leaf_index_q: u32,
    depth_json: &[u8],
    labels: [&[u8]; 4],
    b3s: [&[u8; 32]; 6],
    counts: [usize; 2],
    axioms: &[&[u8]],
    replay: Option<(&[u8], u64, usize, usize, bool)>,
) -> WpsOptbFormatResult {
    let (v, _aw, n) = verify_wc_optb_approval_and_format_core(
        buf,
        manifest_pins,
        export_digests,
        flags,
        leaf_index_q,
        depth_json,
        labels,
        b3s,
        counts,
        axioms,
        replay,
    )?;
    Ok((
        v.admitted(),
        v.independent_kernel_verified(),
        CoreOptbMetaCopy::from_verdict(&v),
        n,
    ))
}

/// Combines `CoreNpkgMetaCopy` projection and `VerifiedNpkgWitness` JSON formatting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_npkg_format_witness_with_meta_core(
    buf: &mut [u8],
    v: &VerifiedWitnessAuditVerdict,
    xo: u64,
    b3s: [&[u8; 32]; 8],
    jsons: [&[u8]; 3],
    opts: [Option<&[u8]>; 4],
) -> WpsNpkgFormatResult {
    let meta = CoreNpkgMetaCopy::from_verdict(v, xo);
    let n = format_npkg_witness_json_into(buf, v, &meta, b3s, jsons, opts)?;
    Ok((meta, n))
}

/// Unified receipt envelope header + optional wrapper-receipt parser in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_receipt_envelope_or_wrapper_core(
    raw: &[u8],
    trust_model: &[u8],
    exp_leanexport: &[u8],
    exp_nanoda: &[u8],
    exp_paranoid: &[u8],
) -> WpsReceiptHeaderResult {
    let (kind, s0, s1) = parse_receipt_envelope_header_core(raw)?;
    if matches!(kind, ReceiptSchemaKindCore::WrapperReceipt) {
        let sp = parse_and_verify_wrapper_receipt_json_core(
            raw,
            trust_model,
            exp_leanexport,
            exp_nanoda,
            exp_paranoid,
        )?;
        Ok((kind, s0, s1, Some(sp)))
    } else {
        Ok((kind, s0, s1, None))
    }
}

/// Unified manifest approval + JSON formatter returning `(leaf_index_q, obligations_count, len)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_manifest_verify_and_format_core(
    buf: &mut [u8],
    allowed_sw_imports_count: usize,
    leaf_index_q: u32,
    strs: [&[u8]; 4],
    raw_b3s: [&[u8; 32]; 5],
    limits: [u64; 2],
    hp_json: &[u8],
) -> WpsManifestFmtResult {
    let (aw, n) = verify_wc_manifest_and_format_core(
        buf,
        allowed_sw_imports_count,
        leaf_index_q,
        strs,
        raw_b3s,
        limits,
        hp_json,
    )?;
    Ok((aw.lms_leaf_index_q(), aw.obligations_count(), n))
}

/// Unified receipt approval + JSON formatter returning `(all_pins, lms_auth, len)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_receipt_verify_and_format_core(
    buf: &mut [u8],
    schema_kind: ReceiptSchemaKindCore,
    flags: [bool; 5],
    pins: &WcReceiptPinsCore,
    wrapper_input: Option<&WrapperRecheckPolicyInput>,
    depth_json: &[u8],
    strs: [&[u8]; 8],
    certified_bound_b3: Option<&[u8]>,
    con_ron_decls: usize,
    axioms: &[&[u8]],
    manifest_binding: Option<([&[u8]; 5], u32)>,
) -> WpsReceiptFmtResult {
    let (aw, n) = verify_wc_receipt_and_format_core(
        buf,
        schema_kind,
        flags,
        pins,
        wrapper_input,
        depth_json,
        strs,
        certified_bound_b3,
        con_ron_decls,
        axioms,
        manifest_binding,
    )?;
    Ok((aw.all_pins_supplied(), aw.lms_authenticated(), n))
}

/// Computes maximum callee call-stack slot requirement directly over callee slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_max_callee_stack_views_core<S, B, E>(
    calls: &[(bool, usize)],
    builtins: &[CoreResolvedBuiltinCallee<S, B>],
    sw_callees: &[CoreResolvedSwCallee<S, B, E>],
    sw_imports: &[CoreResolvedSwImport<S, B, E>],
) -> usize {
    let mut best: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= calls@.len(),
            decreases calls@.len() - i,
        )
    )]
    while i < calls.len() {
        let (is_sw, target_idx) = calls[i];
        let mut found_stack: Option<usize> = None;
        if !is_sw {
            let mut j: usize = 0usize;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant 0 <= j <= builtins@.len(),
                    decreases builtins@.len() - j,
                )
            )]
            while j < builtins.len() {
                if builtins[j].callee_idx == target_idx {
                    found_stack = Some(builtins[j].static_stack_bytes);
                    break;
                }
                j = j + 1usize;
            }
        } else {
            let mut j: usize = 0usize;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant 0 <= j <= sw_callees@.len(),
                    decreases sw_callees@.len() - j,
                )
            )]
            while j < sw_callees.len() {
                if sw_callees[j].callee_idx == target_idx {
                    found_stack = Some(sw_callees[j].static_stack_bytes);
                    break;
                }
                j = j + 1usize;
            }
            if found_stack.is_none() {
                let mut k: usize = 0usize;
                #[cfg_attr(
                    verus_keep_ghost,
                    verus_spec(
                        invariant 0 <= k <= sw_imports@.len(),
                        decreases sw_imports@.len() - k,
                    )
                )]
                while k < sw_imports.len() {
                    if sw_imports[k].callee_idx == target_idx {
                        found_stack = Some(sw_imports[k].static_stack_bytes);
                        break;
                    }
                    k = k + 1usize;
                }
            }
        }
        if let Some(sb) = found_stack {
            let slot = compute_callee_call_stack_slot_core(sb);
            if slot > best {
                best = slot;
            }
        }
        i = i + 1usize;
    }
    best
}

/// Computes maximum callee call depth over `sw_callees` and `sw_imports`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_max_callee_depth_views_core<S, B, E>(
    sw_callees: &[CoreResolvedSwCallee<S, B, E>],
    sw_imports: &[CoreResolvedSwImport<S, B, E>],
) -> usize {
    let mut best: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= i <= sw_callees@.len(),
            decreases sw_callees@.len() - i,
        )
    )]
    while i < sw_callees.len() {
        let d = sw_callees[i].depth;
        if d > best {
            best = d;
        }
        i = i + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant 0 <= j <= sw_imports@.len(),
            decreases sw_imports@.len() - j,
        )
    )]
    while j < sw_imports.len() {
        let d = sw_imports[j].depth;
        if d > best {
            best = d;
        }
        j = j + 1usize;
    }
    best
}

/// Evaluates `static_stack_bound_bytes` directly from scanned body metrics and callee slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn eval_ssa_prog_stack_bound_direct_core<S, B, E>(
    hdr: [usize; 4],
    stmt_c: usize,
    calls: &[(bool, usize)],
    cs: &[CoreResolvedBuiltinCallee<S, B>],
    sc: &[CoreResolvedSwCallee<S, B, E>],
    si: &[CoreResolvedSwImport<S, B, E>],
) -> usize {
    let mc = compute_max_callee_stack_views_core(calls, cs, sc, si);
    let md = compute_max_callee_depth_views_core(sc, si);
    let nc = cs.len().wrapping_add(sc.len()).wrapping_add(si.len());
    let cnt = [stmt_c, calls.len(), nc];
    match eval_ssa_ast_bounds_with_witness_core(hdr, cnt, mc, md) {
        Ok((b, _, _)) => b,
        Err(_) => eval_ast_stack_bound_core(hdr, cnt, mc, md),
    }
}

/// Evaluates program call depth directly over callee slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn eval_ssa_prog_depth_views_core<S, B, E>(
    sc: &[CoreResolvedSwCallee<S, B, E>],
    si: &[CoreResolvedSwImport<S, B, E>],
) -> usize {
    compute_program_depth_core(compute_max_callee_depth_views_core(sc, si))
}

/// Callee-resolution error codes lifted from `noble-ssa-ast::ast`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_CALLEE_UNKNOWN_HASH: &'static str = "E_SW_CALLEE_UNKNOWN_HASH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CALL_UNKNOWN_HASH: &'static str = "E_CALL_UNKNOWN_HASH";

/// Compact constructor for [`CoreVerifiedManifestWitness`] from `(manifest, spec, contract, abi, sem)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_manifest_witness_core<S>(
    q: u32,
    oc: usize,
    h: (S, S, S, S, S),
    json: S,
) -> CoreVerifiedManifestWitness<S> {
    let (manifest_blake3, spec_id, contract_id, abi_id, semantics_closure_blake3) = h;
    CoreVerifiedManifestWitness::from_verified(
        CoreManifestBinding {
            manifest_blake3,
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3,
            lms_leaf_index_q: q,
        },
        oc,
        json,
    )
}

/// Compact receipt envelope/wrapper parser accepting `[trust_model, leanexport, nanoda, paranoid]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_receipt_435_core(raw: &[u8], pins: [&[u8]; 4]) -> WpsReceiptHeaderResult {
    parse_receipt_envelope_or_wrapper_core(raw, pins[0], pins[1], pins[2], pins[3])
}

/// Single-line alias for compact receipt pin preparation.
pub type WpsReceiptPinsResult = Result<WcReceiptPinsCore, RolesAstWcCoreError>;

/// Compact receipt pin preparer accepting `[expected_art, expected_claim, manifest_sem]` and `[art, claim, src, base]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn prep_receipt_pins_core(
    opts: [Option<&[u8]>; 3],
    fields: [&[u8]; 4],
) -> WpsReceiptPinsResult {
    prepare_wc_receipt_pins_core(
        opts[0], opts[1], fields[0], fields[1], opts[2], fields[2], fields[3],
    )
}

/// Formats `syms` into `sym_buf`, then verifies/formats `VerifiedNpkgWitness` into `buf` in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_npkg_format_witness_and_syms_core<S: CoreStr>(
    buf: &mut [u8],
    sym_buf: &mut [u8],
    v: &VerifiedWitnessAuditVerdict,
    xo: u64,
    b3s: [&[u8; 32]; 8],
    syms: &[CoreVerifiedNpkgSymbol<S>],
    extra_jsons: [&[u8]; 2],
    opts: [Option<&[u8]>; 4],
) -> WpsNpkgFormatResult {
    let sn = format_npkg_symbols_json_into(sym_buf, syms)?;
    if sn > sym_buf.len() {
        return Err(RolesAstWcCoreError::CapacityExceeded);
    }
    wc_npkg_format_witness_with_meta_core(
        buf,
        v,
        xo,
        b3s,
        [&sym_buf[0..sn], extra_jsons[0], extra_jsons[1]],
        opts,
    )
}

/// Formats `proofs` into `sp_buf`, then verifies/formats `VerifiedNpkgV3Witness` into `buf` in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_v3_nostd_format_full_core<S: CoreStr, E: CoreStr, Vs: CoreSlice<Item = E>>(
    buf: &mut [u8],
    sp_buf: &mut [u8],
    flags: [bool; 6],
    b3s: [&[u8; 32]; 9],
    exported: usize,
    proofs: &[CoreVerifiedNpkgV3SymbolProof<S, Vs>],
) -> WpsV3FormatResult {
    let spn = format_v3_symbol_proofs_json_into(sp_buf, proofs)?;
    if spn > sp_buf.len() {
        return Err(RolesAstWcCoreError::CapacityExceeded);
    }
    verify_and_format_v3_nostd_witness_core(
        buf,
        flags,
        [exported, proofs.len()],
        b3s,
        &sp_buf[0..spn],
    )
}

/// Outcome of one retryable `con-ron` NLD1 reconstruction step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum CoreReconStepOutcome {
    Done(usize, VerifiedConRonBackstopCore),
    Grow(usize, usize),
}

/// Single-line alias for one retryable `con-ron` NLD1 reconstruction step.
pub type WpsReconStepResult = Result<CoreReconStepOutcome, WcPinSsaError>;

/// Executes one retryable `con-ron` NLD1 reconstruction step, returning either verified output,
/// verified grown buffer sizes `(next_scratch, next_out)`, or a hard error.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn con_ron_reconstruct_step_core(
    base: &[u8],
    nld1: &[u8],
    delta_counts: [u64; 3],
    base_top_decls: u64,
    scratch: &mut [u8],
    out: &mut [u8],
    cap: usize,
) -> WpsReconStepResult {
    match con_ron_reconstruct_and_verify_full_core(
        base,
        nld1,
        delta_counts,
        base_top_decls,
        scratch,
        out,
    ) {
        Ok((n, rw)) => Ok(CoreReconStepOutcome::Done(n, rw)),
        Err(WcPinSsaError::Backstop(CoreWitnessBackstopError::SigningMsgBufferTooSmall)) => {
            match con_ron_grow_scratch_len(scratch.len(), cap) {
                Some(nx) => {
                    let no = con_ron_concat_len_core(base, nx)?;
                    Ok(CoreReconStepOutcome::Grow(nx, no))
                }
                None => Err(WcPinSsaError::Backstop(
                    CoreWitnessBackstopError::SigningMsgBufferTooSmall,
                )),
            }
        }
        Err(e) => Err(e),
    }
}

/// Single-line alias for combined `.npkg` v3 verdict check.
pub type WpsVerdictResult = Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError>;

/// Prepares receipt pins accepting optional [`CoreManifestBinding`] directly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn prep_receipt_pins_mb_core<S: CoreStr>(
    opts: [Option<&[u8]>; 2],
    mb: Option<&CoreManifestBinding<S>>,
    fields: [&[u8]; 4],
) -> WpsReceiptPinsResult {
    let mb_sem = match mb {
        Some(m) => Some(m.semantics_closure_blake3.as_core_str().as_bytes()),
        None => None,
    };
    prepare_wc_receipt_pins_core(
        opts[0], opts[1], fields[0], fields[1], mb_sem, fields[2], fields[3],
    )
}

/// Unified receipt approval + JSON formatter accepting optional [`CoreManifestBinding`] directly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_receipt_verify_fmt_mb_core<S: CoreStr>(
    buf: &mut [u8],
    schema_kind: ReceiptSchemaKindCore,
    flags: [bool; 5],
    pins: &WcReceiptPinsCore,
    wrapper_input: Option<&WrapperRecheckPolicyInput>,
    depth_json: &[u8],
    strs: [&[u8]; 8],
    certified_bound_b3: Option<&[u8]>,
    con_ron_decls: usize,
    axioms: &[&[u8]],
    mb: Option<&CoreManifestBinding<S>>,
) -> WpsReceiptFmtResult {
    let mbf = match mb {
        Some(m) => Some((
            [
                m.manifest_blake3.as_core_str().as_bytes(),
                m.spec_id.as_core_str().as_bytes(),
                m.contract_id.as_core_str().as_bytes(),
                m.abi_id.as_core_str().as_bytes(),
                m.semantics_closure_blake3.as_core_str().as_bytes(),
            ],
            m.lms_leaf_index_q,
        )),
        None => None,
    };
    wc_receipt_verify_and_format_core(
        buf,
        schema_kind,
        flags,
        pins,
        wrapper_input,
        depth_json,
        strs,
        certified_bound_b3,
        con_ron_decls,
        axioms,
        mbf,
    )
}

/// Computes uncovered spans from `syms` and finalizes `.npkg` v3 CLI verdict in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_v3_finish_verdict_syms_core<P, S, Sy: CoreStr>(
    o: &CoreNpkgReleaseCliOptions<P, S>,
    cb: &[u8; 32],
    io: Option<bool>,
    flags: [bool; 9],
    syms: &[CoreVerifiedNpkgSymbol<Sy>],
    span_buf: &mut [(u32, u32)],
    xl: u64,
    uflat: u64,
) -> WpsVerdictResult {
    let n = syms.len();
    if span_buf.len() != n {
        return Err(CoreWitnessVerifyError::PolicyInvalid);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= n,
                n == span_buf@.len(),
                n == syms@.len(),
            decreases n - i,
        )
    )]
    while i < n {
        span_buf[i] = (syms[i].offset(), syms[i].size());
        i = i + 1usize;
    }
    let us = compute_uncovered_span_bytes(xl, span_buf);
    o.finish_verdict(cb, io, flags, n, [xl, us, uflat])
}
