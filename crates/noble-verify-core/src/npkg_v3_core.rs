#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX `.npkg` v3 Container, Mandatory Embedded `NLD1`
//! Proof-Table, Unconditional `NoStdLeanKernel` CIC Replay, Legacy Unreplayed Retirement,
//! and Production Dev-Key Firewall (`r[NPKGV3-WIRE-01]`, `r[NPKGV3-LOADER-01]`,
//! `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`, `r[RV64-NPKG-01]`).
//!
//! Structural & Cryptographic Invariants:
//! - `.npkg` v3 (`magic == b"NPKG\x03\x00\x00\x00"`, `version == 3`, 576 B header) makes
//!   unverified containers unrepresentable on the wire: `verification_depth == SPEC_VERIFIED`,
//!   `NPKG_FLAG_HAS_PROOF_TABLE`, and a Verus-verified 1-to-1 `(isa_slice, exported_symbol) -> NLD1`
//!   proof-table bijection (`NPTB\x01\x00\x00\x00`) are mandatory before any byte is mapped.
//! - Compromised-key resilience: even with a valid SP 800-208 LMS/HSS signature from the
//!   trusted signing key, [`verify_npkg_v3_and_replay_nld1`] UNCONDITIONALLY replays every
//!   embedded `NLD1` delta through `#![no_std]` [`NoStdLeanKernel`] against the consumer's
//!   [`BaseEnvCheckpoint`] and exact RX symbol slice bytes before minting [`NpkgV3SpecVerifiedView`].
//! - Production release firewall: compiled-in [`DEV_CI_LMS_PUBKEY_BLAKE3`] rejects dev/CI test
//!   LMS keys fail-closed (`E_RELEASE_DEV_KEY_FORBIDDEN`), and legacy v1/v2 unreplayed containers
//!   fail closed (`E_NPKG_LEGACY_UNREPLAYED_RETIRED` / `E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`).

use alloc::{
    borrow::{Cow, ToOwned},
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, read_u64_le,
    validate_dynamic_carrier_header_and_pt_loads, validate_isa_code_slice,
    validate_isa_entry_point, validate_pt_load_geometry, validate_pvh_physical_placement,
    validate_static_pvh_phdr_and_shdr, PtLoadEntry, TargetIsa, ELF64_PHENTSIZE, ELF_MAGIC, ET_DYN,
    ET_EXEC, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS,
};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatSliceEntry, NFAT_HEADER_BYTES, NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_header_geometry,
    validate_npkg_v3_proof_bijection, validate_npkg_v3_proof_table_zero_gaps,
    validate_npkg_v3_section_layout, NpkgV3CoreError, NpkgV3ProofEntryGeom,
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_MAX_V3_PROOF_ENTRIES, NPKG_PROOF_ALIGN_8,
    NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC,
    NPKG_V3_DEPTH_SPEC_VERIFIED, NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};

use crate::binary_delta_export::{decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES};
use crate::lean_kernel_nostd::{
    BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaCodeBinding, DeltaVerifyPolicy,
    KernelCheckLimits, E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED,
    E_DELTA_MEANING_CLOSURE_MISMATCH,
};
use crate::npkg_core::{
    NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NpkgFatSliceRecord,
    NpkgFlatSymbolEntry, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC, NPKG_FLAG_FAT_MULTI_ISA,
    NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_KNOWN_FLAGS_MASK, NPKG_MAGIC, NPKG_MAGIC_V2,
    NPKG_MAX_FILE_BYTES, NPKG_MAX_METADATA_BYTES, NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX, NPKG_VERSION, NPKG_VERSION_V2,
};
use noble_pcc_elf_core::wx_hotswap_core::{wx_seal_rx_after_verify, WxHotswapError, WxPageSlot};

use crate::option_b_dag::OptionBNoStdExprAst;
use crate::ports::NoStdLeanKernel;
use crate::pqc_lms::{
    ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature,
    LmsPublicKey, LmsSignature,
};

pub const NPKG_V3_HEADER_SIZE_USIZE: usize = NPKG_V3_HEADER_SIZE as usize;
pub const NPKG_V3_KNOWN_FLAGS_MASK: u32 = NPKG_KNOWN_FLAGS_MASK | NPKG_FLAG_HAS_PROOF_TABLE;
pub const NPKG_V3_EXT_HEADER_DIGEST_DOMAIN: &str = "noble-npkg-v3-ext-hdr/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V3: &str = "noble-lms-npkg/v3";
pub const NPKG_V3_TARGET_ROOT_MAX: usize = 64;

/// Exact BLAKE3-256 of the deterministic dev/CI `LMS_SHAKE_M32_H5` 56-byte public key
/// (`TestLmsSigner::dev_ci_default()`, `pins/dev-ci-lms-pubkey.json`).
/// Rejected fail-closed in production release profiles (`E_RELEASE_DEV_KEY_FORBIDDEN`).
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7,
    0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52,
    0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];

pub const DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &str =
    "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8";

pub const E_NPKG_V3_MISSING_EMBEDDED_NLD1: &str = "E_NPKG_V3_MISSING_EMBEDDED_NLD1";
pub const E_NPKG_V3_UNVERIFIED_FORBIDDEN: &str = "E_NPKG_V3_UNVERIFIED_FORBIDDEN";
pub const E_NPKG_LEGACY_UNREPLAYED_RETIRED: &str = "E_NPKG_LEGACY_UNREPLAYED_RETIRED";
pub const E_NPKG_V3_PROOF_TAMPERED: &str = "E_NPKG_V3_PROOF_TAMPERED";
pub const E_NPKG_V3_ARTIFACT_BINDING_MISMATCH: &str = "E_NPKG_V3_ARTIFACT_BINDING_MISMATCH";
pub const E_NPKG_V3_SPEC_ID_MISMATCH: &str = "E_NPKG_V3_SPEC_ID_MISMATCH";
pub const E_NPKG_V3_REPLAY_FAILED: &str = "E_NPKG_V3_REPLAY_FAILED";
pub const E_NPKG_V3_UNBOUND_STATEMENT: &str = "E_NPKG_V3_UNBOUND_STATEMENT";
/// Admission refused: no consumer-owned [`DeltaCodeBinding`] for some exported symbol.
pub const E_NPKG_V3_BINDING_REQUIRED: &str = "E_NPKG_V3_BINDING_REQUIRED";
/// The code def is missing, mis-shaped, or does not decode to the symbol's exact RX bytes.
pub const E_NPKG_V3_CODE_BINDING_MISMATCH: &str = "E_NPKG_V3_CODE_BINDING_MISMATCH";
/// The replayed theorem's statement never mentions the symbol's code def.
pub const E_NPKG_V3_CODE_NOT_REFERENCED: &str = "E_NPKG_V3_CODE_NOT_REFERENCED";
/// A definition the statement relies on differs from the consumer's pinned meaning closure.
pub const E_NPKG_V3_MEANING_CLOSURE_MISMATCH: &str = "E_NPKG_V3_MEANING_CLOSURE_MISMATCH";
/// Admission refused: keyless mode with neither an exec-text nor an artifact pin.
pub const E_NPKG_V3_UNAUTHENTICATED: &str = "E_NPKG_V3_UNAUTHENTICATED";
pub const E_NPKG_V3_LMS_SIGNATURE_INVALID: &str = "E_NPKG_V3_LMS_SIGNATURE_INVALID";
/// No exported symbol is code for the architecture the host would execute (audit finding F5).
pub const E_NPKG_V3_EXEC_ARCH_ABSENT: &str = "E_NPKG_V3_EXEC_ARCH_ABSENT";
pub const E_NPKG_V3_STRUCTURAL_INVALID: &str = "E_NPKG_V3_STRUCTURAL_INVALID";
pub const E_RELEASE_DEV_KEY_FORBIDDEN: &str = "E_RELEASE_DEV_KEY_FORBIDDEN";
pub const E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: &str =
    "E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT";

/// Closed error classification for `.npkg` v3 verification, replay, and release key policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgV3ErrorKind {
    LegacyUnreplayedRetired,
    MissingEmbeddedNld1,
    UnverifiedForbidden,
    ProofTampered,
    ArtifactBindingMismatch,
    SpecIdMismatch,
    ReplayFailed,
    UnboundStatement,
    BindingRequired,
    CodeBindingMismatch,
    CodeNotReferenced,
    MeaningClosureMismatch,
    Unauthenticated,
    LmsSignatureInvalid,
    DevKeyForbidden,
    UnreplayedForbiddenByDefault,
    StructuralInvalid,
    ExecArchAbsent,
}

impl NpkgV3ErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED,
            Self::MissingEmbeddedNld1 => E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            Self::UnverifiedForbidden => E_NPKG_V3_UNVERIFIED_FORBIDDEN,
            Self::ProofTampered => E_NPKG_V3_PROOF_TAMPERED,
            Self::ArtifactBindingMismatch => E_NPKG_V3_ARTIFACT_BINDING_MISMATCH,
            Self::SpecIdMismatch => E_NPKG_V3_SPEC_ID_MISMATCH,
            Self::ReplayFailed => E_NPKG_V3_REPLAY_FAILED,
            Self::UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT,
            Self::BindingRequired => E_NPKG_V3_BINDING_REQUIRED,
            Self::CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH,
            Self::CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED,
            Self::MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
            Self::Unauthenticated => E_NPKG_V3_UNAUTHENTICATED,
            Self::LmsSignatureInvalid => E_NPKG_V3_LMS_SIGNATURE_INVALID,
            Self::DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN,
            Self::UnreplayedForbiddenByDefault => E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
            Self::StructuralInvalid => E_NPKG_V3_STRUCTURAL_INVALID,
            Self::ExecArchAbsent => E_NPKG_V3_EXEC_ARCH_ABSENT,
        }
    }
}

/// Structured fail-closed error returned by `.npkg` v3 verification & replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3Error {
    pub kind: NpkgV3ErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl NpkgV3Error {
    pub fn new(kind: NpkgV3ErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for NpkgV3Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NpkgV3Error {}

/// Closed release key custody policy (replaces raw booleans).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseKeyCustodyProfile {
    /// Production release profile: rejects [`DEV_CI_LMS_PUBKEY_BLAKE3`] fail-closed
    /// (`E_RELEASE_DEV_KEY_FORBIDDEN`).
    ProductionRelease,
    /// Explicit non-production test/dev mode (never admissible for production release bundles).
    DevTestOnly,
}

/// Closed admission policy enforcing default `spec_verified` replay (`r[RELDEF-DEFAULT-01]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseAdmissionMode {
    /// Default strict policy: requires live `#![no_std]` `NoStdLeanKernel` `NLD1` replay.
    RequireSpecVerifiedReplay,
    /// Explicit non-default opt-in (`--allow-unreplayed-auth-only`); records `admitted = false`.
    AllowUnreplayedAuthOnly,
}

/// Checks whether a 56-byte raw SP 800-208 LMS public key matches the forbidden dev/CI test key.
pub fn is_dev_ci_lms_pubkey_bytes(pubkey_bytes_56: &[u8]) -> bool {
    let digest = *blake3::hash(pubkey_bytes_56).as_bytes();
    ct_root_eq(&digest, &DEV_CI_LMS_PUBKEY_BLAKE3)
}

/// Checks whether an [`LmsPublicKey`] matches the forbidden dev/CI test key.
pub fn is_dev_ci_lms_pubkey(pubkey: &LmsPublicKey) -> bool {
    is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes())
}

/// Checks whether an [`HssPublicKey`] root matches the forbidden dev/CI test key.
pub fn is_dev_ci_hss_pubkey(pubkey: &HssPublicKey) -> bool {
    is_dev_ci_lms_pubkey(pubkey.top_pk())
}

/// Enforces the production dev-key firewall (`E_RELEASE_DEV_KEY_FORBIDDEN`).
pub fn enforce_release_lms_key_custody(
    pubkey: &LmsPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> Result<(), NpkgV3Error> {
    match profile {
        ReleaseKeyCustodyProfile::ProductionRelease => {
            if is_dev_ci_lms_pubkey(pubkey) {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::DevKeyForbidden,
                    "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in production release profiles; use an air-gapped SP 800-208 H10xH10 root or keyless noble-pinned-spec-manifest/v2 pins",
                ));
            }
            Ok(())
        }
        ReleaseKeyCustodyProfile::DevTestOnly => Ok(()),
    }
}

/// Enforces the production dev-key firewall for 2-level HSS root public keys.
pub fn enforce_release_hss_key_custody(
    pubkey: &HssPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> Result<(), NpkgV3Error> {
    enforce_release_lms_key_custody(pubkey.top_pk(), profile)
}

/// Rejects legacy unreplayed `.npkg` v1 / v2 containers in production v3 admission paths
/// (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`).
pub fn reject_legacy_v1_v2_container(npkg_bytes: &[u8]) -> Result<(), NpkgV3Error> {
    if npkg_bytes.len() >= 12 {
        let magic = &npkg_bytes[0..8];
        let version = read_u32_le(npkg_bytes, 8).unwrap_or(0);
        if (magic == NPKG_MAGIC && version == NPKG_VERSION)
            || (magic == NPKG_MAGIC_V2 && version == NPKG_VERSION_V2)
        {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::LegacyUnreplayedRetired,
                format!(
                    "legacy .npkg v{version} unreplayed container is retired in production v3 loaders; re-package as .npkg v3 with embedded per-symbol NLD1 proofs"
                ),
            ));
        }
    }
    Ok(())
}

/// Enforces that default release admission rejects unreplayed authentication unless
/// [`ReleaseAdmissionMode::AllowUnreplayedAuthOnly`] was explicitly selected.
pub fn enforce_default_spec_verified_mode(
    mode: ReleaseAdmissionMode,
) -> Result<(), NpkgV3Error> {
    match mode {
        ReleaseAdmissionMode::RequireSpecVerifiedReplay => Err(NpkgV3Error::new(
            NpkgV3ErrorKind::UnreplayedForbiddenByDefault,
            "unreplayed authentication is forbidden by default; supply embedded .npkg v3 / sidecar NLD1 proofs for spec_verified replay or explicitly pass --allow-unreplayed-auth-only (admitted=false)",
        )),
        ReleaseAdmissionMode::AllowUnreplayedAuthOnly => Ok(()),
    }
}

/// Computes the domain-separated BLAKE3-256 digest of the 64-byte `.npkg` v3 extension header.
pub fn compute_v3_ext_header_blake3(ext_hdr_64: &[u8; 64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(NPKG_V3_EXT_HEADER_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(ext_hdr_64);
    *h.finalize().as_bytes()
}

/// All 14 fields cryptographically bound by the `"noble-lms-npkg/v3"` signing message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV3 {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub proof_table_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub version: u32,
    pub verification_depth: u32,
}

/// Computes the canonical domain-separated `"noble-lms-npkg/v3"` signing message
/// (fixed 358 bytes, strictly `<= LMS_MAX_MSG_BYTES`) binding ALL 14 fields with ZERO `..` wildcards.
pub fn canonical_npkg_lms_signing_message_v3(inputs: &NpkgLmsSigningInputsV3) -> Vec<u8> {
    let NpkgLmsSigningInputsV3 {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        approval_blake3,
        proof_table_blake3,
        layout,
        elf_kind,
        version,
        verification_depth,
    } = *inputs;

    let mut msg = Vec::with_capacity(360);
    msg.extend_from_slice(NPKG_LMS_SIGNING_DOMAIN_V3.as_bytes());
    msg.push(0u8);
    for digest in [
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        approval_blake3,
        proof_table_blake3,
    ] {
        msg.extend_from_slice(&digest);
        msg.push(0u8);
    }
    msg.push(layout.wire_byte());
    msg.push(elf_kind.wire_byte());
    msg.extend_from_slice(&version.to_le_bytes());
    msg.extend_from_slice(&verification_depth.to_le_bytes());
    msg
}

/// Closed publisher-identity / pin authentication policy for `.npkg` v3.
///
/// NOTE: Even when LMS/HSS verifies, CIC proof replay via `NoStdLeanKernel` ALWAYS runs
/// unconditionally on every embedded `NLD1` proof delta!
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgV3Auth<'a> {
    /// Keyless zero-trust mode: relies solely on unconditional `NoStdLeanKernel` CIC replay
    /// plus optional caller-pinned `spec_id` / `exec_text_blake3` / `artifact_blake3`.
    ProofReplayWithOptionalPins {
        expected_spec_id: Option<[u8; 32]>,
        expected_exec_text_blake3: Option<[u8; 32]>,
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    /// Publisher identity via SP 800-208 1-level LMS (`"noble-lms-npkg/v3"`) + dev-key custody
    /// firewall + UNCONDITIONAL embedded `NLD1` CIC replay.
    PinnedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    /// Publisher identity via SP 800-208 1-level LMS signature embedded inside the container's
    /// `approval` section (`approval_blake3 = blake3("")` to avoid circular hashing) + dev-key
    /// custody firewall + UNCONDITIONAL embedded `NLD1` CIC replay.
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    /// Publisher identity via SP 800-208 2-level HSS (`"noble-lms-npkg/v3"`) + dev-key custody
    /// firewall + UNCONDITIONAL embedded `NLD1` CIC replay.
    PinnedHssSignatureV3 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
        custody: ReleaseKeyCustodyProfile,
    },
}

/// Verified `.npkg` v3 proof-table entry bound 1-to-1 to `symtab[symbol_index]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ProofEntry<'a> {
    symbol_index: usize,
    symbol_name: String,
    isa_profile: NpkgCoreIsaProfile,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    nld1_blake3: [u8; 32],
    stack_bound_bytes: u32,
    verification_depth: u32,
    target_root: String,
    nld1_slice: &'a [u8],
    rx_bytes: &'a [u8],
}

impl<'a> NpkgV3ProofEntry<'a> {
    /// Exact RX bytes of this symbol (already checked against `artifact_blake3`); the replayed
    /// theorem must be about exactly these bytes ([`DeltaCodeBinding`]).
    pub const fn rx_bytes(&self) -> &'a [u8] { self.rx_bytes }
    pub const fn symbol_index(&self) -> usize { self.symbol_index }
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile { self.isa_profile }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn nld1_blake3(&self) -> &[u8; 32] { &self.nld1_blake3 }
    pub const fn stack_bound_bytes(&self) -> u32 { self.stack_bound_bytes }
    pub const fn verification_depth(&self) -> u32 { self.verification_depth }
    pub fn target_root(&self) -> &str { &self.target_root }
    pub const fn nld1_slice(&self) -> &'a [u8] { self.nld1_slice }
}

/// Structurally verified `.npkg` v3 view (Verus-verified header, sections, zero gaps,
/// 1-to-1 `(isa_slice, symbol) -> NLD1` bijection, and per-symbol RX slice BLAKE3 parity).
///
/// NOTE: Structural verification alone does NOT admit executable code — callers MUST run
/// [`verify_npkg_v3_and_replay_nld1`] to replay every embedded `NLD1` proof via `NoStdLeanKernel`
/// before calling `mprotect(PROT_READ | PROT_EXEC)`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3StructuralView<'a> {
    layout: NpkgFatLayoutMode,
    version: u32,
    flags: u32,
    elf_kind: NpkgElfKind,
    verification_depth: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    header_blake3: [u8; 32],
    symtab_blake3: [u8; 32],
    metadata_blake3: [u8; 32],
    payload_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    witness_blake3: [u8; 32],
    approval_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    exec_text_off: u64,
    exec_text_len: u64,
    payload_off: u64,
    payload_len: u64,
    proof_table_off: u64,
    proof_table_len: u64,
    total_file_len: u64,
    symtab_slice: &'a [u8],
    metadata_slice: &'a [u8],
    payload_slice: &'a [u8],
    exec_text_slice: &'a [u8],
    witness_slice: &'a [u8],
    approval_slice: &'a [u8],
    proof_table_slice: &'a [u8],
    symbols: Vec<NpkgFlatSymbolEntry>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>,
    proof_entries: Vec<NpkgV3ProofEntry<'a>>,
}

impl<'a> NpkgV3StructuralView<'a> {
    pub const fn layout(&self) -> NpkgFatLayoutMode { self.layout }
    pub const fn is_fat_multi_isa(&self) -> bool { matches!(self.layout, NpkgFatLayoutMode::FatMultiIsa) }
    pub const fn version(&self) -> u32 { self.version }
    pub const fn flags(&self) -> u32 { self.flags }
    pub const fn elf_kind(&self) -> NpkgElfKind { self.elf_kind }
    pub const fn verification_depth(&self) -> u32 { self.verification_depth }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn header_blake3(&self) -> &[u8; 32] { &self.header_blake3 }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] { &self.exec_text_blake3 }
    pub const fn proof_table_blake3(&self) -> &[u8; 32] { &self.proof_table_blake3 }
    pub const fn exec_text_off(&self) -> u64 { self.exec_text_off }
    pub const fn exec_text_len(&self) -> u64 { self.exec_text_len }
    pub const fn payload_off(&self) -> u64 { self.payload_off }
    pub const fn payload_len(&self) -> u64 { self.payload_len }
    pub const fn proof_table_off(&self) -> u64 { self.proof_table_off }
    pub const fn proof_table_len(&self) -> u64 { self.proof_table_len }
    pub const fn total_file_len(&self) -> u64 { self.total_file_len }
    pub const fn symtab_slice(&self) -> &'a [u8] { self.symtab_slice }
    pub const fn metadata_slice(&self) -> &'a [u8] { self.metadata_slice }
    pub const fn payload_slice(&self) -> &'a [u8] { self.payload_slice }
    pub const fn exec_text_slice(&self) -> &'a [u8] { self.exec_text_slice }
    pub const fn witness_slice(&self) -> &'a [u8] { self.witness_slice }
    pub const fn approval_slice(&self) -> &'a [u8] { self.approval_slice }
    pub const fn proof_table_slice(&self) -> &'a [u8] { self.proof_table_slice }
    pub fn symbols(&self) -> &[NpkgFlatSymbolEntry] { &self.symbols }
    pub fn fat_slices(&self) -> &[NpkgFatSliceRecord<'a>] { &self.fat_slices }
    pub fn proof_entries(&self) -> &[NpkgV3ProofEntry<'a>] { &self.proof_entries }

    pub fn lms_signing_inputs_v3(&self) -> NpkgLmsSigningInputsV3 {
        NpkgLmsSigningInputsV3 {
            spec_id: self.spec_id,
            contract_id: self.contract_id,
            abi_id: self.abi_id,
            artifact_blake3: self.artifact_blake3,
            exec_text_blake3: self.exec_text_blake3,
            metadata_blake3: self.metadata_blake3,
            symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3,
            approval_blake3: self.approval_blake3,
            proof_table_blake3: self.proof_table_blake3,
            layout: self.layout,
            elf_kind: self.elf_kind,
            version: self.version,
            verification_depth: self.verification_depth,
        }
    }

    pub fn canonical_lms_signing_message_v3(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message_v3(&self.lms_signing_inputs_v3())
    }

    /// Canonical v3 signing message for signatures embedded inside the container's `approval`
    /// section (sets `approval_blake3 = blake3(b"")`, matching the unsigned container message).
    pub fn canonical_embedded_lms_signing_message_v3(&self) -> Vec<u8> {
        let mut inputs = self.lms_signing_inputs_v3();
        inputs.approval_blake3 = *blake3::hash(b"").as_bytes();
        canonical_npkg_lms_signing_message_v3(&inputs)
    }
}

/// Machine architecture whose code a host maps executable (audit finding F5).
///
/// A fat `.npkg` v3 keeps every ISA's code side by side in one `exec_text`. A host may only make
/// its own architecture's code executable; see [`NpkgV3StructuralView::exec_image_for_arch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgExecArch {
    X86_64,
    Aarch64,
    Riscv64,
}

impl NpkgExecArch {
    /// The architecture this build executes, or `None` on targets with no native `.npkg` code
    /// (`wasm32`, 32-bit hosts).
    pub const fn native() -> Option<Self> {
        if cfg!(target_arch = "x86_64") {
            Some(Self::X86_64)
        } else if cfg!(target_arch = "aarch64") {
            Some(Self::Aarch64)
        } else if cfg!(target_arch = "riscv64") {
            Some(Self::Riscv64)
        } else {
            None
        }
    }

    /// Architecture of an ISA profile; `None` for `wasm32`, which is never mapped natively.
    pub const fn of_profile(profile: NpkgCoreIsaProfile) -> Option<Self> {
        match profile {
            NpkgCoreIsaProfile::X86_64Avx512Vl
            | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Baseline => Some(Self::X86_64),
            NpkgCoreIsaProfile::Aarch64Neon => Some(Self::Aarch64),
            NpkgCoreIsaProfile::Riscv64 => Some(Self::Riscv64),
            NpkgCoreIsaProfile::Wasm32 => None,
        }
    }

    /// Fill byte that traps when executed: `int3` on x86-64. An all-zero 32-bit word is
    /// permanently undefined (`udf #0`) on AArch64 and an illegal instruction on RISC-V.
    pub const fn trap_fill_byte(self) -> u8 {
        match self {
            Self::X86_64 => 0xCC,
            Self::Aarch64 | Self::Riscv64 => 0x00,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
        }
    }
}

impl<'a> NpkgV3StructuralView<'a> {
    /// The bytes to map executable on a host of `arch` (audit finding F5).
    ///
    /// When every exported symbol is `arch` code, this is `exec_text` unchanged. Otherwise only
    /// the byte ranges of `arch`'s symbols are kept, at their original offsets, and every other
    /// byte (other architectures' code and all padding) becomes `arch`'s trap fill: symbol
    /// offsets stay valid and no other architecture's bytes become executable.
    /// [`E_NPKG_V3_EXEC_ARCH_ABSENT`] when no exported symbol is `arch` code.
    pub fn exec_image_for_arch(&self, arch: NpkgExecArch) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        let mut has_arch = false;
        let mut all_arch = true;
        for sym in &self.symbols {
            if NpkgExecArch::of_profile(resolve_symbol_isa_profile(sym.isa())?) == Some(arch) {
                has_arch = true;
            } else {
                all_arch = false;
            }
        }
        if !has_arch {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ExecArchAbsent,
                format!("no exported symbol in this .npkg v3 is `{}` code", arch.as_str()),
            ));
        }
        if all_arch {
            return Ok(Cow::Borrowed(self.exec_text_slice));
        }
        let mut image = vec![arch.trap_fill_byte(); self.exec_text_slice.len()];
        for sym in &self.symbols {
            if NpkgExecArch::of_profile(resolve_symbol_isa_profile(sym.isa())?) != Some(arch) {
                continue;
            }
            let start = usize::try_from(sym.exec_offset()).map_err(|_| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym offset overflow")
            })?;
            let len = usize::try_from(sym.size_bytes()).map_err(|_| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym size overflow")
            })?;
            let end = start.checked_add(len).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym end overflow")
            })?;
            let src = self.exec_text_slice.get(start..end).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym RX bytes OOB")
            })?;
            let dst = image.get_mut(start..end).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym RX bytes OOB")
            })?;
            dst.copy_from_slice(src);
        }
        Ok(Cow::Owned(image))
    }

    /// [`Self::exec_image_for_arch`] for the architecture this build executes
    /// ([`NpkgExecArch::native`]); fails closed with [`E_NPKG_V3_EXEC_ARCH_ABSENT`] on targets
    /// that have no native `.npkg` code.
    pub fn native_exec_image(&self) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        let arch = NpkgExecArch::native().ok_or_else(|| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::ExecArchAbsent,
                "this build target has no native .npkg v3 code architecture",
            )
        })?;
        self.exec_image_for_arch(arch)
    }
}

/// Consumer-supplied policy for unconditional `#![no_std]` `NoStdLeanKernel` replay of `.npkg` v3.
#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    /// Pre-verified `#![no_std]` Lean 4.35 base environment checkpoint.
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    /// Optional consumer-pinned expected `spec_id` per `(isa, symbol_name)`.
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    /// Optional consumer-owned expected theorem statement AST per `(isa, symbol_name)`.
    pub expected_statements: Option<&'a BTreeMap<(String, String), OptionBNoStdExprAst>>,
    /// Consumer-owned code and meaning binding per `(isa, symbol_name)` (audit findings C1/C2).
    ///
    /// Without it a replay can only show that the package's own definitions prove a statement
    /// with the expected shape; nothing ties that statement to the expected meaning or to the
    /// symbol's bytes. Admission ([`verify_npkg_v3_and_admit`]) requires it for every symbol.
    pub symbol_bindings: Option<&'a BTreeMap<(String, String), DeltaCodeBinding>>,
    /// Explicit CIC kernel resource budgets applied per symbol.
    pub limits: KernelCheckLimits,
}

/// Consumer policy for `.npkg` v3 ADMISSION (audit findings C1/C2, enforced at compile time).
///
/// Unlike [`NpkgV3ReplayPolicy`], the statements and the code bindings are required fields, so
/// code that tries to admit a package without them does not compile:
///
/// ```compile_fail,E0063
/// # use noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy;
/// # fn f(c: &noble_verify_core::BaseEnvCheckpoint,
/// #      s: &std::collections::BTreeMap<(String, String), noble_verify_core::OptionBNoStdExprAst>) {
/// // No `symbol_bindings`: E0063 (missing field).
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: c,
///     expected_symbol_spec_ids: None,
///     expected_statements: s,
///     limits: noble_verify_core::KernelCheckLimits::default_nostd(),
/// };
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy;
/// # fn f(c: &noble_verify_core::BaseEnvCheckpoint,
/// #      s: &std::collections::BTreeMap<(String, String), noble_verify_core::OptionBNoStdExprAst>) {
/// // `None` is not a binding map: E0308 (mismatched types).
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: c,
///     expected_symbol_spec_ids: None,
///     expected_statements: s,
///     symbol_bindings: None,
///     limits: noble_verify_core::KernelCheckLimits::default_nostd(),
/// };
/// # }
/// ```
///
/// A map that misses a symbol still fails at replay time with [`E_NPKG_V3_BINDING_REQUIRED`]
/// or a statement error, because the symbols are only known once the package is parsed.
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    /// Pre-verified `#![no_std]` Lean 4.35 base environment checkpoint.
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    /// Optional consumer-pinned expected `spec_id` per `(isa, symbol_name)`.
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    /// Consumer-owned expected theorem statement per `(isa, symbol_name)`; must cover every symbol.
    pub expected_statements: &'a BTreeMap<(String, String), OptionBNoStdExprAst>,
    /// Consumer-owned code and meaning binding per `(isa, symbol_name)`; must cover every symbol.
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    /// Explicit CIC kernel resource budgets applied per symbol.
    pub limits: KernelCheckLimits,
}

impl<'a> NpkgV3AdmissionPolicy<'a> {
    /// The replay policy admission runs: the same checkpoint, pins and limits, with statements
    /// and code bindings always present.
    pub const fn replay_policy(&self) -> NpkgV3ReplayPolicy<'a> {
        let Self {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements,
            symbol_bindings,
            limits,
        } = *self;
        NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements: Some(expected_statements),
            symbol_bindings: Some(symbol_bindings),
            limits,
        }
    }
}

/// Sealed per-symbol `NoStdLeanKernel` replay receipt inside [`NpkgV3SpecVerifiedView`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ReplayedSymbolReceipt {
    symbol_name: String,
    isa_profile: NpkgCoreIsaProfile,
    target_root: String,
    spec_id: [u8; 32],
    artifact_blake3: [u8; 32],
    nld1_blake3: [u8; 32],
    kernel_report: BinaryDeltaKernelReport,
}

impl NpkgV3ReplayedSymbolReceipt {
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile { self.isa_profile }
    pub fn target_root(&self) -> &str { &self.target_root }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn nld1_blake3(&self) -> &[u8; 32] { &self.nld1_blake3 }
    pub const fn kernel_report(&self) -> &BinaryDeltaKernelReport { &self.kernel_report }
}

/// Sealed, private-constructor `.npkg` v3 replay witness minted SOLELY by
/// [`verify_npkg_v3_and_replay_nld1`] AFTER:
/// 1. Verus-verified `.npkg` v3 header, section disjointness, zero gaps, RX padding-only gap
///    coverage, ELF64 W^X/`e_machine` validation, and 1-to-1 proof bijection;
/// 2. Publisher authentication (keyless pin or LMS/HSS with production dev-key firewall); AND
/// 3. UNCONDITIONAL `#![no_std]` `NoStdLeanKernel` CIC replay of 100% of embedded `NLD1` proof deltas.
///
/// Binding Invariant (`P0-1`, audit C1/C2/H1):
/// - `statement_bound()`: the consumer supplied `expected_statements` for 100% of exported
///   symbols and every replayed theorem matched its consumer-owned AST.
/// - `code_bound()`: the consumer supplied a [`DeltaCodeBinding`] for 100% of exported symbols,
///   every theorem mentions a code def whose value is exactly that symbol's RX bytes, and every
///   delta definition the statement reaches matches the consumer's pinned meaning closure.
/// - `spec_verified()` = `statement_bound() && code_bound()`.
/// - `authenticated()`: LMS/HSS verified, or keyless mode with an exec-text or artifact pin.
/// - `admitted()` = `spec_verified() && authenticated()`.
///
/// Single-kernel in-process `NoStdLeanKernel` replay NEVER sets `independent_kernel_verified() == true`.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3SpecVerifiedView<'a> {
    structure: NpkgV3StructuralView<'a>,
    auth_verdict: NpkgAuthVerdict,
    replayed_symbols: Vec<NpkgV3ReplayedSymbolReceipt>,
    statement_bound: bool,
    code_bound: bool,
}

impl<'a> NpkgV3SpecVerifiedView<'a> {
    pub const fn structure(&self) -> &NpkgV3StructuralView<'a> { &self.structure }
    pub const fn auth_verdict(&self) -> &NpkgAuthVerdict { &self.auth_verdict }
    pub fn replayed_symbols(&self) -> &[NpkgV3ReplayedSymbolReceipt] { &self.replayed_symbols }
    pub const fn statement_bound(&self) -> bool { self.statement_bound }
    pub const fn code_bound(&self) -> bool { self.code_bound }
    pub const fn authenticated(&self) -> bool {
        match self.auth_verdict {
            NpkgAuthVerdict::Unauthenticated => false,
            NpkgAuthVerdict::KeylessBlake3Pin
            | NpkgAuthVerdict::LmsVerified(_)
            | NpkgAuthVerdict::HssVerified(_) => true,
        }
    }
    pub const fn spec_verified(&self) -> bool { self.statement_bound && self.code_bound }
    pub const fn admitted(&self) -> bool { self.spec_verified() && self.authenticated() }
    pub const fn live_replayed(&self) -> bool { true }
    pub const fn independent_kernel_verified(&self) -> bool { false }
    pub fn replayed_symbol_count(&self) -> usize { self.replayed_symbols.len() }
}

fn read_arr_8(bytes: &[u8], off: usize) -> Result<[u8; 8], NpkgV3Error> {
    let end = off.checked_add(8).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "header offset overflow")
    })?;
    let s = bytes.get(off..end).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated .npkg v3 header")
    })?;
    let mut out = [0u8; 8];
    out.copy_from_slice(s);
    Ok(out)
}

fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], NpkgV3Error> {
    let end = off.checked_add(32).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "header offset overflow")
    })?;
    let s = bytes.get(off..end).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated .npkg v3 header")
    })?;
    let mut out = [0u8; 32];
    out.copy_from_slice(s);
    Ok(out)
}

fn read_arr_64(bytes: &[u8], off: usize) -> Result<[u8; 64], NpkgV3Error> {
    let end = off.checked_add(64).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "header offset overflow")
    })?;
    let s = bytes.get(off..end).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated .npkg v3 ext header")
    })?;
    let mut out = [0u8; 64];
    out.copy_from_slice(s);
    Ok(out)
}

fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, NpkgV3Error> {
    read_u32_le(bytes, off).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated .npkg v3 header u32")
    })
}

fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, NpkgV3Error> {
    read_u64_le(bytes, off).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated .npkg v3 header u64")
    })
}

fn checked_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], NpkgV3Error> {
    if len == 0 {
        if off != 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("empty section `{name}` has non-zero offset {off}"),
            ));
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} offset overflow"))
    })?;
    let sz = usize::try_from(len).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} len overflow"))
    })?;
    let end = start.checked_add(sz).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} span overflow"))
    })?;
    bytes.get(start..end).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} out of bounds"))
    })
}

fn decode_nul_padded(slice: &[u8], field: &'static str) -> Result<String, NpkgV3Error> {
    let first_nul = slice.iter().position(|&b| b == 0).ok_or_else(|| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("{field} missing NUL terminator"),
        )
    })?;
    if first_nul == 0 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("{field} is empty"),
        ));
    }
    if slice[first_nul..].iter().any(|&b| b != 0) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("{field} has non-zero bytes after NUL"),
        ));
    }
    core::str::from_utf8(&slice[0..first_nul])
        .map(ToOwned::to_owned)
        .map_err(|e| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("{field} invalid UTF-8: {e}"),
            )
        })
}

fn map_v3_core_err(err: NpkgV3CoreError, context: &'static str) -> NpkgV3Error {
    let kind = match err {
        NpkgV3CoreError::UnverifiedDepthForbidden => NpkgV3ErrorKind::UnverifiedForbidden,
        NpkgV3CoreError::MissingProofTableFlag
        | NpkgV3CoreError::MissingEmbeddedNld1
        | NpkgV3CoreError::ProofCountMismatch
        | NpkgV3CoreError::EmptyNld1Blob => NpkgV3ErrorKind::MissingEmbeddedNld1,
        NpkgV3CoreError::ProofPaddingTamper => NpkgV3ErrorKind::ProofTampered,
        NpkgV3CoreError::BadVersion
        | NpkgV3CoreError::BadProofEntrySize
        | NpkgV3CoreError::ProofTableUnaligned
        | NpkgV3CoreError::ProofTableOverflow
        | NpkgV3CoreError::ProofTableExceedsFile
        | NpkgV3CoreError::ProofTableOverlap
        | NpkgV3CoreError::SectionGeometryInvalid
        | NpkgV3CoreError::TruncatedProofTableHeader
        | NpkgV3CoreError::BadProofTableMagic
        | NpkgV3CoreError::NonZeroProofTableReserved
        | NpkgV3CoreError::ProofDirectoryExceedsSection
        | NpkgV3CoreError::ProofEntryCountExceedsMax
        | NpkgV3CoreError::Nld1BlobUnaligned
        | NpkgV3CoreError::Nld1BlobOverflow
        | NpkgV3CoreError::Nld1BlobExceedsSection
        | NpkgV3CoreError::Nld1BlobOverlapOrUnsorted
        | NpkgV3CoreError::ProofStackBoundMismatch
        | NpkgV3CoreError::ProofIsaWireIdMismatch
        | NpkgV3CoreError::Riscv64SliceInvalid
        | NpkgV3CoreError::Riscv64CodeMisaligned => NpkgV3ErrorKind::StructuralInvalid,
    };
    NpkgV3Error::new(kind, format!("{context} ({err:?})"))
}

fn verify_v3_zero_gaps(
    buf: &[u8],
    regions: &mut [(usize, usize, &'static str)],
) -> Result<(), NpkgV3Error> {
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let mut cursor: usize = 0;
    let mut prev_name: &'static str = "start";
    for &(start, end, name) in regions.iter() {
        if start < cursor {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("regions `{prev_name}` and `{name}` overlap"),
            ));
        }
        for (rel, &b) in buf[cursor..start].iter().enumerate() {
            if b != 0 {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ProofTampered,
                    format!(
                        "non-zero padding byte 0x{b:02x} at offset {}",
                        cursor.saturating_add(rel)
                    ),
                ));
            }
        }
        cursor = end;
        prev_name = name;
    }
    for (rel, &b) in buf[cursor..].iter().enumerate() {
        if b != 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ProofTampered,
                format!(
                    "non-zero trailing padding byte 0x{b:02x} at offset {}",
                    cursor.saturating_add(rel)
                ),
            ));
        }
    }
    Ok(())
}

fn resolve_symbol_isa_profile(raw_isa: &str) -> Result<NpkgCoreIsaProfile, NpkgV3Error> {
    if let Some(exact) = NpkgCoreIsaProfile::parse_strict(raw_isa) {
        return Ok(exact);
    }
    if raw_isa == "x86_64" || raw_isa.starts_with("x86_64+") {
        if raw_isa.contains("avx512") {
            return Ok(NpkgCoreIsaProfile::X86_64Avx512Vl);
        }
        if raw_isa.contains("avx2") {
            return Ok(NpkgCoreIsaProfile::X86_64Avx2);
        }
        return Ok(NpkgCoreIsaProfile::X86_64Baseline);
    }
    if raw_isa == "aarch64" || raw_isa.starts_with("aarch64+") {
        return Ok(NpkgCoreIsaProfile::Aarch64Neon);
    }
    if raw_isa == "riscv64" || raw_isa.starts_with("riscv64+") || raw_isa.starts_with("riscv64-") {
        return Ok(NpkgCoreIsaProfile::Riscv64);
    }
    Err(NpkgV3Error::new(
        NpkgV3ErrorKind::StructuralInvalid,
        format!("unsupported .npkg v3 symbol ISA `{raw_isa}`"),
    ))
}

/// Parses and structurally verifies an `.npkg` v3 container strictly in memory (`#![no_std]`),
/// delegating header/section layout, 1-to-1 `(isa_slice, symbol) -> NLD1` bijection, zero gaps,
/// and RISC-V 64 alignment/machine checks to Verus-verified `noble-pcc-elf-core`.
///
/// Rejects legacy v1/v2 containers fail-closed with [`E_NPKG_LEGACY_UNREPLAYED_RETIRED`].
pub fn verify_npkg_v3_structural_bytes<'a>(
    npkg_bytes: &'a [u8],
) -> Result<NpkgV3StructuralView<'a>, NpkgV3Error> {
    reject_legacy_v1_v2_container(npkg_bytes)?;

    if npkg_bytes.len() < NPKG_V3_HEADER_SIZE_USIZE {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!(
                "input {} B < {NPKG_V3_HEADER_SIZE_USIZE} B .npkg v3 header",
                npkg_bytes.len()
            ),
        ));
    }
    let file_len_u64 = u64::try_from(npkg_bytes.len()).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "file length overflows u64")
    })?;
    if file_len_u64 > NPKG_MAX_FILE_BYTES {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("file {file_len_u64} B > max {NPKG_MAX_FILE_BYTES} B"),
        ));
    }

    let magic = read_arr_8(npkg_bytes, 0)?;
    let version = hdr_u32(npkg_bytes, 8)?;
    if magic != NPKG_MAGIC_V3 || version != NPKG_VERSION_V3 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("expected .npkg v3 magic/version, got version={version}"),
        ));
    }
    let flags = hdr_u32(npkg_bytes, 12)?;
    if (flags & !NPKG_V3_KNOWN_FLAGS_MASK) != 0 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("unknown .npkg v3 flags 0x{flags:08x}"),
        ));
    }

    let spec_id = read_arr_32(npkg_bytes, 16)?;
    let contract_id = read_arr_32(npkg_bytes, 48)?;
    let abi_id = read_arr_32(npkg_bytes, 80)?;
    let artifact_blake3 = read_arr_32(npkg_bytes, 112)?;
    let symtab_off = hdr_u64(npkg_bytes, 144)?;
    let symtab_count = hdr_u32(npkg_bytes, 152)?;
    let symtab_entry_size = hdr_u32(npkg_bytes, 156)?;
    let metadata_off = hdr_u64(npkg_bytes, 160)?;
    let metadata_len = hdr_u64(npkg_bytes, 168)?;
    let payload_off = hdr_u64(npkg_bytes, 176)?;
    let payload_len = hdr_u64(npkg_bytes, 184)?;
    let exec_text_off = hdr_u64(npkg_bytes, 192)?;
    let exec_text_len = hdr_u64(npkg_bytes, 200)?;
    let witness_off = hdr_u64(npkg_bytes, 208)?;
    let witness_len = hdr_u64(npkg_bytes, 216)?;
    let approval_off = hdr_u64(npkg_bytes, 224)?;
    let approval_len = hdr_u64(npkg_bytes, 232)?;
    let total_file_len = hdr_u64(npkg_bytes, 240)?;
    let reserved_zero = hdr_u64(npkg_bytes, 248)?;
    let symtab_blake3 = read_arr_32(npkg_bytes, 256)?;
    let metadata_blake3 = read_arr_32(npkg_bytes, 288)?;
    let payload_blake3 = read_arr_32(npkg_bytes, 320)?;
    let exec_text_blake3 = read_arr_32(npkg_bytes, 352)?;
    let witness_blake3 = read_arr_32(npkg_bytes, 384)?;
    let approval_blake3 = read_arr_32(npkg_bytes, 416)?;
    let ext_hdr_blake3_claimed = read_arr_32(npkg_bytes, 448)?;
    let header_blake3 = read_arr_32(npkg_bytes, 480)?;

    // 64-byte v3 extension header [512..576)
    let ext_hdr_64 = read_arr_64(npkg_bytes, NPKG_HEADER_SIZE)?;
    let proof_table_off = hdr_u64(npkg_bytes, 512)?;
    let proof_table_len = hdr_u64(npkg_bytes, 520)?;
    let proof_table_count = hdr_u32(npkg_bytes, 528)?;
    let proof_table_entry_size = hdr_u32(npkg_bytes, 532)?;
    let verification_depth = hdr_u32(npkg_bytes, 536)?;
    let v3_reserved_zero = hdr_u32(npkg_bytes, 540)?;
    let proof_table_blake3 = read_arr_32(npkg_bytes, 544)?;

    if reserved_zero != 0 || v3_reserved_zero != 0 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "non-zero reserved field in .npkg v3 header",
        ));
    }
    if total_file_len != file_len_u64 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("header total_file_len {total_file_len} != actual {file_len_u64}"),
        ));
    }
    let ext_hdr_b3_actual = compute_v3_ext_header_blake3(&ext_hdr_64);
    if !ct_root_eq(&ext_hdr_b3_actual, &ext_hdr_blake3_claimed) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::ProofTampered,
            ".npkg v3 extension header BLAKE3 mismatch",
        ));
    }
    let hdr_b3_actual = *blake3::hash(&npkg_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    if !ct_root_eq(&hdr_b3_actual, &header_blake3) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::ProofTampered,
            ".npkg v3 header BLAKE3 mismatch",
        ));
    }

    let has_elf_exec = (flags & NPKG_FLAG_ELF_EXEC) != 0;
    let has_elf_dyn = (flags & NPKG_FLAG_ELF_DYN) != 0;
    let elf_kind = match (has_elf_exec, has_elf_dyn) {
        (true, false) => NpkgElfKind::Exec,
        (false, true) => NpkgElfKind::Dyn,
        (false, false) | (true, true) => {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                "exactly one of ELF_EXEC or ELF_DYN must be set",
            ));
        }
    };
    if ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "section flags disagree with section lengths",
        ));
    }
    if usize::try_from(symtab_entry_size).ok() != Some(NPKG_SYMTAB_ENTRY_SIZE)
        || symtab_count == 0
        || symtab_count > NPKG_MAX_SYMBOLS
    {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "invalid .npkg v3 symtab entry size or count",
        ));
    }
    if metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "invalid metadata length",
        ));
    }
    if payload_len == 0 || payload_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "payload empty or not 4096-byte aligned",
        ));
    }
    if exec_text_len == 0 || exec_text_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "exec_text empty or not 4096-byte aligned",
        ));
    }

    // Verus-verified `.npkg` v3 header, mandatory `SPEC_VERIFIED` depth, non-empty proof table,
    // symbol-count bijection pre-check, and 4-section pairwise disjointness!
    validate_npkg_v3_section_layout(
        version,
        flags,
        verification_depth,
        file_len_u64,
        symtab_count,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
        proof_table_off,
        proof_table_len,
        proof_table_count,
        proof_table_entry_size,
    )
    .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_section_layout"))?;

    let symtab_len = u64::from(symtab_count)
        .checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab length overflow")
        })?;

    let symtab_slice = checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(npkg_bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_slice(npkg_bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_slice(npkg_bytes, approval_off, approval_len, "approval")?;
    let proof_table_slice =
        checked_slice(npkg_bytes, proof_table_off, proof_table_len, "proof_table")?;

    let mut regions: Vec<(usize, usize, &'static str)> = Vec::with_capacity(8);
    regions.push((0, NPKG_V3_HEADER_SIZE_USIZE, "header_v3"));
    for (off, len, name) in [
        (symtab_off, symtab_len, "symtab"),
        (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"),
        (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"),
        (approval_off, approval_len, "approval"),
        (proof_table_off, proof_table_len, "proof_table"),
    ] {
        if len > 0 {
            let start = usize::try_from(off).map_err(|_| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} offset overflow"))
            })?;
            let sz = usize::try_from(len).map_err(|_| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} len overflow"))
            })?;
            let end = start.checked_add(sz).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} end overflow"))
            })?;
            regions.push((start, end, name));
        }
    }
    verify_v3_zero_gaps(npkg_bytes, &mut regions)?;

    if !ct_root_eq(blake3::hash(symtab_slice).as_bytes(), &symtab_blake3)
        || !ct_root_eq(blake3::hash(metadata_slice).as_bytes(), &metadata_blake3)
        || !ct_root_eq(blake3::hash(exec_text_slice).as_bytes(), &exec_text_blake3)
        || !ct_root_eq(blake3::hash(payload_slice).as_bytes(), &payload_blake3)
        || !ct_root_eq(&artifact_blake3, &payload_blake3)
        || !ct_root_eq(blake3::hash(witness_slice).as_bytes(), &witness_blake3)
        || !ct_root_eq(blake3::hash(approval_slice).as_bytes(), &approval_blake3)
        || !ct_root_eq(blake3::hash(proof_table_slice).as_bytes(), &proof_table_blake3)
    {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::ProofTampered,
            ".npkg v3 section BLAKE3 integrity mismatch",
        ));
    }

    let layout = NpkgFatLayoutMode::from_is_fat_flag(flags);
    let sym_count_usize = usize::try_from(symtab_count).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab_count overflow")
    })?;
    let mut symbols: Vec<NpkgFlatSymbolEntry> = Vec::with_capacity(sym_count_usize);
    let mut sym_stack_bounds: Vec<u32> = Vec::with_capacity(sym_count_usize);
    let mut sym_isa_wire_ids: Vec<u32> = Vec::with_capacity(sym_count_usize);
    let mut sym_profiles: Vec<NpkgCoreIsaProfile> = Vec::with_capacity(sym_count_usize);
    let mut seen_single: BTreeSet<String> = BTreeSet::new();
    let mut seen_fat: BTreeSet<(String, String)> = BTreeSet::new();

    for idx in 0..sym_count_usize {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &symtab_slice[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded(&entry[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let offset = u32::from_le_bytes([entry[64], entry[65], entry[66], entry[67]]);
        let size = u32::from_le_bytes([entry[68], entry[69], entry[70], entry[71]]);
        let stack_bound = u32::from_le_bytes([entry[72], entry[73], entry[74], entry[75]]);
        let sym_reserved = u32::from_le_bytes([entry[76], entry[77], entry[78], entry[79]]);
        if sym_reserved != 0 || size == 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("symtab[{idx}] `{name}` invalid reserved/size"),
            ));
        }
        validate_npkg_header_geometry(
            file_len_u64,
            NPKG_V3_HEADER_SIZE,
            exec_text_off,
            exec_text_len,
            u64::from(offset),
            u64::from(size),
        )
        .map_err(|_| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("symtab[{idx}] `{name}` exceeds exec_text"),
            )
        })?;
        let isa_raw = decode_nul_padded(&entry[80..80 + NPKG_SYM_ISA_MAX], "sym.isa")?;
        let profile = resolve_symbol_isa_profile(&isa_raw)?;
        match profile {
            NpkgCoreIsaProfile::Riscv64 => {
                validate_isa_code_slice(
                    TargetIsa::Riscv64,
                    u64::from(offset),
                    u64::from(size),
                    exec_text_len,
                )
                .map_err(|_| {
                    NpkgV3Error::new(
                        NpkgV3ErrorKind::StructuralInvalid,
                        format!("riscv64 symbol `{name}` not 4-byte aligned"),
                    )
                })?;
            }
            NpkgCoreIsaProfile::Aarch64Neon => {
                validate_isa_code_slice(
                    TargetIsa::Aarch64,
                    u64::from(offset),
                    u64::from(size),
                    exec_text_len,
                )
                .map_err(|_| {
                    NpkgV3Error::new(
                        NpkgV3ErrorKind::StructuralInvalid,
                        format!("aarch64 symbol `{name}` not 4-byte aligned"),
                    )
                })?;
            }
            NpkgCoreIsaProfile::X86_64Baseline
            | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Avx512Vl
            | NpkgCoreIsaProfile::Wasm32 => {}
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => {
                if NpkgCoreIsaProfile::parse_strict(&isa_raw).is_none() {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::StructuralInvalid,
                        format!("fat v3 symtab[{idx}] requires canonical ISA profile, got `{isa_raw}`"),
                    ));
                }
                if !seen_fat.insert((name.clone(), isa_raw.clone())) {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::StructuralInvalid,
                        format!("duplicate fat symbol `{name}@{isa_raw}`"),
                    ));
                }
            }
            NpkgFatLayoutMode::SingleIsa => {
                if let Some(&first_profile) = sym_profiles.first() {
                    if profile != first_profile {
                        return Err(NpkgV3Error::new(
                            NpkgV3ErrorKind::StructuralInvalid,
                            format!(
                                "single-ISA .npkg v3 requires homogeneous ISA profile (expected `{}`, got `{}` for `{name}`)",
                                first_profile.as_str(),
                                profile.as_str()
                            ),
                        ));
                    }
                }
                if !seen_single.insert(name.clone()) {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::StructuralInvalid,
                        format!("duplicate symbol `{name}`"),
                    ));
                }
            }
        }
        sym_stack_bounds.push(stack_bound);
        sym_isa_wire_ids.push(profile.wire_id());
        sym_profiles.push(profile);
        // Build via NpkgFlatSymbolEntry equivalent through helper in this module:
        symbols.push(make_flat_sym_entry(name, offset, size, stack_bound, isa_raw));
    }

    // Enforce non-overlapping symbol intervals + padding-only gap check over `exec_text_slice`
    // (zero unverified executable gap bytes!).
    verify_v3_exec_text_coverage_and_padding(exec_text_slice, &symbols, &sym_profiles)?;

    // Decode NFAT directory if fat multi-ISA, running full ELF64 header/W^X/PF_X verification
    // and byte-for-byte binding between `exec_text_slice` and `payload_slice` (ELF64 `PF_X`
    // segments or exact flat-blob equality) so exec_text vs payload split-brain is impossible.
    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => {
            let &single_profile = sym_profiles.first().ok_or_else(|| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "single-ISA .npkg v3 symtab empty",
                )
            })?;
            if payload_slice.starts_with(&ELF_MAGIC) {
                let pf_x = verify_v3_elf64_payload_for_isa(payload_slice, elf_kind, single_profile)?;
                if pf_x.as_slice() != exec_text_slice {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ArtifactBindingMismatch,
                        format!(
                            "ELF64 PF_X executable bytes ({} B) disagree with verified exec_text ({} B)",
                            pf_x.len(),
                            exec_text_slice.len()
                        ),
                    ));
                }
            } else if payload_slice != exec_text_slice {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ArtifactBindingMismatch,
                    format!(
                        "non-ELF single-ISA payload ({} B) disagrees with verified exec_text ({} B)",
                        payload_slice.len(),
                        exec_text_slice.len()
                    ),
                ));
            }
            Vec::new()
        }
        NpkgFatLayoutMode::FatMultiIsa => decode_v3_nfat_directory(
            payload_slice,
            elf_kind,
            exec_text_slice,
            &symbols,
            &sym_profiles,
        )?,
    };

    // Parse & Verus-verify the mandatory 1-to-1 `NPTB` embedded `NLD1` proof table!
    let pt_hdr = parse_npkg_v3_proof_table_header(proof_table_slice, symtab_count)
        .map_err(|e| map_v3_core_err(e, "verus parse_npkg_v3_proof_table_header"))?;

    let mut geoms: Vec<NpkgV3ProofEntryGeom> = Vec::with_capacity(sym_count_usize);
    let mut raw_entries: Vec<([u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32], String)> =
        Vec::with_capacity(sym_count_usize);

    let dir_header_usize = NPKG_PROOF_TABLE_HEADER_BYTES as usize;
    let entry_bytes_usize = NPKG_PROOF_ENTRY_BYTES as usize;
    for idx in 0..sym_count_usize {
        let off = dir_header_usize.saturating_add(idx.saturating_mul(entry_bytes_usize));
        let e = &proof_table_slice[off..off.saturating_add(entry_bytes_usize)];
        let entry_spec_id = read_arr_32(e, 0)?;
        let entry_contract_id = read_arr_32(e, 32)?;
        let entry_abi_id = read_arr_32(e, 64)?;
        let entry_artifact_b3 = read_arr_32(e, 96)?;
        let entry_nld1_b3 = read_arr_32(e, 128)?;
        let nld1_off = hdr_u64(e, 160)?;
        let nld1_len = hdr_u64(e, 168)?;
        let stack_bound_bytes = hdr_u32(e, 176)?;
        let isa_wire_id = hdr_u32(e, 180)?;
        let entry_depth = hdr_u32(e, 184)?;
        let entry_reserved = hdr_u32(e, 188)?;
        if entry_reserved != 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("proof_table[{idx}] reserved field non-zero"),
            ));
        }
        let target_root = decode_nul_padded(&e[192..256], "proof_entry.target_root")?;

        geoms.push(NpkgV3ProofEntryGeom {
            nld1_off,
            nld1_len,
            stack_bound_bytes,
            isa_wire_id,
            verification_depth: entry_depth,
        });
        raw_entries.push((
            entry_spec_id,
            entry_contract_id,
            entry_abi_id,
            entry_artifact_b3,
            entry_nld1_b3,
            target_root,
        ));
    }

    // Verus-verified 1-to-1 bijection + bounds + alignment + non-overlap + zero-padding gaps!
    validate_npkg_v3_proof_bijection(
        proof_table_len,
        pt_hdr.dir_end,
        &geoms,
        &sym_stack_bounds,
        &sym_isa_wire_ids,
    )
    .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_proof_bijection"))?;

    validate_npkg_v3_proof_table_zero_gaps(proof_table_slice, pt_hdr.dir_end, &geoms)
        .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_proof_table_zero_gaps"))?;

    let mut proof_entries: Vec<NpkgV3ProofEntry<'a>> = Vec::with_capacity(sym_count_usize);
    for (idx, ((geom, raw), (sym, &profile))) in geoms
        .into_iter()
        .zip(raw_entries.into_iter())
        .zip(symbols.iter().zip(sym_profiles.iter()))
        .enumerate()
    {
        let (entry_spec_id, entry_contract_id, entry_abi_id, entry_artifact_b3, entry_nld1_b3, target_root) =
            raw;
        if !ct_root_eq(&entry_contract_id, &contract_id) || !ct_root_eq(&entry_abi_id, &abi_id) {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                format!("proof_table[{idx}] contract_id/abi_id disagrees with container header"),
            ));
        }

        // Exact RX symbol bytes binding: proof_entry.artifact_blake3 MUST match BLAKE3 of sym's RX slice!
        let sym_start = usize::try_from(sym.exec_offset()).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym offset overflow")
        })?;
        let sym_size = usize::try_from(sym.size_bytes()).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym size overflow")
        })?;
        let sym_end = sym_start.checked_add(sym_size).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym end overflow")
        })?;
        let sym_rx_bytes = exec_text_slice.get(sym_start..sym_end).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym RX bytes OOB")
        })?;
        let actual_sym_b3 = *blake3::hash(sym_rx_bytes).as_bytes();
        if !ct_root_eq(&actual_sym_b3, &entry_artifact_b3) {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                format!(
                    "proof_table[{idx}] `{}` artifact_blake3 disagrees with actual RX bytes",
                    sym.name()
                ),
            ));
        }

        let nld1_slice = checked_slice(
            proof_table_slice,
            geom.nld1_off,
            geom.nld1_len,
            "embedded_nld1",
        )?;
        let actual_nld1_b3 = *blake3::hash(nld1_slice).as_bytes();
        if !ct_root_eq(&actual_nld1_b3, &entry_nld1_b3) {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ProofTampered,
                format!("proof_table[{idx}] `{}` embedded NLD1 BLAKE3 mismatch", sym.name()),
            ));
        }
        // Structural NLD1 wire decode sanity check (before full CIC kernel replay)
        let _decoded = decode_binary_delta_export_with_limit(nld1_slice, MAX_DELTA_WIRE_BYTES)
            .map_err(|e| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::ProofTampered,
                    format!("proof_table[{idx}] `{}` invalid NLD1 wire: {e}", sym.name()),
                )
            })?;

        proof_entries.push(NpkgV3ProofEntry {
            symbol_index: idx,
            symbol_name: sym.name().to_owned(),
            isa_profile: profile,
            spec_id: entry_spec_id,
            contract_id: entry_contract_id,
            abi_id: entry_abi_id,
            artifact_blake3: entry_artifact_b3,
            nld1_blake3: entry_nld1_b3,
            stack_bound_bytes: geom.stack_bound_bytes,
            verification_depth: geom.verification_depth,
            target_root,
            nld1_slice,
            rx_bytes: sym_rx_bytes,
        });
    }

    Ok(NpkgV3StructuralView {
        layout,
        version,
        flags,
        elf_kind,
        verification_depth,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        header_blake3,
        symtab_blake3,
        metadata_blake3,
        payload_blake3,
        exec_text_blake3,
        witness_blake3,
        approval_blake3,
        proof_table_blake3,
        exec_text_off,
        exec_text_len,
        payload_off,
        payload_len,
        proof_table_off,
        proof_table_len,
        total_file_len,
        symtab_slice,
        metadata_slice,
        payload_slice,
        exec_text_slice,
        witness_slice,
        approval_slice,
        proof_table_slice,
        symbols,
        fat_slices,
        proof_entries,
    })
}

const AARCH64_NOP_LE: [u8; 4] = [0x1f, 0x20, 0x03, 0xd5];
const RISCV64_NOP_LE: [u8; 4] = [0x13, 0x00, 0x00, 0x00];

fn verify_v3_gap_padding_for_isa(
    gap: &[u8],
    gap_offset: usize,
    isa: NpkgCoreIsaProfile,
) -> Result<(), NpkgV3Error> {
    if gap.is_empty() {
        return Ok(());
    }
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl => {
            for (rel, &b) in gap.iter().enumerate() {
                if b != 0x00 && b != 0x90 && b != 0xcc {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ProofTampered,
                        format!(
                            "unverified executable gap byte 0x{b:02x} at exec_text+{} (expected 0x00/0x90/0xCC padding)",
                            gap_offset.saturating_add(rel)
                        ),
                    ));
                }
            }
            Ok(())
        }
        NpkgCoreIsaProfile::Aarch64Neon => {
            if gap.iter().all(|&b| b == 0x00) {
                return Ok(());
            }
            if gap_offset % 4 != 0 || gap.len() % 4 != 0 {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ProofTampered,
                    format!(
                        "unaligned non-zero AArch64 gap at exec_text+{gap_offset} (len={})",
                        gap.len()
                    ),
                ));
            }
            for (idx, chunk) in gap.chunks_exact(4).enumerate() {
                if chunk != [0, 0, 0, 0] && chunk != AARCH64_NOP_LE {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ProofTampered,
                        format!(
                            "unverified executable AArch64 gap word at exec_text+{} (expected 0x00000000 or NOP 0x1f2003d5)",
                            gap_offset.saturating_add(idx.saturating_mul(4))
                        ),
                    ));
                }
            }
            Ok(())
        }
        NpkgCoreIsaProfile::Riscv64 => {
            if gap.iter().all(|&b| b == 0x00) {
                return Ok(());
            }
            if gap_offset % 4 != 0 || gap.len() % 4 != 0 {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ProofTampered,
                    format!(
                        "unaligned non-zero RISC-V 64 gap at exec_text+{gap_offset} (len={})",
                        gap.len()
                    ),
                ));
            }
            for (idx, chunk) in gap.chunks_exact(4).enumerate() {
                if chunk != [0, 0, 0, 0] && chunk != RISCV64_NOP_LE {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ProofTampered,
                        format!(
                            "unverified executable RISC-V 64 gap word at exec_text+{} (expected 0x00000000 or NOP 0x00000013)",
                            gap_offset.saturating_add(idx.saturating_mul(4))
                        ),
                    ));
                }
            }
            Ok(())
        }
        NpkgCoreIsaProfile::Wasm32 => {
            for (rel, &b) in gap.iter().enumerate() {
                if b != 0x00 {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ProofTampered,
                        format!(
                            "unverified non-zero wasm32 gap byte 0x{b:02x} at exec_text+{}",
                            gap_offset.saturating_add(rel)
                        ),
                    ));
                }
            }
            Ok(())
        }
    }
}

fn verify_v3_exec_text_coverage_and_padding(
    exec_text_slice: &[u8],
    symbols: &[NpkgFlatSymbolEntry],
    sym_profiles: &[NpkgCoreIsaProfile],
) -> Result<(), NpkgV3Error> {
    if symbols.is_empty() || symbols.len() != sym_profiles.len() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "missing symbols for exec_text coverage verification",
        ));
    }
    let mut intervals: Vec<(usize, usize, NpkgCoreIsaProfile, &str)> =
        Vec::with_capacity(symbols.len());
    for (sym, &profile) in symbols.iter().zip(sym_profiles.iter()) {
        let start = usize::try_from(sym.exec_offset()).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym offset overflow")
        })?;
        let size = usize::try_from(sym.size_bytes()).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym size overflow")
        })?;
        let end = start.checked_add(size).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym end overflow")
        })?;
        if end > exec_text_slice.len() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("symbol `{}` exceeds exec_text bounds", sym.name()),
            ));
        }
        intervals.push((start, end, profile, sym.name()));
    }
    intervals.sort_by_key(|&(start, end, _, _)| (start, end));

    let mut cursor: usize = 0;
    let mut prev_profile: Option<NpkgCoreIsaProfile> = None;
    let mut prev_name: &str = "exec_text_start";
    for &(start, end, profile, name) in &intervals {
        if start < cursor {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!(
                    "overlapping executable symbol spans `{prev_name}` (end={cursor}) and `{name}` (start={start})"
                ),
            ));
        }
        let gap = &exec_text_slice[cursor..start];
        let gap_isa = match prev_profile {
            None => profile,
            Some(pp) if pp == profile => profile,
            // Cross-ISA boundary in a fat container: only zero padding is universally inert.
            Some(_) => NpkgCoreIsaProfile::Wasm32,
        };
        verify_v3_gap_padding_for_isa(gap, cursor, gap_isa)?;
        cursor = end;
        prev_profile = Some(profile);
        prev_name = name;
    }
    if let Some(last_profile) = prev_profile {
        verify_v3_gap_padding_for_isa(&exec_text_slice[cursor..], cursor, last_profile)?;
    }
    Ok(())
}

fn verify_v3_elf64_pt_dynamic(
    elf_bytes: &[u8],
    pt_loads: &[PtLoadEntry],
    dyn_off: u64,
    dyn_vaddr: u64,
    dyn_filesz: u64,
) -> Result<(), NpkgV3Error> {
    // TCB Invariant #9: PT_DYNAMIC must lie completely inside a non-executable PT_LOAD segment
    // and have identical bytes in file view and PT_LOAD mapped view (zero split-view!).
    let dyn_slice = checked_slice(elf_bytes, dyn_off, dyn_filesz, "elf_pt_dynamic")?;
    let dyn_vend = dyn_vaddr.checked_add(dyn_filesz).ok_or_else(|| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "ELF64 PT_DYNAMIC vaddr overflow",
        )
    })?;
    let mut mapped_ok = false;
    for seg in pt_loads {
        if (seg.p_flags & PF_X) != 0 {
            continue;
        }
        let Some(seg_vend) = seg.p_vaddr.checked_add(seg.p_filesz) else {
            continue;
        };
        if dyn_vaddr >= seg.p_vaddr && dyn_vend <= seg_vend {
            let delta = dyn_vaddr - seg.p_vaddr;
            let mapped_off = seg.p_offset.checked_add(delta).ok_or_else(|| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "ELF64 PT_DYNAMIC mapped offset overflow",
                )
            })?;
            let mapped_slice =
                checked_slice(elf_bytes, mapped_off, dyn_filesz, "elf_pt_dynamic_mapped")?;
            if mapped_slice != dyn_slice {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "ELF64 PT_DYNAMIC file bytes disagree with PT_LOAD mapped bytes (split-view)",
                ));
            }
            mapped_ok = true;
            break;
        }
    }
    if !mapped_ok {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "ELF64 PT_DYNAMIC is not mapped inside any non-executable PT_LOAD segment",
        ));
    }

    // Closed allowlist of strictly inert symbol/hash metadata dynamic tags.
    // Every loader-actionable, DSO-loading, relocation, init/fini, or versioning tag
    // (including DT_NEEDED, DT_AUDIT, DT_DEPAUDIT, DT_AUXILIARY, DT_FILTER, DT_RPATH,
    // DT_RUNPATH, DT_FLAGS, DT_FLAGS_1, DT_VERNEED, DT_INIT*, DT_FINI*, DT_PREINIT*,
    // DT_REL*, DT_RELA*, DT_RELR*, DT_JMPREL, DT_PLTGOT, DT_TEXTREL, etc.) is rejected.
    const DT_NULL: i64 = 0;
    const DT_HASH: i64 = 4;
    const DT_STRTAB: i64 = 5;
    const DT_SYMTAB: i64 = 6;
    const DT_STRSZ: i64 = 10;
    const DT_SYMENT: i64 = 11;
    const DT_SONAME: i64 = 14;
    const DT_GNU_HASH: i64 = 0x6fff_fef5;
    const ELF64_SYM_SIZE: u64 = 24;

    let mut saw_null = false;
    let mut off = 0usize;
    while off + 16 <= dyn_slice.len() {
        let tag_u64 = read_u64_le(dyn_slice, off).ok_or_else(|| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                "ELF64 Elf64_Dyn tag truncated",
            )
        })?;
        let val_u64 = read_u64_le(dyn_slice, off + 8).ok_or_else(|| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                "ELF64 Elf64_Dyn val truncated",
            )
        })?;
        let d_tag = tag_u64 as i64;
        if d_tag == DT_NULL {
            saw_null = true;
            break;
        }
        let allowed = match d_tag {
            DT_HASH | DT_STRTAB | DT_SYMTAB | DT_STRSZ | DT_SONAME | DT_GNU_HASH => true,
            DT_SYMENT => val_u64 == ELF64_SYM_SIZE,
            _ => false,
        };
        if !allowed {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!(
                    "ELF64 PT_DYNAMIC contains non-allowlisted dynamic tag 0x{d_tag:x} ({d_tag}, d_val=0x{val_u64:x})"
                ),
            ));
        }
        off += 16;
    }
    if !saw_null {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "ELF64 PT_DYNAMIC missing DT_NULL terminator",
        ));
    }
    Ok(())
}

fn verify_v3_elf64_payload_for_isa(
    elf_bytes: &[u8],
    elf_kind: NpkgElfKind,
    isa_profile: NpkgCoreIsaProfile,
) -> Result<Vec<u8>, NpkgV3Error> {
    let target_isa = match isa_profile {
        NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Baseline => TargetIsa::X86_64,
        NpkgCoreIsaProfile::Aarch64Neon => TargetIsa::Aarch64,
        NpkgCoreIsaProfile::Riscv64 => TargetIsa::Riscv64,
        NpkgCoreIsaProfile::Wasm32 => {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                "wasm32 slice must not contain an ELF64 payload",
            ));
        }
    };
    let hdr = parse_elf64_header_for_isa(elf_bytes, target_isa).map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!(
                "ELF64 payload header/e_machine invalid for `{}`: {e:?}",
                isa_profile.as_str()
            ),
        )
    })?;
    let expected_e_type = match elf_kind {
        NpkgElfKind::Exec => ET_EXEC,
        NpkgElfKind::Dyn => ET_DYN,
    };
    if hdr.e_type != expected_e_type {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!(
                "ELF64 e_type {} disagrees with .npkg v3 header elf_kind {:?}",
                hdr.e_type, elf_kind
            ),
        ));
    }
    validate_isa_entry_point(target_isa, hdr.e_entry).map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!(
                "ELF64 e_entry 0x{:x} misaligned for `{}`: {e:?}",
                hdr.e_entry,
                isa_profile.as_str()
            ),
        )
    })?;
    if matches!(elf_kind, NpkgElfKind::Exec) {
        validate_static_pvh_phdr_and_shdr(elf_bytes, &hdr).map_err(|e| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("ELF64 ET_EXEC phdr/shdr audit failed: {e:?}"),
            )
        })?;
    }

    if hdr.e_phnum == 0 {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "ELF64 payload must have at least one PT_LOAD segment (e_phnum == 0 forbidden)",
        ));
    }

    let phoff = usize::try_from(hdr.e_phoff).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 e_phoff overflow")
    })?;
    let phent = usize::from(ELF64_PHENTSIZE);
    let mut pt_loads: Vec<PtLoadEntry> = Vec::new();
    let mut pt_dynamic: Option<(u64, u64, u64)> = None;
    let mut entry_in_pf_x = false;

    for idx in 0..usize::from(hdr.e_phnum) {
        let base = idx
            .checked_mul(phent)
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 phdr offset overflow")
            })?;
        let p_type = read_u32_le(elf_bytes, base).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 phdr p_type truncated")
        })?;
        let p_flags = read_u32_le(elf_bytes, base.saturating_add(4)).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 phdr p_flags truncated")
        })?;
        if p_type == PT_INTERP || p_type == PT_TLS {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("forbidden ELF64 phdr type 0x{p_type:x}"),
            ));
        }
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                "ELF64 executable PT_GNU_STACK violates W^X",
            ));
        }
        if p_type == PT_DYNAMIC {
            if matches!(elf_kind, NpkgElfKind::Exec) {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "ELF64 ET_EXEC forbids PT_DYNAMIC",
                ));
            }
            if pt_dynamic.is_some() {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "duplicate ELF64 PT_DYNAMIC phdr",
                ));
            }
            let p_offset = read_u64_le(elf_bytes, base.saturating_add(8)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PT_DYNAMIC p_offset truncated")
            })?;
            let p_vaddr = read_u64_le(elf_bytes, base.saturating_add(16)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PT_DYNAMIC p_vaddr truncated")
            })?;
            let p_filesz = read_u64_le(elf_bytes, base.saturating_add(32)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PT_DYNAMIC p_filesz truncated")
            })?;
            let p_memsz = read_u64_le(elf_bytes, base.saturating_add(40)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PT_DYNAMIC p_memsz truncated")
            })?;
            if p_filesz != p_memsz || p_filesz == 0 || (p_filesz % 16) != 0 {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "invalid ELF64 PT_DYNAMIC size/memsz",
                ));
            }
            pt_dynamic = Some((p_offset, p_vaddr, p_filesz));
        }
        if p_type == PT_LOAD {
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    format!("ELF64 PT_LOAD[{idx}] violates W^X (PF_W | PF_X)"),
                ));
            }
            let p_offset = read_u64_le(elf_bytes, base.saturating_add(8)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 p_offset truncated")
            })?;
            let p_vaddr = read_u64_le(elf_bytes, base.saturating_add(16)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 p_vaddr truncated")
            })?;
            let p_paddr = read_u64_le(elf_bytes, base.saturating_add(24)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 p_paddr truncated")
            })?;
            let p_filesz = read_u64_le(elf_bytes, base.saturating_add(32)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 p_filesz truncated")
            })?;
            let p_memsz = read_u64_le(elf_bytes, base.saturating_add(40)).ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 p_memsz truncated")
            })?;
            if hdr.e_entry != 0 && (p_flags & PF_X) != 0 {
                let seg_end = p_vaddr.checked_add(p_filesz).ok_or_else(|| {
                    NpkgV3Error::new(
                        NpkgV3ErrorKind::StructuralInvalid,
                        "ELF64 PF_X segment vaddr overflow",
                    )
                })?;
                if hdr.e_entry >= p_vaddr && hdr.e_entry < seg_end {
                    entry_in_pf_x = true;
                }
            }
            pt_loads.push(PtLoadEntry {
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            });
        }
    }

    if pt_loads.is_empty() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "ELF64 payload contains zero PT_LOAD segments",
        ));
    }

    pt_loads.sort_by_key(|s| s.p_vaddr);
    let elf_len_u64 = u64::try_from(elf_bytes.len()).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 size overflows u64")
    })?;
    validate_pt_load_geometry(&pt_loads, elf_len_u64).map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("verus validate_pt_load_geometry failed: {e:?}"),
        )
    })?;
    match elf_kind {
        NpkgElfKind::Exec => validate_pvh_physical_placement(&pt_loads).map_err(|e| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("verus ELF64 PVH physical placement failed: {e:?}"),
            )
        })?,
        NpkgElfKind::Dyn => {
            validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads).map_err(|e| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    format!("verus ELF64 page congruence failed: {e:?}"),
                )
            })?;
        }
    }
    if hdr.e_entry != 0 && !entry_in_pf_x {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!(
                "ELF64 e_entry 0x{:x} does not fall inside any PF_X PT_LOAD",
                hdr.e_entry
            ),
        ));
    }
    if let Some((dyn_off, dyn_vaddr, dyn_filesz)) = pt_dynamic {
        verify_v3_elf64_pt_dynamic(elf_bytes, &pt_loads, dyn_off, dyn_vaddr, dyn_filesz)?;
    }

    let mut pf_x = Vec::new();
    let mut pf_x_count: usize = 0;
    for seg in &pt_loads {
        if (seg.p_flags & PF_X) != 0 {
            pf_x_count = pf_x_count.saturating_add(1);
            if pf_x_count > 1 {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "ELF64 payload must contain exactly one PF_X PT_LOAD segment (multiple PF_X segments forbidden)",
                ));
            }
            if seg.p_filesz != seg.p_memsz {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::StructuralInvalid,
                    "ELF64 PF_X PT_LOAD must be 100% file-backed (p_filesz == p_memsz)",
                ));
            }
            pf_x.extend_from_slice(checked_slice(
                elf_bytes,
                seg.p_offset,
                seg.p_filesz,
                "elf_pf_x",
            )?);
        }
    }
    if pf_x_count != 1 || pf_x.is_empty() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "ELF64 payload must contain exactly one non-empty PF_X PT_LOAD segment",
        ));
    }
    Ok(pf_x)
}

fn decode_v3_nfat_directory<'a>(
    payload: &'a [u8],
    elf_kind: NpkgElfKind,
    exec_text_slice: &[u8],
    symbols: &[NpkgFlatSymbolEntry],
    sym_profiles: &[NpkgCoreIsaProfile],
) -> Result<Vec<NpkgFatSliceRecord<'a>>, NpkgV3Error> {
    let nfat_hdr = parse_nfat_header(payload).map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("fat directory header invalid: {e:?}"),
        )
    })?;
    let count_usize = usize::try_from(nfat_hdr.slice_count).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "fat slice count overflow")
    })?;
    let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "fat payload len overflow")
    })?;

    let mut entries: Vec<NfatSliceEntry> = Vec::with_capacity(count_usize);
    let mut meta: Vec<(NpkgCoreIsaProfile, [u8; 32])> = Vec::with_capacity(count_usize);
    for idx in 0..count_usize {
        let entry = parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count).map_err(|e| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("fat directory record[{idx}] invalid: {e:?}"),
            )
        })?;
        let Some(isa_profile) = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id) else {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("fat directory record[{idx}] unknown ISA wire_id={}", entry.isa_wire_id),
            ));
        };
        let rec_off = NFAT_HEADER_BYTES.saturating_add(idx.saturating_mul(NFAT_RECORD_BYTES));
        let rec_b3 = read_arr_32(payload, rec_off.saturating_add(32))?;
        entries.push(entry);
        meta.push((isa_profile, rec_b3));
    }

    let _ = verify_nfat_slice_table_and_zero_gaps(
        payload,
        nfat_hdr.dir_end,
        &entries,
        NFAT_SLICE_ALIGN_8,
        payload_len_u64,
    )
    .map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("fat slice table & zero gaps invalid: {e:?}"),
        )
    })?;

    let mut records = Vec::with_capacity(count_usize);
    let mut covered_isas: BTreeSet<NpkgCoreIsaProfile> = BTreeSet::new();
    for (entry, (isa_profile, rec_b3)) in entries.into_iter().zip(meta.into_iter()) {
        let slice_bytes = checked_slice(payload, entry.offset, entry.len, "fat_payload_slice")?;
        if !ct_root_eq(blake3::hash(slice_bytes).as_bytes(), &rec_b3) {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ProofTampered,
                format!("fat slice `{}` artifact BLAKE3 mismatch", isa_profile.as_str()),
            ));
        }
        let mut span: Option<(usize, usize)> = None;
        for (sym, &prof) in symbols.iter().zip(sym_profiles.iter()) {
            if prof == isa_profile {
                let lo = sym.exec_offset() as usize;
                let hi = lo.saturating_add(sym.size_bytes() as usize);
                span = Some(match span {
                    None => (lo, hi),
                    Some((a, b)) => (a.min(lo), b.max(hi)),
                });
            }
        }
        let Some((lo, hi)) = span else {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                format!(
                    "orphan NFAT payload slice for `{}` has no matching symtab entries",
                    isa_profile.as_str()
                ),
            ));
        };
        let bound_code: Vec<u8> = if slice_bytes.starts_with(&ELF_MAGIC) {
            verify_v3_elf64_payload_for_isa(slice_bytes, elf_kind, isa_profile)?
        } else {
            slice_bytes.to_vec()
        };
        let end = lo.checked_add(bound_code.len()).ok_or_else(|| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                "NFAT bound code span overflow",
            )
        })?;
        if end < hi
            || end > exec_text_slice.len()
            || bound_code.as_slice() != &exec_text_slice[lo..end]
            || symbols.iter().zip(sym_profiles.iter()).any(|(sym, &prof)| {
                let s = sym.exec_offset() as usize;
                let e = s.saturating_add(sym.size_bytes() as usize);
                prof != isa_profile && s < end && e > lo
            })
        {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                format!(
                    "NFAT `{}` executable bytes disagree with verified exec_text span [{lo}..{end})",
                    isa_profile.as_str()
                ),
            ));
        }
        covered_isas.insert(isa_profile);
        records.push(make_fat_slice_record(
            isa_profile,
            entry.offset,
            entry.len,
            rec_b3,
            slice_bytes,
        ));
    }
    for &prof in sym_profiles {
        if !covered_isas.contains(&prof) {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                format!(
                    "missing NFAT payload slice covering symtab ISA `{}`",
                    prof.as_str()
                ),
            ));
        }
    }
    Ok(records)
}

/// Complete `#![no_std]` `.npkg` v3 verifier & UNCONDITIONAL embedded `NLD1` CIC replayer
/// (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).
///
/// Authenticate publisher identity / optional pins + enforce production dev-key firewall
/// (`DEV_CI_LMS_PUBKEY_BLAKE3`) over a verified [`NpkgV3StructuralView`].
pub fn verify_npkg_v3_auth(
    structure: &NpkgV3StructuralView<'_>,
    auth: &NpkgV3Auth<'_>,
) -> Result<NpkgAuthVerdict, NpkgV3Error> {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            if let Some(exp_spec) = expected_spec_id {
                if !ct_root_eq(structure.spec_id(), exp_spec) {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::SpecIdMismatch,
                        "container spec_id disagrees with expected consumer pin",
                    ));
                }
            }
            if let Some(exp_exec) = expected_exec_text_blake3 {
                if !ct_root_eq(structure.exec_text_blake3(), exp_exec) {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ArtifactBindingMismatch,
                        "container exec_text_blake3 disagrees with expected consumer pin",
                    ));
                }
            }
            if let Some(exp_art) = expected_artifact_blake3 {
                if !ct_root_eq(structure.artifact_blake3(), exp_art) {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ArtifactBindingMismatch,
                        "container artifact_blake3 disagrees with expected consumer pin",
                    ));
                }
            }
            Ok(keyless_verdict(
                expected_exec_text_blake3,
                expected_artifact_blake3,
            ))
        }
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            enforce_release_lms_key_custody(pubkey, *custody)?;
            let msg = structure.canonical_lms_signing_message_v3();
            let verified = verify_lms_signature(pubkey, signature, &msg).map_err(|e| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 LMS v3 verification failed: {e}"),
                )
            })?;
            Ok(NpkgAuthVerdict::LmsVerified(verified))
        }
        NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            enforce_release_lms_key_custody(pubkey, *custody)?;
            if structure.approval_slice().is_empty() {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::LmsSignatureInvalid,
                    "embedded LMS v3 verification requires non-empty approval section",
                ));
            }
            let msg = structure.canonical_embedded_lms_signing_message_v3();
            let verified = verify_lms_signature(pubkey, signature, &msg).map_err(|e| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 embedded LMS v3 verification failed: {e}"),
                )
            })?;
            Ok(NpkgAuthVerdict::LmsVerified(verified))
        }
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            enforce_release_hss_key_custody(pubkey, *custody)?;
            let msg = structure.canonical_lms_signing_message_v3();
            let audit = verify_hss_signature(pubkey, &msg, signature).map_err(|e| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 HSS v3 verification failed: {e}"),
                )
            })?;
            Ok(NpkgAuthVerdict::HssVerified(audit))
        }
    }
}

/// Even when SP 800-208 LMS/HSS authentication succeeds, this function UNCONDITIONALLY
/// replays every single embedded `NLD1` proof delta for every `(isa_slice, exported_symbol)`
/// via `#![no_std]` [`NoStdLeanKernel::verify_binary_delta_export`] BEFORE minting the sealed
/// [`NpkgV3SpecVerifiedView`].
pub fn verify_npkg_v3_and_replay_nld1<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
    // 1. Structural & Verus-verified 1-to-1 proof bijection check.
    let structure = verify_npkg_v3_structural_bytes(npkg_bytes)?;

    // 2. Authenticate publisher identity / optional pins + enforce production dev-key firewall.
    let auth_verdict = verify_npkg_v3_auth(&structure, auth)?;

    // 3. UNCONDITIONAL `#![no_std]` NoStdLeanKernel CIC replay of EVERY embedded NLD1 delta!
    //    Compromised signing key CANNOT bypass this check.
    let kernel = NoStdLeanKernel::new();
    let mut replayed_symbols = Vec::with_capacity(structure.proof_entries().len());
    for entry in structure.proof_entries() {
        let key = (
            entry.isa_profile().as_str().to_owned(),
            entry.symbol_name().to_owned(),
        );
        if let Some(expected_specs) = replay_policy.expected_symbol_spec_ids {
            let Some(exp_spec) = expected_specs.get(&key) else {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::SpecIdMismatch,
                    format!(
                        "exported symbol `{}@{}` missing from consumer expected spec_id map",
                        entry.symbol_name(),
                        entry.isa_profile().as_str()
                    ),
                ));
            };
            if !ct_root_eq(entry.spec_id(), exp_spec) {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::SpecIdMismatch,
                    format!(
                        "symbol `{}@{}` spec_id disagrees with consumer expected spec_id",
                        entry.symbol_name(),
                        entry.isa_profile().as_str()
                    ),
                ));
            }
        }

        // Fail closed if target_root already resides in base (cannot bypass missing delta theorem!).
        if replay_policy
            .base_checkpoint
            .base_decl_names()
            .contains(entry.target_root())
        {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::MissingEmbeddedNld1,
                format!(
                    "symbol `{}` target_root `{}` is already in base checkpoint (delta proof missing)",
                    entry.symbol_name(),
                    entry.target_root()
                ),
            ));
        }

        let expected_stmt = replay_policy
            .expected_statements
            .and_then(|map| map.get(&key).cloned());
        if replay_policy.expected_statements.is_some() && expected_stmt.is_none() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::UnboundStatement,
                format!(
                    "exported symbol `{}@{}` missing from consumer expected_statements map",
                    entry.symbol_name(),
                    entry.isa_profile().as_str()
                ),
            ));
        }

        let binding = replay_policy
            .symbol_bindings
            .and_then(|map| map.get(&key));
        if replay_policy.symbol_bindings.is_some() && binding.is_none() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::BindingRequired,
                format!(
                    "exported symbol `{}@{}` missing from consumer symbol_bindings map",
                    entry.symbol_name(),
                    entry.isa_profile().as_str()
                ),
            ));
        }
        if binding.is_some() && expected_stmt.is_none() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::UnboundStatement,
                format!(
                    "symbol `{}@{}` has a code binding but no consumer expected statement",
                    entry.symbol_name(),
                    entry.isa_profile().as_str()
                ),
            ));
        }

        let policy = DeltaVerifyPolicy {
            target_root: Some(entry.target_root().to_owned()),
            expected_statement: expected_stmt,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: replay_policy.limits,
        };
        let replayed = match binding {
            Some(b) => kernel.verify_binary_delta_export_with_code_binding(
                replay_policy.base_checkpoint,
                entry.nld1_slice(),
                &policy,
                b,
                entry.rx_bytes(),
            ),
            None => kernel.verify_binary_delta_export(
                replay_policy.base_checkpoint,
                entry.nld1_slice(),
                &policy,
            ),
        };
        let report = replayed.map_err(|e| {
            let kind = match e.code {
                E_DELTA_CODE_BINDING_MISMATCH => NpkgV3ErrorKind::CodeBindingMismatch,
                E_DELTA_CODE_NOT_REFERENCED => NpkgV3ErrorKind::CodeNotReferenced,
                E_DELTA_MEANING_CLOSURE_MISMATCH => NpkgV3ErrorKind::MeaningClosureMismatch,
                _ => NpkgV3ErrorKind::ReplayFailed,
            };
            NpkgV3Error::new(
                kind,
                format!(
                    "NoStdLeanKernel CIC replay rejected symbol `{}@{}` (root `{}`): {e}",
                    entry.symbol_name(),
                    entry.isa_profile().as_str(),
                    entry.target_root()
                ),
            )
        })?;
        if binding.is_some() && report.meaning_closure_blake3().is_none() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::CodeBindingMismatch,
                "code-bound replay returned no verified meaning closure",
            ));
        }

        if report.delta_checked_decls() == 0 || report.delta_checked_theorems() == 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::MissingEmbeddedNld1,
                format!(
                    "symbol `{}@{}` embedded NLD1 proved zero new delta theorems",
                    entry.symbol_name(),
                    entry.isa_profile().as_str()
                ),
            ));
        }

        replayed_symbols.push(NpkgV3ReplayedSymbolReceipt {
            symbol_name: entry.symbol_name().to_owned(),
            isa_profile: entry.isa_profile(),
            target_root: entry.target_root().to_owned(),
            spec_id: *entry.spec_id(),
            artifact_blake3: *entry.artifact_blake3(),
            nld1_blake3: *entry.nld1_blake3(),
            kernel_report: report,
        });
    }

    if replayed_symbols.len() != structure.symbols().len() || replayed_symbols.is_empty() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::MissingEmbeddedNld1,
            "incomplete per-symbol NLD1 replay coverage",
        ));
    }

    // Statement binding is `true` ONLY when consumer supplied `expected_statements: Some(...)`
    // covering 100% of exported symbols and every replayed theorem matched its expected AST.
    let statement_bound = replay_policy.expected_statements.is_some();
    // Code binding is `true` ONLY when every symbol had a consumer binding (a missing entry
    // already failed above) and every replay verified it.
    let code_bound = replay_policy.symbol_bindings.is_some()
        && replayed_symbols
            .iter()
            .all(|r| r.kernel_report().meaning_closure_blake3().is_some());

    Ok(NpkgV3SpecVerifiedView {
        structure,
        auth_verdict,
        replayed_symbols,
        statement_bound,
        code_bound,
    })
}

/// Honest verdict for keyless mode: BOTH exec-text AND artifact (payload) pins are required so
/// neither executable bytes nor ELF/NFAT container metadata can be swapped unauthenticated.
/// A `spec_id` pin names a specification, not code, so on its own it authenticates nothing.
fn keyless_verdict(
    expected_exec_text_blake3: &Option<[u8; 32]>,
    expected_artifact_blake3: &Option<[u8; 32]>,
) -> NpkgAuthVerdict {
    if expected_exec_text_blake3.is_some() && expected_artifact_blake3.is_some() {
        NpkgAuthVerdict::KeylessBlake3Pin
    } else {
        NpkgAuthVerdict::Unauthenticated
    }
}

/// `true` when `auth` would yield [`NpkgAuthVerdict::Unauthenticated`].
pub const fn npkg_v3_auth_is_unauthenticated(auth: &NpkgV3Auth<'_>) -> bool {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => expected_exec_text_blake3.is_none() || expected_artifact_blake3.is_none(),
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        }
        | NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        } => false,
    }
}

/// A `.npkg` v3 replay in which every symbol's theorem matched the consumer's statement AND was
/// bound to that symbol's exact RX bytes under the consumer-pinned meaning closure.
///
/// Minted only by [`verify_npkg_v3_and_replay_code_bound`] (and inside
/// [`verify_npkg_v3_and_admit`]). Its field is private, so no other code can build one, and a
/// statement-only replay cannot be passed where this type is required:
///
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView};
/// # fn forge<'a>(view: NpkgV3SpecVerifiedView<'a>) -> NpkgV3CodeBound<'a> {
/// // Private field: E0451.
/// NpkgV3CodeBound { view }
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView};
/// # fn needs_code_bound(_: &NpkgV3CodeBound<'_>) {}
/// # fn statement_only(view: &NpkgV3SpecVerifiedView<'_>) {
/// // A plain replay view is not code-bound: E0308 (mismatched types).
/// needs_code_bound(view);
/// # }
/// ```
///
/// Publisher authentication is NOT implied; [`NpkgV3Admitted`] adds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
}

impl<'a> NpkgV3CodeBound<'a> {
    /// The replay view; `statement_bound()` and `code_bound()` are both true.
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { &self.view }

    /// Mint a linear, non-cloneable [`SealPermit`] binding this code-bound package's exact
    /// host-native executable image length and BLAKE3 digest for authenticated market/foundry paths.
    pub fn mint_code_bound_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let image = self.view.structure().native_exec_image()?;
        let exec_image_blake3 = *blake3::hash(image.as_ref()).as_bytes();
        Ok(SealPermit {
            exec_len: image.len(),
            exec_image_blake3,
            provenance: SealPermitProvenance::CodeBoundOnly,
        })
    }
}

/// A `.npkg` v3 package admitted for execution: code-bound replay of every symbol
/// ([`NpkgV3CodeBound`]) plus an authenticated publisher or byte pin.
///
/// Minted only by [`verify_npkg_v3_and_admit`]. RX sealing in `noble-embed` takes this type
/// (the spec market and foundry take [`NpkgV3CodeBound`] and authenticate candidates
/// themselves), so code that skips the statement binding, the code binding or the
/// authentication does not compile. `cargo xtask check-tcb-hygiene` gate 17 keeps every
/// admission entry point, statement-only replay and RX seal site on a reviewed ledger:
///
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound};
/// # fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3Admitted<'a> {
/// // Private field: E0451.
/// NpkgV3Admitted { code_bound }
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound};
/// # fn needs_admitted(_: &NpkgV3Admitted<'_>) {}
/// # fn unauthenticated(code_bound: &NpkgV3CodeBound<'_>) {
/// // Code-bound but not authenticated: E0308 (mismatched types).
/// needs_admitted(code_bound);
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}

impl<'a> NpkgV3Admitted<'a> {
    /// The replay view; `admitted()` is true.
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { self.code_bound.view() }
    /// The code-bound replay this admission rests on.
    pub const fn code_bound(&self) -> &NpkgV3CodeBound<'a> { &self.code_bound }

    /// Mint a linear, non-cloneable [`SealPermit`] binding this admitted package's exact
    /// host-native executable image length and BLAKE3 digest.
    pub fn mint_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let image = self.view().structure().native_exec_image()?;
        let exec_image_blake3 = *blake3::hash(image.as_ref()).as_bytes();
        Ok(SealPermit {
            exec_len: image.len(),
            exec_image_blake3,
            provenance: SealPermitProvenance::Admitted,
        })
    }
}

/// Closed provenance recording which typed admission proof minted a [`SealPermit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealPermitProvenance {
    /// Minted by [`NpkgV3Admitted::mint_seal_permit`] (full code-bound CIC replay + authentication).
    Admitted,
    /// Minted by [`NpkgV3CodeBound::mint_code_bound_seal_permit`] (code-bound CIC replay only,
    /// for callers that authenticate candidates separately).
    CodeBoundOnly,
}

/// Linear, non-cloneable, private-constructor RX-sealing permit (ZERO `Deserialize`, ZERO
/// `Default`, ZERO `Clone`, ZERO `Copy`, ZERO `From`, ZERO `..` wildcards).
///
/// Minted SOLELY by [`NpkgV3Admitted::mint_seal_permit`] or
/// [`NpkgV3CodeBound::mint_code_bound_seal_permit`], cryptographically binding the exact
/// host-native executable image byte length and BLAKE3 digest.
///
/// Cannot be forged via struct literal (`E0451`):
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{SealPermit, SealPermitProvenance};
/// fn forge() -> SealPermit {
///     SealPermit {
///         exec_len: 4,
///         exec_image_blake3: [0u8; 32],
///         provenance: SealPermitProvenance::Admitted,
///     }
/// }
/// ```
///
/// Linear ownership — cannot be cloned (`E0599`):
/// ```compile_fail,E0599
/// # use noble_verify_core::npkg_v3_core::SealPermit;
/// fn dup(permit: SealPermit) -> SealPermit {
///     permit.clone()
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}

impl SealPermit {
    pub const fn exec_len(&self) -> usize {
        self.exec_len
    }

    pub const fn exec_image_blake3(&self) -> &[u8; 32] {
        &self.exec_image_blake3
    }

    pub const fn provenance(&self) -> SealPermitProvenance {
        self.provenance
    }

    pub const fn is_admitted(&self) -> bool {
        match self.provenance {
            SealPermitProvenance::Admitted => true,
            SealPermitProvenance::CodeBoundOnly => false,
        }
    }

    /// Constant-time check that `staged_code` matches the exact length and BLAKE3 digest
    /// committed when this [`SealPermit`] was minted (exhaustive destructuring, ZERO `..`).
    pub fn matches_staged_bytes(&self, staged_code: &[u8]) -> bool {
        let Self {
            exec_len,
            exec_image_blake3,
            provenance: _,
        } = self;
        if staged_code.len() != *exec_len {
            return false;
        }
        let observed = *blake3::hash(staged_code).as_bytes();
        ct_root_eq(&observed, exec_image_blake3)
    }
}

/// Replays every embedded `NLD1` delta against the consumer's statements AND code bindings and
/// returns proof of both ([`NpkgV3CodeBound`]). Fails with [`E_NPKG_V3_UNBOUND_STATEMENT`],
/// [`E_NPKG_V3_BINDING_REQUIRED`], the `E_NPKG_V3_CODE_*` codes or
/// [`E_NPKG_V3_MEANING_CLOSURE_MISMATCH`] when any symbol is not bound. Does not require an
/// authenticated publisher: use it where the caller authenticates the package itself (for
/// example the spec market's candidate signatures); use [`verify_npkg_v3_and_admit`] to execute.
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &policy.replay_policy())?;
    if !view.statement_bound() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::UnboundStatement,
            ".npkg v3 replay completed without full consumer statement binding",
        ));
    }
    if !view.code_bound() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::BindingRequired,
            ".npkg v3 replay completed without full consumer code binding",
        ));
    }
    Ok(NpkgV3CodeBound { view })
}

/// Fail-closed `.npkg` v3 execution admission. On top of structural integrity and
/// unconditional `NoStdLeanKernel` CIC replay it requires, for 100% of symbols:
/// - the consumer's statement ([`E_NPKG_V3_UNBOUND_STATEMENT`]);
/// - the consumer's code binding, verified against the symbol's exact RX bytes and pinned
///   meaning closure ([`E_NPKG_V3_BINDING_REQUIRED`], the `E_NPKG_V3_CODE_*` codes and
///   [`E_NPKG_V3_MEANING_CLOSURE_MISMATCH`]);
/// - LMS/HSS, or keyless mode with both exec-text and artifact BLAKE3 pins ([`E_NPKG_V3_UNAUTHENTICATED`],
///   checked before any replay work).
///
/// Both maps are required by the [`NpkgV3AdmissionPolicy`] type, and the result is the only way
/// to obtain an [`NpkgV3Admitted`].
pub fn verify_npkg_v3_and_admit<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    if npkg_v3_auth_is_unauthenticated(auth) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::Unauthenticated,
            "refusing .npkg v3 admission in keyless mode without both exec-text and artifact BLAKE3 pins",
        ));
    }
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    if !code_bound.view().authenticated() || !code_bound.view().admitted() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::Unauthenticated,
            ".npkg v3 replay completed without an authenticated publisher or byte pin",
        ));
    }
    Ok(NpkgV3Admitted { code_bound })
}

/// Seals a staged Verus W^X slot RX strictly using a linear [`SealPermit`] minted by
/// [`NpkgV3Admitted::mint_seal_permit`].
///
/// Rejects `SealPermitProvenance::CodeBoundOnly` permits fail-closed (`AdmissionNotVerified`) and
/// rejects any byte length or BLAKE3 mismatch between `permit` and `staged_code`
/// (`BytesHashMismatch`). Raw bytes cannot be passed where `&SealPermit` is required:
///
/// ```compile_fail,E0308
/// # use noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage;
/// # use noble_verify_core::npkg_v3_core::wx_seal_rx_with_permit;
/// # fn f(code: &[u8]) {
/// let staged = wx_begin_stage(0x1000, 1, code.len() as u64, 1).unwrap();
/// // Raw bytes are not a SealPermit: E0308 (mismatched types).
/// let _ = wx_seal_rx_with_permit(staged, code, code);
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage;
/// # use noble_verify_core::npkg_v3_core::{wx_seal_rx_with_permit, NpkgV3CodeBound};
/// # fn f(code_bound: &NpkgV3CodeBound<'_>, code: &[u8]) {
/// let staged = wx_begin_stage(0x1000, 1, code.len() as u64, 1).unwrap();
/// // An unminted NpkgV3CodeBound is not a SealPermit: E0308.
/// let _ = wx_seal_rx_with_permit(staged, code_bound, code);
/// # }
/// ```
pub fn wx_seal_rx_with_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    let admission_ok = permit.is_admitted();
    let image_matches = permit.matches_staged_bytes(staged_code);
    wx_seal_rx_after_verify(staged, admission_ok, image_matches)
}

/// Seals a staged Verus W^X slot RX for an ADMITTED package (audit finding F4) by minting a
/// linear [`SealPermit`] from `admitted` and delegating to [`wx_seal_rx_with_permit`].
///
/// The Verus core's `wx_seal_rx_after_verify(slot, admission_ok, bytes_hash_matched)` proves
/// the page-state machine for whatever two booleans it is given. Here neither is typed in:
/// holding [`NpkgV3Admitted`] is the admission, and `staged_code` must equal this host's exec
/// image of that package ([`NpkgV3StructuralView::native_exec_image`]) byte for byte. Gate 17
/// keeps every direct caller of the boolean form on a reviewed ledger.
///
/// ```compile_fail,E0308
/// # use noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage;
/// # use noble_verify_core::npkg_v3_core::{wx_seal_rx_for_admitted, NpkgV3CodeBound};
/// # fn f(code_bound: &NpkgV3CodeBound<'_>, code: &[u8]) {
/// let staged = wx_begin_stage(0x1000, 1, code.len() as u64, 1).unwrap();
/// // Code-bound but not authenticated: E0308 (mismatched types).
/// let _ = wx_seal_rx_for_admitted(staged, code_bound, code);
/// # }
/// ```
pub fn wx_seal_rx_for_admitted(
    staged: WxPageSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    let Ok(permit) = admitted.mint_seal_permit() else {
        return Err(WxHotswapError::BytesHashMismatch);
    };
    wx_seal_rx_with_permit(staged, &permit, staged_code)
}

/// Explicit structural + CIC replay inspection helper WITHOUT consumer statement binding.
/// Always mints an explicitly UNADMITTED view (`statement_bound() == false`,
/// `admitted() == false`, `spec_verified() == false`) — suitable only for diagnostics/tests.
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    base_checkpoint: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
    let policy = NpkgV3ReplayPolicy {
        base_checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: None,
        symbol_bindings: None,
        limits,
    };
    verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &policy)
}

/// Producer input describing one exported `(isa_slice, symbol)` and its mandatory embedded `NLD1` delta.
#[derive(Clone, Debug)]
pub struct NpkgV3BuildSymbol<'a> {
    pub name: &'a str,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_profile: NpkgCoreIsaProfile,
    pub spec_id: [u8; 32],
    pub target_root: &'a str,
    pub nld1_bytes: &'a [u8],
}

/// Producer inputs for building a canonical `.npkg` v3 container (`r[NPKGV3-PACK-01]`).
#[derive(Clone, Debug)]
pub struct NpkgV3BuildInputs<'a> {
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub metadata_bytes: &'a [u8],
    pub exec_text_bytes: &'a [u8],
    pub payload_bytes: &'a [u8],
    pub witness_bytes: &'a [u8],
    pub approval_bytes: &'a [u8],
    pub symbols: &'a [NpkgV3BuildSymbol<'a>],
}

fn align_up_usize(v: usize, align: usize) -> Result<usize, NpkgV3Error> {
    let rem = v % align;
    if rem == 0 {
        Ok(v)
    } else {
        v.checked_add(align - rem).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "alignment overflow")
        })
    }
}

fn write_nul_padded(dst: &mut [u8], src: &str, field: &'static str) -> Result<(), NpkgV3Error> {
    let bytes = src.as_bytes();
    if bytes.is_empty() || bytes.len() >= dst.len() || bytes.contains(&0u8) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("invalid NUL-padded field `{field}`: `{src}`"),
        ));
    }
    dst.fill(0);
    dst[0..bytes.len()].copy_from_slice(bytes);
    Ok(())
}

/// Builds a canonical `.npkg` v3 container with Verus-compliant 576 B header, 4 KiB-aligned
/// `exec_text`/`payload`, zero-padded gaps, and mandatory 1-to-1 `NPTB` embedded `NLD1` proof table.
///
/// Fails closed with [`E_NPKG_V3_MISSING_EMBEDDED_NLD1`] if any symbol lacks a non-empty `NLD1`
/// proof delta or `target_root`, and self-verifies structural validity before returning.
pub fn build_npkg_v3_bytes(inputs: &NpkgV3BuildInputs<'_>) -> Result<Vec<u8>, NpkgV3Error> {
    let NpkgV3BuildInputs {
        layout,
        elf_kind,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes,
        exec_text_bytes,
        payload_bytes,
        witness_bytes,
        approval_bytes,
        symbols,
    } = *inputs;

    if symbols.is_empty() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::MissingEmbeddedNld1,
            "cannot build .npkg v3 with zero exported symbols",
        ));
    }
    let sym_count_u32 = u32::try_from(symbols.len()).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol count exceeds u32")
    })?;
    if sym_count_u32 > NPKG_MAX_V3_PROOF_ENTRIES {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "symbol count exceeds NPKG_MAX_V3_PROOF_ENTRIES",
        ));
    }

    // 1. Encode flat symtab (128 B/entry) + NPTB proof table (16 B header + 256 B/entry + 8B-aligned NLD1 blobs).
    let mut symtab = Vec::with_capacity(symbols.len().saturating_mul(NPKG_SYMTAB_ENTRY_SIZE));
    let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES as usize)
        .checked_add(symbols.len().saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize))
        .ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "proof directory size overflow")
        })?;
    let mut proof_table = vec![0u8; dir_end];
    proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    proof_table[8..12].copy_from_slice(&sym_count_u32.to_le_bytes());
    // bytes 12..16 reserved_zero = 0

    for (idx, sym) in symbols.iter().enumerate() {
        if sym.nld1_bytes.is_empty() || sym.target_root.trim().is_empty() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::MissingEmbeddedNld1,
                format!(
                    "refusing to pack .npkg v3 symbol `{}` without non-empty embedded NLD1 delta and target_root",
                    sym.name
                ),
            ));
        }
        let s_start = usize::try_from(sym.exec_offset).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol exec_offset overflow")
        })?;
        let s_len = usize::try_from(sym.size_bytes).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol size_bytes overflow")
        })?;
        let s_end = s_start.checked_add(s_len).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol span overflow")
        })?;
        let sym_rx = exec_text_bytes.get(s_start..s_end).ok_or_else(|| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("symbol `{}` span exceeds exec_text", sym.name),
            )
        })?;
        let sym_art_b3 = *blake3::hash(sym_rx).as_bytes();
        let nld1_b3 = *blake3::hash(sym.nld1_bytes).as_bytes();

        let mut sym_entry = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
        write_nul_padded(&mut sym_entry[0..NPKG_SYM_NAME_MAX], sym.name, "sym.name")?;
        sym_entry[64..68].copy_from_slice(&sym.exec_offset.to_le_bytes());
        sym_entry[68..72].copy_from_slice(&sym.size_bytes.to_le_bytes());
        sym_entry[72..76].copy_from_slice(&sym.stack_bound_bytes.to_le_bytes());
        write_nul_padded(
            &mut sym_entry[80..80 + NPKG_SYM_ISA_MAX],
            sym.isa_profile.as_str(),
            "sym.isa",
        )?;
        symtab.extend_from_slice(&sym_entry);

        let nld1_off = align_up_usize(proof_table.len(), NPKG_PROOF_ALIGN_8 as usize)?;
        proof_table.resize(nld1_off, 0);
        proof_table.extend_from_slice(sym.nld1_bytes);

        let rec_off = (NPKG_PROOF_TABLE_HEADER_BYTES as usize)
            .saturating_add(idx.saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize));
        let rec = &mut proof_table[rec_off..rec_off.saturating_add(NPKG_PROOF_ENTRY_BYTES as usize)];
        rec[0..32].copy_from_slice(&sym.spec_id);
        rec[32..64].copy_from_slice(&contract_id);
        rec[64..96].copy_from_slice(&abi_id);
        rec[96..128].copy_from_slice(&sym_art_b3);
        rec[128..160].copy_from_slice(&nld1_b3);
        rec[160..168].copy_from_slice(&(nld1_off as u64).to_le_bytes());
        rec[168..176].copy_from_slice(&(sym.nld1_bytes.len() as u64).to_le_bytes());
        rec[176..180].copy_from_slice(&sym.stack_bound_bytes.to_le_bytes());
        rec[180..184].copy_from_slice(&sym.isa_profile.wire_id().to_le_bytes());
        rec[184..188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        // rec[188..192] reserved_zero = 0
        write_nul_padded(&mut rec[192..256], sym.target_root, "proof_entry.target_root")?;
    }

    // 2. Assemble outer sections with deterministic zero-padded alignment gaps.
    let mut out = vec![0u8; NPKG_V3_HEADER_SIZE_USIZE];

    let symtab_off = align_up_usize(out.len(), 8)?;
    out.resize(symtab_off, 0);
    out.extend_from_slice(&symtab);

    let metadata_off = align_up_usize(out.len(), 8)?;
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata_bytes);

    let exec_text_off = align_up_usize(out.len(), NPKG_PAGE_SIZE as usize)?;
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text_bytes);

    let payload_off = align_up_usize(out.len(), NPKG_PAGE_SIZE as usize)?;
    out.resize(payload_off, 0);
    out.extend_from_slice(payload_bytes);

    let (witness_off, witness_len) = if witness_bytes.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up_usize(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(witness_bytes);
        (off as u64, witness_bytes.len() as u64)
    };

    let (approval_off, approval_len) = if approval_bytes.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up_usize(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(approval_bytes);
        (off as u64, approval_bytes.len() as u64)
    };

    let proof_table_off = align_up_usize(out.len(), NPKG_PROOF_ALIGN_8 as usize)?;
    out.resize(proof_table_off, 0);
    out.extend_from_slice(&proof_table);

    let total_file_len = out.len() as u64;
    let mut flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_HAS_PROOF_TABLE;
    if !witness_bytes.is_empty() {
        flags |= NPKG_FLAG_HAS_WITNESS;
    }
    if !approval_bytes.is_empty() {
        flags |= NPKG_FLAG_HAS_APPROVAL;
    }
    match elf_kind {
        NpkgElfKind::Exec => flags |= NPKG_FLAG_ELF_EXEC,
        NpkgElfKind::Dyn => flags |= NPKG_FLAG_ELF_DYN,
    }
    match layout {
        NpkgFatLayoutMode::SingleIsa => {}
        NpkgFatLayoutMode::FatMultiIsa => flags |= NPKG_FLAG_FAT_MULTI_ISA,
    }

    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata_bytes).as_bytes();
    let payload_b3 = *blake3::hash(payload_bytes).as_bytes();
    let exec_b3 = *blake3::hash(exec_text_bytes).as_bytes();
    let witness_b3 = *blake3::hash(witness_bytes).as_bytes();
    let approval_b3 = *blake3::hash(approval_bytes).as_bytes();
    let proof_table_b3 = *blake3::hash(&proof_table).as_bytes();

    // Populate 64-byte v3 extension header [512..576)
    let mut ext_hdr = [0u8; 64];
    ext_hdr[0..8].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
    ext_hdr[8..16].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
    ext_hdr[16..20].copy_from_slice(&sym_count_u32.to_le_bytes());
    ext_hdr[20..24].copy_from_slice(&(NPKG_PROOF_ENTRY_BYTES as u32).to_le_bytes());
    ext_hdr[24..28].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    // ext_hdr[28..32] reserved_zero = 0
    ext_hdr[32..64].copy_from_slice(&proof_table_b3);
    out[512..576].copy_from_slice(&ext_hdr);
    let ext_hdr_b3 = compute_v3_ext_header_blake3(&ext_hdr);

    // Populate 512-byte base header [0..512)
    out[0..8].copy_from_slice(&NPKG_MAGIC_V3);
    out[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&sym_count_u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(payload_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text_bytes.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&witness_off.to_le_bytes());
    out[216..224].copy_from_slice(&witness_len.to_le_bytes());
    out[224..232].copy_from_slice(&approval_off.to_le_bytes());
    out[232..240].copy_from_slice(&approval_len.to_le_bytes());
    out[240..248].copy_from_slice(&total_file_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&approval_b3);
    out[448..480].copy_from_slice(&ext_hdr_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    // Self-verify structural invariants before returning!
    let _ = verify_npkg_v3_structural_bytes(&out)?;
    Ok(out)
}

fn make_flat_sym_entry(
    name: String,
    exec_offset: u32,
    size_bytes: u32,
    stack_bound_bytes: u32,
    isa: String,
) -> NpkgFlatSymbolEntry {
    crate::npkg_core::new_flat_symbol_entry_internal(name, exec_offset, size_bytes, stack_bound_bytes, isa)
}

fn make_fat_slice_record<'a>(
    isa_profile: NpkgCoreIsaProfile,
    payload_offset: u64,
    payload_size_bytes: u64,
    artifact_blake3: [u8; 32],
    payload_slice: &'a [u8],
) -> NpkgFatSliceRecord<'a> {
    crate::npkg_core::new_fat_slice_record_internal(
        isa_profile,
        payload_offset,
        payload_size_bytes,
        artifact_blake3,
        payload_slice,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_delta_export::encode_delta_from_text_export;
    use crate::lean_kernel_nostd::{checkpoint_base_env, BaseCheckpointRoots};
    use crate::pqc_lms::test_signer::TestLmsTree;
    use crate::pqc_lms::LmsTreeHeight;
    use alloc::collections::BTreeSet;
    use noble_pcc_elf_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, EM_RISCV, EM_X86_64, ET_DYN,
        EV_CURRENT,
    };

    fn build_minimal_prop_base_and_delta(
        symbol_theorems: &[&str],
    ) -> (BaseEnvCheckpoint, Vec<(String, Vec<u8>)>) {
        // Valid zero-axiom CIC base: `theorem NobleBaseId : ∀ (P : Prop), P -> P := fun P h => h`
        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
            "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint base env");
        let base_decl_names: BTreeSet<String> = ["NobleBaseId".to_owned()].into_iter().collect();

        let mut deltas = Vec::with_capacity(symbol_theorems.len());
        for &thm_name in symbol_theorems {
            // Simple dotted name `NobleSpec.<sym>` encoded as parent+child segments
            let parts: Vec<&str> = thm_name.split('.').collect();
            let mut full = String::from(base_ndjson);
            let mut prev_id: u32 = 0;
            let mut next_id: u32 = 10;
            for seg in &parts {
                full.push_str(&format!(
                    "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
                ));
                prev_id = next_id;
                next_id += 1;
            }
            full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
            full.push_str(&format!(
                "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
            ));
            let nld1 = encode_delta_from_text_export(
                &full,
                &base_decl_names,
                checkpoint.closure_blake3(),
            )
            .expect("encode NLD1 delta");
            deltas.push((thm_name.to_owned(), nld1));
        }

        (checkpoint, deltas)
    }

    fn make_mock_elf64_with_code(e_machine: u16, code: &[u8]) -> Vec<u8> {
        use noble_pcc_elf_core::elf64_loader::PF_R;
        let text_off = 4096usize;
        let mut buf = vec![0u8; text_off + code.len()];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_phoff
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

        // phdr[0]: RO PT_LOAD covering ELF header + phdrs
        let p0 = ELF64_EHDR_SIZE as usize;
        let ro_sz = (ELF64_EHDR_SIZE as usize + 2 * usize::from(ELF64_PHENTSIZE)) as u64;
        buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[p0 + 4..p0 + 8].copy_from_slice(&PF_R.to_le_bytes());
        buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
        buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
        buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

        // phdr[1]: RX PT_LOAD covering `code` at page 0x1000
        let p1 = p0 + usize::from(ELF64_PHENTSIZE);
        let clen = code.len() as u64;
        buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
        buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
        buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
        buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
        buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
        buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

        buf[text_off..text_off + code.len()].copy_from_slice(code);
        buf
    }

    fn make_mock_elf64_zero_phdr(e_machine: u16) -> Vec<u8> {
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        buf
    }

    #[test]
    fn npkg_v3_14_symbol_cold_load_replay_compromised_key_and_all_negative_controls() {
        let sym_names: [&str; 14] = [
            "noble_blake3_compress",
            "noble_chacha20_block",
            "noble_poly1305_mac",
            "noble_sha256_compress",
            "noble_sha512_compress",
            "noble_keccak_f1600",
            "noble_aes128_enc",
            "noble_ghash_mul",
            "noble_x25519_scalarmult",
            "noble_ed25519_verify",
            "noble_mlkem_ntt",
            "noble_mlkem_invntt",
            "noble_hkdf_expand",
            "noble_hmac_sha256",
        ];
        let root_names: Vec<String> = sym_names
            .iter()
            .map(|s| format!("NobleSpec.{s}_sound"))
            .collect();
        let root_refs: Vec<&str> = root_names.iter().map(String::as_str).collect();
        let (checkpoint, deltas) = build_minimal_prop_base_and_delta(&root_refs);

        let mut exec_text = Vec::new();
        for _ in 0..14 {
            exec_text.extend_from_slice(&[0x90u8, 0x90, 0x90, 0xc3]);
        }
        let payload = make_mock_elf64_with_code(EM_X86_64, &exec_text);
        let meta = br#"{"schema":"npkg-v3-metadata/v1","symbols":14}"#;
        let spec_id = *blake3::hash(b"noble-crypto-14-spec").as_bytes();
        let contract_id = *blake3::hash(b"noble-crypto-14-contract").as_bytes();
        let abi_id = *blake3::hash(b"noble-crypto-14-abi").as_bytes();

        let build_syms: Vec<NpkgV3BuildSymbol<'_>> = sym_names
            .iter()
            .enumerate()
            .map(|(i, &name)| NpkgV3BuildSymbol {
                name,
                exec_offset: (i as u32) * 4,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                spec_id: *blake3::hash(name.as_bytes()).as_bytes(),
                target_root: deltas[i].0.as_str(),
                nld1_bytes: deltas[i].1.as_slice(),
            })
            .collect();

        let npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: meta,
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &build_syms,
        })
        .expect("build 14-symbol .npkg v3");

        // Sign with a non-dev production LMS key
        let prod_tree = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x44u8; 16],
            [0x55u8; 32],
            &[0, 1],
        );
        let prod_pk = prod_tree.public_key();
        let structural = verify_npkg_v3_structural_bytes(&npkg_v3).expect("structural v3");
        let msg = structural.canonical_lms_signing_message_v3();
        let sig = prod_tree.sign(0, [0x77u8; 32], &msg);

        let expected_prop_ast = OptionBNoStdExprAst::ForallE {
            ty: alloc::boxed::Box::new(OptionBNoStdExprAst::Sort(0)),
            body: alloc::boxed::Box::new(OptionBNoStdExprAst::ForallE {
                ty: alloc::boxed::Box::new(OptionBNoStdExprAst::BVar(0)),
                body: alloc::boxed::Box::new(OptionBNoStdExprAst::BVar(1)),
            }),
        };
        let mut expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
        for &name in &sym_names {
            expected_stmts.insert(
                (NpkgCoreIsaProfile::X86_64Baseline.as_str().to_owned(), name.to_owned()),
                expected_prop_ast.clone(),
            );
        }

        let unbound_policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits: KernelCheckLimits::default_nostd(),
        };
        // Statement-bound only: `∀ P, P → P` says nothing about any symbol's bytes, so this
        // policy can replay but never admit (audit C2).
        let bound_policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&expected_stmts),
            symbol_bindings: None,
            limits: KernelCheckLimits::default_nostd(),
        };

        // 0. Unbound replay (`expected_statements: None`) MUST NEVER set admitted=true or spec_verified=true!
        let unbound_view = verify_npkg_v3_and_replay_nld1(
            &npkg_v3,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &unbound_policy,
        )
        .expect("unbound replay returns unadmitted view");
        assert!(!unbound_view.statement_bound());
        assert!(!unbound_view.admitted());
        assert!(!unbound_view.spec_verified());
        assert!(!unbound_view.independent_kernel_verified());
        // Admission without statements or bindings does not compile (see the
        // `NpkgV3AdmissionPolicy` docs); maps that miss a symbol fail at replay.
        let no_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
        let no_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
        let unbound_err = verify_npkg_v3_and_admit(
            &npkg_v3,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &checkpoint,
                expected_symbol_spec_ids: None,
                expected_statements: &no_stmts,
                symbol_bindings: &no_bindings,
                limits: KernelCheckLimits::default_nostd(),
            },
        )
        .expect_err("verify_npkg_v3_and_admit must reject statements that miss a symbol");
        assert!(unbound_err.message.contains("expected_statements"), "{unbound_err}");

        // 1. Statement-bound replay of all 14 symbols + cold-load replay latency. The theorems
        //    never mention the symbols' bytes, so the view is replayed but NOT spec-verified,
        //    and admission refuses it (audit C2; real code-bound admission is covered by
        //    `tests/npkg_v3_code_binding.rs`).
        let started = std::time::Instant::now();
        let replayed = verify_npkg_v3_and_replay_nld1(
            &npkg_v3,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &bound_policy,
        )
        .expect("valid statement-bound 14-symbol .npkg v3 must pass unconditional NLD1 replay");
        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
        assert!(replayed.statement_bound());
        assert!(replayed.authenticated());
        assert!(!replayed.code_bound());
        assert!(!replayed.spec_verified());
        assert!(!replayed.admitted());
        assert!(!replayed.independent_kernel_verified());
        assert_eq!(replayed.replayed_symbol_count(), 14);
        assert!(
            elapsed_ms < 250.0,
            "14-symbol cold-load replay unexpectedly slow: {elapsed_ms:.3} ms"
        );
        let not_code_bound = verify_npkg_v3_and_admit(
            &npkg_v3,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &checkpoint,
                expected_symbol_spec_ids: None,
                expected_statements: &expected_stmts,
                symbol_bindings: &no_bindings,
                limits: KernelCheckLimits::default_nostd(),
            },
        )
        .expect_err("admission must refuse theorems that are not bound to the symbol bytes");
        assert_eq!(not_code_bound.code, E_NPKG_V3_BINDING_REQUIRED);

        // A binding whose code def the delta never defines fails closed on the first symbol.
        let mut absent_code: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
        for &name in &sym_names {
            absent_code.insert(
                (NpkgCoreIsaProfile::X86_64Baseline.as_str().to_owned(), name.to_owned()),
                DeltaCodeBinding {
                    code_def: "NobleSpec.code".to_owned(),
                    code_layout: crate::option_b_dag::ByteListLayout::FlatU8,
                    meaning_closure_blake3: [0u8; 32],
                },
            );
        }
        let code_policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&expected_stmts),
            symbol_bindings: Some(&absent_code),
            limits: KernelCheckLimits::default_nostd(),
        };
        let absent_err = verify_npkg_v3_and_replay_nld1(
            &npkg_v3,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &code_policy,
        )
        .expect_err("missing code def must fail closed");
        assert_eq!(absent_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
        // Keyless mode with no exec-text/artifact pin is refused before any replay (audit H1).
        let keyless_err = verify_npkg_v3_and_admit(
            &npkg_v3,
            &NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: Some(spec_id),
                expected_exec_text_blake3: None,
                expected_artifact_blake3: None,
            },
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &checkpoint,
                expected_symbol_spec_ids: None,
                expected_statements: &expected_stmts,
                symbol_bindings: &absent_code,
                limits: KernelCheckLimits::default_nostd(),
            },
        )
        .expect_err("unauthenticated keyless admission must fail closed");
        assert_eq!(keyless_err.code, E_NPKG_V3_UNAUTHENTICATED);
        let replay_policy = bound_policy;

        // 2. Compromised-key forgery negative test (NPKGV3-CASE-02):
        //    Attacker possesses the REAL production LMS signing key, creates a forged .npkg v3
        //    whose embedded NLD1 proof points to a wrong/forged theorem root or tampered proof,
        //    and signs it with the VALID production key -> MUST FAIL CLOSED because CIC replay runs unconditionally!
        let mut forged_syms = build_syms.clone();
        forged_syms[0].target_root = "NobleSpec.forged_missing_theorem";
        let forged_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: meta,
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &forged_syms,
        })
        .expect("forged v3 structurally packs");
        let forged_struct = verify_npkg_v3_structural_bytes(&forged_npkg).expect("forged struct");
        let forged_sig = prod_tree.sign(1, [0x88u8; 32], &forged_struct.canonical_lms_signing_message_v3());
        let forged_err = verify_npkg_v3_and_replay_nld1(
            &forged_npkg,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &forged_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &replay_policy,
        )
        .unwrap_err();
        assert_eq!(forged_err.kind, NpkgV3ErrorKind::ReplayFailed);
        assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);

        // 3. Missing embedded NLD1 refused at producer AND loader (NPKGV3-CASE-01 / CASE-03)
        let mut empty_nld1_syms = build_syms.clone();
        empty_nld1_syms[13].nld1_bytes = &[];
        let pack_err = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: meta,
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &empty_nld1_syms,
        })
        .unwrap_err();
        assert_eq!(pack_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

        // 4. Dev CI LMS key rejected fail-closed in ProductionRelease profile (RELDEF-CASE-03)
        let mut dev_tree_i = [0u8; 16];
        for (i, b) in dev_tree_i.iter_mut().enumerate() {
            *b = ((i * 11 + 3) & 0xff) as u8;
        }
        let mut dev_seed = [0u8; 32];
        for (i, b) in dev_seed.iter_mut().enumerate() {
            *b = ((i * 17 + 5) & 0xff) as u8;
        }
        let all_leaves: [u32; 32] = core::array::from_fn(|i| i as u32);
        let dev_tree = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            dev_tree_i,
            dev_seed,
            &all_leaves,
        );
        let dev_pk = dev_tree.public_key();
        assert!(is_dev_ci_lms_pubkey(&dev_pk));
        let dev_sig = dev_tree.sign(0, [0x99u8; 32], &msg);
        let dev_err = verify_npkg_v3_and_replay_nld1(
            &npkg_v3,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &dev_pk,
                signature: &dev_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &replay_policy,
        )
        .unwrap_err();
        assert_eq!(dev_err.code, E_RELEASE_DEV_KEY_FORBIDDEN);

        // 5. Legacy v1/v2 unreplayed containers rejected with E_NPKG_LEGACY_UNREPLAYED_RETIRED
        let mut legacy_v1 = vec![0u8; 512];
        legacy_v1[0..8].copy_from_slice(&NPKG_MAGIC);
        legacy_v1[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
        assert_eq!(
            verify_npkg_v3_structural_bytes(&legacy_v1).unwrap_err().code,
            E_NPKG_LEGACY_UNREPLAYED_RETIRED
        );

        // 6. Default unreplayed refusal (E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT)
        assert_eq!(
            enforce_default_spec_verified_mode(ReleaseAdmissionMode::RequireSpecVerifiedReplay)
                .unwrap_err()
                .code,
            E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT
        );
        assert!(
            enforce_default_spec_verified_mode(ReleaseAdmissionMode::AllowUnreplayedAuthOnly)
                .is_ok()
        );
    }

    #[test]
    fn riscv64_npkg_v3_passes_and_rejects_cross_isa_x86_elf_and_misalignment() {
        let (checkpoint, deltas) = build_minimal_prop_base_and_delta(&["NobleSpec.rv64_fnv_sound"]);
        // 4-byte aligned RV64 NOP + RET (`addi x0, x0, 0`; `jalr x0, x1, 0`)
        let rv64_exec = [0x13u8, 0x00, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00];
        let rv64_elf = make_mock_elf64_with_code(EM_RISCV, &rv64_exec);
        let x86_elf = make_mock_elf64_with_code(EM_X86_64, &rv64_exec);

        let sym = NpkgV3BuildSymbol {
            name: "noble_fnv1a_rv64",
            exec_offset: 0,
            size_bytes: 8,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Riscv64,
            spec_id: [0x22u8; 32],
            target_root: deltas[0].0.as_str(),
            nld1_bytes: deltas[0].1.as_slice(),
        };
        let rv64_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x22u8; 32],
            contract_id: [0x33u8; 32],
            abi_id: [0x44u8; 32],
            metadata_bytes: br#"{"schema":"npkg-v3-rv64/v1"}"#,
            exec_text_bytes: &rv64_exec,
            payload_bytes: &rv64_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[sym.clone()],
        })
        .expect("valid riscv64 .npkg v3");

        // Audit F5: a single-architecture package maps unchanged (no copy) on its own
        // architecture and not at all on another one.
        let structure = verify_npkg_v3_structural_bytes(&rv64_npkg).expect("structural rv64");
        let image = structure
            .exec_image_for_arch(NpkgExecArch::Riscv64)
            .expect("riscv64 image");
        assert!(matches!(image, Cow::Borrowed(_)));
        assert_eq!(&*image, &rv64_exec[..]);
        let err = structure
            .exec_image_for_arch(NpkgExecArch::X86_64)
            .expect_err("no x86-64 code in a riscv64 package");
        assert_eq!(err.kind, NpkgV3ErrorKind::ExecArchAbsent);
        assert_eq!(err.code, E_NPKG_V3_EXEC_ARCH_ABSENT);

        let replay_policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits: KernelCheckLimits::default_nostd(),
        };
        let replayed = verify_npkg_v3_and_replay_nld1(
            &rv64_npkg,
            &NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: Some([0x22u8; 32]),
                expected_exec_text_blake3: None,
                expected_artifact_blake3: None,
            },
            &replay_policy,
        )
        .expect("riscv64 .npkg v3 replays");
        assert_eq!(replayed.replayed_symbols()[0].isa_profile(), NpkgCoreIsaProfile::Riscv64);
        // A spec_id pin names a specification, not bytes: the verdict is honestly unauthenticated.
        assert_eq!(replayed.auth_verdict(), &NpkgAuthVerdict::Unauthenticated);
        assert!(!replayed.authenticated() && !replayed.admitted());

        // Cross-ISA x86_64 ELF64 inside riscv64 container MUST fail closed (RV64-CASE-02)!
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x22u8; 32],
            contract_id: [0x33u8; 32],
            abi_id: [0x44u8; 32],
            metadata_bytes: br#"{"schema":"npkg-v3-rv64/v1"}"#,
            exec_text_bytes: &rv64_exec,
            payload_bytes: &x86_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[sym.clone()],
        })
        .is_err());

        // Misaligned 2-byte RV64 code slice MUST fail closed!
        let mut misaligned = sym;
        misaligned.size_bytes = 6;
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x22u8; 32],
            contract_id: [0x33u8; 32],
            abi_id: [0x44u8; 32],
            metadata_bytes: br#"{"schema":"npkg-v3-rv64/v1"}"#,
            exec_text_bytes: &rv64_exec,
            payload_bytes: &rv64_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[misaligned],
        })
        .is_err());
    }

    #[test]
    fn npkg_v3_rejects_overlapping_symbols_unverified_gaps_heterogeneous_isa_and_elf_wx_violations()
    {
        use noble_pcc_elf_core::elf64_loader::{EM_AARCH64, PF_R};
        let (_checkpoint, deltas) =
            build_minimal_prop_base_and_delta(&["NobleSpec.s0", "NobleSpec.s1"]);

        // 1. Overlapping symbol spans MUST fail closed.
        let exec_8 = [0x90u8, 0x90, 0x90, 0xc3, 0x90, 0x90, 0x90, 0xc3];
        let x86_elf_8 = make_mock_elf64_with_code(EM_X86_64, &exec_8);
        let overlap_syms = [
            NpkgV3BuildSymbol {
                name: "sym_a",
                exec_offset: 0,
                size_bytes: 6,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                spec_id: [0x11; 32],
                target_root: deltas[0].0.as_str(),
                nld1_bytes: deltas[0].1.as_slice(),
            },
            NpkgV3BuildSymbol {
                name: "sym_b",
                exec_offset: 4,
                size_bytes: 4,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                spec_id: [0x12; 32],
                target_root: deltas[1].0.as_str(),
                nld1_bytes: deltas[1].1.as_slice(),
            },
        ];
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_8,
            payload_bytes: &x86_elf_8,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &overlap_syms,
        })
        .is_err());

        // 2. Unverified executable gap byte (0xc3 RET) in x86_64 gap MUST fail closed!
        let dirty_gap_exec = [0x90u8, 0xc3, 0xc3, 0x90, 0x90, 0xc3];
        let x86_elf_dirty = make_mock_elf64_with_code(EM_X86_64, &dirty_gap_exec);
        let gap_syms = [
            NpkgV3BuildSymbol {
                name: "sym_a",
                exec_offset: 0,
                size_bytes: 2,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                spec_id: [0x11; 32],
                target_root: deltas[0].0.as_str(),
                nld1_bytes: deltas[0].1.as_slice(),
            },
            NpkgV3BuildSymbol {
                name: "sym_b",
                exec_offset: 4,
                size_bytes: 2,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                spec_id: [0x12; 32],
                target_root: deltas[1].0.as_str(),
                nld1_bytes: deltas[1].1.as_slice(),
            },
        ];
        let dirty_err = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &dirty_gap_exec,
            payload_bytes: &x86_elf_dirty,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gap_syms,
        })
        .expect_err("unverified 0xc3 byte in gap must fail closed");
        assert_eq!(dirty_err.code, E_NPKG_V3_PROOF_TAMPERED);

        // Clean 0x90/0xCC/0x00 gap on x86_64 passes!
        let clean_gap_exec = [0x90u8, 0xc3, 0xcc, 0x90, 0x90, 0xc3, 0x00, 0xcc];
        let x86_elf = make_mock_elf64_with_code(EM_X86_64, &clean_gap_exec);
        let a64_elf = make_mock_elf64_with_code(EM_AARCH64, &clean_gap_exec);
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &clean_gap_exec,
            payload_bytes: &x86_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gap_syms,
        })
        .is_ok());

        // 3. Heterogeneous ISA profiles inside SingleIsa MUST fail closed!
        let hetero_syms = [
            gap_syms[0].clone(),
            NpkgV3BuildSymbol {
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                ..gap_syms[1].clone()
            },
        ];
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &clean_gap_exec,
            payload_bytes: &x86_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &hetero_syms,
        })
        .is_err());

        // 4. Cross-ISA AArch64 ELF64 inside x86_64 SingleIsa MUST fail closed!
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &clean_gap_exec,
            payload_bytes: &a64_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gap_syms,
        })
        .is_err());

        // 5. ELF64 payload with PF_W | PF_X PT_LOAD MUST fail closed (W^X violation)!
        let mut wx_elf = make_mock_elf64_zero_phdr(EM_X86_64);
        wx_elf.resize(64 + 56, 0);
        wx_elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff = 64
        wx_elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
        // PT_LOAD with PF_R | PF_W | PF_X
        wx_elf[64..68].copy_from_slice(&PT_LOAD.to_le_bytes());
        wx_elf[68..72].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
        wx_elf[72..80].copy_from_slice(&0u64.to_le_bytes()); // p_offset
        wx_elf[80..88].copy_from_slice(&0x1000u64.to_le_bytes()); // p_vaddr
        wx_elf[88..96].copy_from_slice(&0x1000u64.to_le_bytes()); // p_paddr
        wx_elf[96..104].copy_from_slice(&64u64.to_le_bytes()); // p_filesz
        wx_elf[104..112].copy_from_slice(&64u64.to_le_bytes()); // p_memsz
        wx_elf[112..120].copy_from_slice(&4096u64.to_le_bytes()); // p_align
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &clean_gap_exec,
            payload_bytes: &wx_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gap_syms,
        })
        .is_err());

        // 6. CRITICAL-1: 0-PHDR ELF64 payload and arbitrary non-ELF payload != exec_text MUST fail!
        let zero_ph_elf = make_mock_elf64_zero_phdr(EM_X86_64);
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &clean_gap_exec,
            payload_bytes: &zero_ph_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gap_syms,
        })
        .is_err());
        assert!(build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &clean_gap_exec,
            payload_bytes: b"unrelated-arbitrary-payload",
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gap_syms,
        })
        .is_err());
    }

    #[test]
    fn critical1_npkg_v3_exec_text_vs_elf64_payload_split_brain_rejected_fail_closed() {
        // Reproduce the exact N2 audit CRITICAL-1 split-brain attack:
        // Build a completely valid `.npkg v3` with honest `exec_text_slice` + honest `NLD1` proof,
        // then swap `payload_slice` in-place to a W^X-clean malicious ELF64 with DIFFERENT
        // executable code (`0xcc; 0xeb; 0xfe; 0xc3`), recompute `payload_blake3`, `artifact_blake3`,
        // and `header_blake3`, and assert BOTH `verify_npkg_v3_structural_bytes` AND
        // `verify_npkg_v3_and_replay_nld1` reject it fail-closed!
        let (checkpoint, deltas) = build_minimal_prop_base_and_delta(&["NobleSpec.split_brain"]);
        let honest_code = [0x90u8, 0x90, 0x90, 0xc3];
        let malicious_code = [0xccu8, 0xeb, 0xfe, 0xc3];
        let honest_elf = make_mock_elf64_with_code(EM_X86_64, &honest_code);
        let malicious_elf = make_mock_elf64_with_code(EM_X86_64, &malicious_code);
        assert_eq!(honest_elf.len(), malicious_elf.len());

        let sym = NpkgV3BuildSymbol {
            name: "noble_split_target",
            exec_offset: 0,
            size_bytes: honest_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: [0xaa; 32],
            target_root: deltas[0].0.as_str(),
            nld1_bytes: deltas[0].1.as_slice(),
        };
        let mut forged = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0xaa; 32],
            contract_id: [0xbb; 32],
            abi_id: [0xcc; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &honest_code,
            payload_bytes: &honest_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[sym],
        })
        .expect("honest .npkg v3 builds");

        // Perform the exact split-brain swap in-place on `forged`, updating all header hashes.
        let payload_off = u64::from_le_bytes(forged[176..184].try_into().unwrap()) as usize;
        let payload_len = u64::from_le_bytes(forged[184..192].try_into().unwrap()) as usize;
        assert_eq!(payload_len, malicious_elf.len());
        forged[payload_off..payload_off + payload_len].copy_from_slice(&malicious_elf);
        let mal_b3 = *blake3::hash(&malicious_elf).as_bytes();
        forged[112..144].copy_from_slice(&mal_b3); // artifact_blake3
        forged[320..352].copy_from_slice(&mal_b3); // payload_blake3
        let new_hdr_b3 = *blake3::hash(&forged[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        forged[480..512].copy_from_slice(&new_hdr_b3);

        // 1. Structural verifier MUST reject split-brain fail-closed with ArtifactBindingMismatch!
        let err = verify_npkg_v3_structural_bytes(&forged)
            .expect_err("split-brain ELF64 payload swap MUST be rejected structurally");
        assert_eq!(err.kind, NpkgV3ErrorKind::ArtifactBindingMismatch);
        assert_eq!(err.code, E_NPKG_V3_ARTIFACT_BINDING_MISMATCH);

        // 2. Even if an attacker pins the swapped artifact_blake3 + honest exec_text_blake3,
        //    replay & admission MUST STILL reject fail-closed!
        let policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits: KernelCheckLimits::default_nostd(),
        };
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(*blake3::hash(&honest_code).as_bytes()),
            expected_artifact_blake3: Some(mal_b3),
        };
        let replay_err = verify_npkg_v3_and_replay_nld1(&forged, &auth, &policy)
            .expect_err("split-brain container MUST fail replay");
        assert_eq!(replay_err.code, E_NPKG_V3_ARTIFACT_BINDING_MISMATCH);
    }

    #[test]
    fn blocking3_pt_dynamic_closed_allowlist_rejects_dt_audit_auxiliary_and_multi_pf_x() {
        const PF_R: u32 = 4;
        let code = [0x90u8, 0x90, 0x90, 0xc3];

        // Build an ET_DYN ELF64 with 1 RX PT_LOAD (at 0x1000), 1 RW PT_LOAD (at 0x2000)
        // carrying PT_DYNAMIC entries, and test both allowlisted inert tags and forbidden DSO tags.
        let build_dyn_elf = |entries: &[(i64, u64)]| -> Vec<u8> {
            let dyn_len = (entries.len() * 16) as u64;
            let mut elf = vec![0u8; 0x2000 + dyn_len as usize];
            elf[0..4].copy_from_slice(b"\x7fELF");
            elf[4] = 2; // ELFCLASS64
            elf[5] = 1; // ELFDATA2LSB
            elf[6] = 1; // EV_CURRENT
            elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
            elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
            elf[20..24].copy_from_slice(&1u32.to_le_bytes());
            elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
            elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
            elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
            elf[56..58].copy_from_slice(&3u16.to_le_bytes()); // e_phnum = 3

            let write_phdr = |buf: &mut [u8],
                              idx: usize,
                              p_type: u32,
                              p_flags: u32,
                              off: u64,
                              vaddr: u64,
                              sz: u64,
                              align: u64| {
                let p = 64 + idx * 56;
                buf[p..p + 4].copy_from_slice(&p_type.to_le_bytes());
                buf[p + 4..p + 8].copy_from_slice(&p_flags.to_le_bytes());
                buf[p + 8..p + 16].copy_from_slice(&off.to_le_bytes());
                buf[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
                buf[p + 24..p + 32].copy_from_slice(&vaddr.to_le_bytes());
                buf[p + 32..p + 40].copy_from_slice(&sz.to_le_bytes());
                buf[p + 40..p + 48].copy_from_slice(&sz.to_le_bytes());
                buf[p + 48..p + 56].copy_from_slice(&align.to_le_bytes());
            };
            write_phdr(
                &mut elf,
                0,
                PT_LOAD,
                PF_R | PF_X,
                0x1000,
                0x1000,
                code.len() as u64,
                0x1000,
            );
            write_phdr(
                &mut elf,
                1,
                PT_LOAD,
                PF_R | PF_W,
                0x2000,
                0x2000,
                dyn_len,
                0x1000,
            );
            write_phdr(
                &mut elf,
                2,
                PT_DYNAMIC,
                PF_R | PF_W,
                0x2000,
                0x2000,
                dyn_len,
                8,
            );
            elf[0x1000..0x1000 + code.len()].copy_from_slice(&code);
            for (i, &(tag, val)) in entries.iter().enumerate() {
                let o = 0x2000 + i * 16;
                elf[o..o + 8].copy_from_slice(&(tag as u64).to_le_bytes());
                elf[o + 8..o + 16].copy_from_slice(&val.to_le_bytes());
            }
            elf
        };

        // 1. Strictly inert symbol/hash metadata tags MUST pass.
        let clean_elf = build_dyn_elf(&[
            (5, 0x2000),           // DT_STRTAB
            (6, 0x2000),           // DT_SYMTAB
            (10, 16),              // DT_STRSZ
            (11, 24),              // DT_SYMENT == 24
            (0x6fff_fef5, 0x2000), // DT_GNU_HASH
            (0, 0),                // DT_NULL
        ]);
        let rx = verify_v3_elf64_payload_for_isa(
            &clean_elf,
            NpkgElfKind::Dyn,
            NpkgCoreIsaProfile::X86_64Baseline,
        )
        .expect("allowlisted inert PT_DYNAMIC metadata MUST pass");
        assert_eq!(rx.as_slice(), &code);

        // 2. Every DSO-loading / audit / rpath / flags / version tag MUST fail closed.
        for &(label, bad_tag, bad_val) in &[
            ("DT_AUDIT", 0x6fff_fefc_i64, 1u64),
            ("DT_DEPAUDIT", 0x6fff_fefb_i64, 1u64),
            ("DT_AUXILIARY", 0x7fff_fffd_i64, 1u64),
            ("DT_FILTER", 0x7fff_ffff_i64, 1u64),
            ("DT_RPATH", 15_i64, 1u64),
            ("DT_RUNPATH", 29_i64, 1u64),
            ("DT_FLAGS", 30_i64, 0u64),
            ("DT_FLAGS_1", 0x6fff_fffb_i64, 0u64),
            ("DT_VERNEED", 0x6fff_fffe_i64, 0x2000u64),
            ("DT_SYMENT_BAD_SIZE", 11_i64, 16u64),
        ] {
            let bad_elf = build_dyn_elf(&[(bad_tag, bad_val), (0, 0)]);
            let err = verify_v3_elf64_payload_for_isa(
                &bad_elf,
                NpkgElfKind::Dyn,
                NpkgCoreIsaProfile::X86_64Baseline,
            )
            .expect_err(&format!("{label} in PT_DYNAMIC MUST fail closed"));
            assert_eq!(err.kind, NpkgV3ErrorKind::StructuralInvalid);
        }

        // 3. Multiple PF_X PT_LOAD segments MUST fail closed (pf_x_count == 1 required).
        let mut multi_rx = vec![0u8; 0x3000 + code.len()];
        multi_rx[0..4].copy_from_slice(b"\x7fELF");
        multi_rx[4] = 2;
        multi_rx[5] = 1;
        multi_rx[6] = 1;
        multi_rx[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        multi_rx[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        multi_rx[20..24].copy_from_slice(&1u32.to_le_bytes());
        multi_rx[32..40].copy_from_slice(&64u64.to_le_bytes());
        multi_rx[52..54].copy_from_slice(&64u16.to_le_bytes());
        multi_rx[54..56].copy_from_slice(&56u16.to_le_bytes());
        multi_rx[56..58].copy_from_slice(&2u16.to_le_bytes());
        for (idx, addr) in [(0usize, 0x1000u64), (1usize, 0x3000u64)] {
            let p = 64 + idx * 56;
            multi_rx[p..p + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
            multi_rx[p + 4..p + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
            multi_rx[p + 8..p + 16].copy_from_slice(&addr.to_le_bytes());
            multi_rx[p + 16..p + 24].copy_from_slice(&addr.to_le_bytes());
            multi_rx[p + 24..p + 32].copy_from_slice(&addr.to_le_bytes());
            multi_rx[p + 32..p + 40].copy_from_slice(&(code.len() as u64).to_le_bytes());
            multi_rx[p + 40..p + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
            multi_rx[p + 48..p + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            multi_rx[addr as usize..addr as usize + code.len()].copy_from_slice(&code);
        }
        let err = verify_v3_elf64_payload_for_isa(
            &multi_rx,
            NpkgElfKind::Dyn,
            NpkgCoreIsaProfile::X86_64Baseline,
        )
        .expect_err("multiple PF_X PT_LOAD segments MUST fail closed");
        assert_eq!(err.kind, NpkgV3ErrorKind::StructuralInvalid);
    }
}
