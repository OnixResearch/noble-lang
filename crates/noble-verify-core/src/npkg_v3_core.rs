#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX `.npkg` v3 Container, Mandatory Embedded `NLD1`
//! Proof-Table, Unconditional `NoStdLeanKernel` CIC Replay, Legacy Unreplayed Retirement,
//! and Production Dev-Key Firewall (`r[NPKGV3-WIRE-01]`, `r[NPKGV3-LOADER-01]`,
//! `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`, `r[RV64-NPKG-01]`).

use alloc::{
    borrow::{Cow, ToOwned},
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::{fmt, ops::Range};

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
    validate_npkg_v3_section_layout, validate_single_executable_container_magic,
    verify_npkg_v3_custody_and_binding_counts, CoreNpkgCustodyProfile, NpkgV3CoreError,
    NpkgV3CustodyBindingError, NpkgV3ProofEntryGeom, NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3,
    NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
use noble_pcc_elf_core::wx_hotswap_core::{wx_seal_rx_after_verify, WxHotswapError, WxPageSlot};

use crate::binary_delta_export::{decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES};
use crate::lean_kernel_nostd::{
    BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaCodeBinding, DeltaVerifyPolicy,
    KernelCheckLimits, E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED,
    E_DELTA_MEANING_CLOSURE_MISMATCH,
};
use crate::npkg_core::{
    NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NpkgFatSliceRecord,
    NpkgFlatSymbolEntry, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC, NPKG_FLAG_HAS_APPROVAL,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_KNOWN_FLAGS_MASK, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_MAX_FILE_BYTES,
    NPKG_MAX_METADATA_BYTES, NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE,
    NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX, NPKG_VERSION, NPKG_VERSION_V2,
};
use crate::option_b_dag::OptionBNoStdExprAst;
use crate::ports::{ExecMemoryError, ExecMemoryPort, NoStdLeanKernel, SealedExecRegion};
use crate::pqc_lms::{
    ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature,
    LmsPublicKey, LmsSignature,
};

pub const NPKG_V3_HEADER_SIZE_USIZE: usize = NPKG_V3_HEADER_SIZE as usize;
pub const NPKG_V3_KNOWN_FLAGS_MASK: u32 = NPKG_KNOWN_FLAGS_MASK | NPKG_FLAG_HAS_PROOF_TABLE;
pub const NPKG_V3_EXT_HEADER_DIGEST_DOMAIN: &str = "noble-npkg-v3-ext-hdr/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V3: &str = "noble-lms-npkg/v3";
pub const NPKG_V3_TARGET_ROOT_MAX: usize = 64;

/// Exact BLAKE3-256 of the deterministic dev/CI `LMS_SHAKE_M32_H5` 56-byte public key.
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
pub const E_NPKG_V3_BINDING_REQUIRED: &str = "E_NPKG_V3_BINDING_REQUIRED";
pub const E_NPKG_V3_CODE_BINDING_MISMATCH: &str = "E_NPKG_V3_CODE_BINDING_MISMATCH";
pub const E_NPKG_V3_CODE_NOT_REFERENCED: &str = "E_NPKG_V3_CODE_NOT_REFERENCED";
pub const E_NPKG_V3_MEANING_CLOSURE_MISMATCH: &str = "E_NPKG_V3_MEANING_CLOSURE_MISMATCH";
pub const E_NPKG_V3_UNAUTHENTICATED: &str = "E_NPKG_V3_UNAUTHENTICATED";
pub const E_NPKG_V3_LMS_SIGNATURE_INVALID: &str = "E_NPKG_V3_LMS_SIGNATURE_INVALID";
pub const E_NPKG_V3_EXEC_ARCH_ABSENT: &str = "E_NPKG_V3_EXEC_ARCH_ABSENT";
pub const E_NPKG_V3_STRUCTURAL_INVALID: &str = "E_NPKG_V3_STRUCTURAL_INVALID";
pub const E_RELEASE_DEV_KEY_FORBIDDEN: &str = "E_RELEASE_DEV_KEY_FORBIDDEN";
pub const E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: &str =
    "E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT";
pub const E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT: &str =
    "E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT";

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
    IntegrityOnlyNotIsaRefinement,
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
            Self::IntegrityOnlyNotIsaRefinement => E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofSemanticsClass {
    IsaRefinement,
    IntegrityByteBindingOnly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3Error {
    pub kind: NpkgV3ErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl NpkgV3Error {
    pub fn new(kind: NpkgV3ErrorKind, message: impl Into<String>) -> Self {
        Self { kind, code: kind.code(), message: message.into() }
    }
}

impl fmt::Display for NpkgV3Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NpkgV3Error {}

#[inline]
fn fail<T>(kind: NpkgV3ErrorKind, msg: impl Into<String>) -> Result<T, NpkgV3Error> {
    Err(NpkgV3Error::new(kind, msg))
}

#[inline]
fn struct_err<T>(msg: impl Into<String>) -> Result<T, NpkgV3Error> {
    fail(NpkgV3ErrorKind::StructuralInvalid, msg)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseKeyCustodyProfile {
    ProductionRelease,
    DevTestOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseAdmissionMode {
    RequireSpecVerifiedReplay,
    AllowUnreplayedAuthOnly,
}

pub fn is_dev_ci_lms_pubkey_bytes(pubkey_bytes_56: &[u8]) -> bool {
    crate::pqc_lms::is_dev_ci_lms_pubkey_bytes(pubkey_bytes_56)
}
pub fn is_dev_ci_hss_pubkey_bytes(pubkey_bytes_60: &[u8]) -> bool {
    crate::pqc_lms::is_dev_ci_hss_pubkey_bytes(pubkey_bytes_60)
}
pub fn is_dev_ci_lms_pubkey(pubkey: &LmsPublicKey) -> bool {
    is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pubkey: &HssPublicKey) -> bool {
    is_dev_ci_hss_pubkey_bytes(&pubkey.to_bytes())
}

fn custody_profile_to_core(profile: ReleaseKeyCustodyProfile) -> CoreNpkgCustodyProfile {
    match profile {
        ReleaseKeyCustodyProfile::ProductionRelease => CoreNpkgCustodyProfile::Production,
        ReleaseKeyCustodyProfile::DevTestOnly => CoreNpkgCustodyProfile::DevTestOnly,
    }
}

fn auth_custody_and_dev_key(auth: &NpkgV3Auth<'_>) -> (CoreNpkgCustodyProfile, bool) {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => (CoreNpkgCustodyProfile::Production, false),
        NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature: _, custody }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey, signature: _, custody } => {
            (custody_profile_to_core(*custody), is_dev_ci_lms_pubkey(pubkey))
        }
        NpkgV3Auth::PinnedHssSignatureV3 { pubkey, signature: _, custody } => {
            (custody_profile_to_core(*custody), is_dev_ci_hss_pubkey(pubkey))
        }
    }
}

fn map_custody_binding_err(err: NpkgV3CustodyBindingError) -> NpkgV3Error {
    let (kind, msg) = match err {
        NpkgV3CustodyBindingError::LegacyContainerRetired => (
            NpkgV3ErrorKind::LegacyUnreplayedRetired,
            "legacy .npkg v1/v2 container is retired in production v3 admission",
        ),
        NpkgV3CustodyBindingError::UnsupportedFutureVersion => (
            NpkgV3ErrorKind::StructuralInvalid,
            "unsupported .npkg container version (expected v3)",
        ),
        NpkgV3CustodyBindingError::DevKeyForbiddenInProduction => (
            NpkgV3ErrorKind::DevKeyForbidden,
            "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in production release profiles",
        ),
        NpkgV3CustodyBindingError::EmptyExecSymbols => (
            NpkgV3ErrorKind::MissingEmbeddedNld1,
            ".npkg v3 admission requires at least one exported executable symbol",
        ),
        NpkgV3CustodyBindingError::InsufficientStatements => (
            NpkgV3ErrorKind::UnboundStatement,
            ".npkg v3 admission requires consumer expected_statements covering every exported symbol",
        ),
        NpkgV3CustodyBindingError::InsufficientCodeBindings => (
            NpkgV3ErrorKind::BindingRequired,
            ".npkg v3 admission requires consumer symbol_bindings covering every exported symbol",
        ),
    };
    NpkgV3Error::new(kind, msg)
}

pub fn enforce_release_lms_key_custody(
    pubkey: &LmsPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> Result<(), NpkgV3Error> {
    if matches!(profile, ReleaseKeyCustodyProfile::ProductionRelease) && is_dev_ci_lms_pubkey(pubkey) {
        return Err(map_custody_binding_err(NpkgV3CustodyBindingError::DevKeyForbiddenInProduction));
    }
    Ok(())
}

pub fn enforce_release_hss_key_custody(
    pubkey: &HssPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> Result<(), NpkgV3Error> {
    enforce_release_lms_key_custody(pubkey.top_pk(), profile)
}

pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), NpkgV3Error> {
    validate_single_executable_container_magic(bytes).map_err(|_| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "E_SECONDARY_CONTAINER_FORBIDDEN: only .npkg v3 (NPKG\\x03\\x00\\x00\\x00) is permitted as an executable container",
        )
    })
}

pub fn reject_legacy_v1_v2_container(npkg_bytes: &[u8]) -> Result<(), NpkgV3Error> {
    if npkg_bytes.len() >= 12 {
        let magic = &npkg_bytes[0..8];
        let version = read_u32_le(npkg_bytes, 8).unwrap_or(0);
        if (magic == NPKG_MAGIC && version == NPKG_VERSION)
            || (magic == NPKG_MAGIC_V2 && version == NPKG_VERSION_V2)
        {
            return fail(
                NpkgV3ErrorKind::LegacyUnreplayedRetired,
                format!("legacy .npkg v{version} unreplayed container is retired in production v3 loaders"),
            );
        }
    }
    Ok(())
}

pub fn enforce_default_spec_verified_mode(mode: ReleaseAdmissionMode) -> Result<(), NpkgV3Error> {
    match mode {
        ReleaseAdmissionMode::RequireSpecVerifiedReplay => fail(
            NpkgV3ErrorKind::UnreplayedForbiddenByDefault,
            "unreplayed authentication is forbidden by default; supply embedded .npkg v3 / sidecar NLD1 proofs",
        ),
        ReleaseAdmissionMode::AllowUnreplayedAuthOnly => Ok(()),
    }
}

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

pub fn canonical_npkg_lms_signing_message_v3(inputs: &NpkgLmsSigningInputsV3) -> Vec<u8> {
    let NpkgLmsSigningInputsV3 {
        spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
        symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3, layout, elf_kind,
        version, verification_depth,
    } = *inputs;
    let mut msg = Vec::with_capacity(360);
    msg.extend_from_slice(NPKG_LMS_SIGNING_DOMAIN_V3.as_bytes());
    msg.push(0u8);
    for digest in [
        spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
        symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgV3Auth<'a> {
    ProofReplayWithOptionalPins {
        expected_spec_id: Option<[u8; 32]>,
        expected_exec_text_blake3: Option<[u8; 32]>,
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    PinnedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedHssSignatureV3 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
        custody: ReleaseKeyCustodyProfile,
    },
}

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
            spec_id: self.spec_id, contract_id: self.contract_id, abi_id: self.abi_id,
            artifact_blake3: self.artifact_blake3, exec_text_blake3: self.exec_text_blake3,
            metadata_blake3: self.metadata_blake3, symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3, approval_blake3: self.approval_blake3,
            proof_table_blake3: self.proof_table_blake3, layout: self.layout,
            elf_kind: self.elf_kind, version: self.version,
            verification_depth: self.verification_depth,
        }
    }

    pub fn canonical_lms_signing_message_v3(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message_v3(&self.lms_signing_inputs_v3())
    }

    pub fn canonical_embedded_lms_signing_message_v3(&self) -> Vec<u8> {
        let mut inputs = self.lms_signing_inputs_v3();
        inputs.approval_blake3 = *blake3::hash(b"").as_bytes();
        canonical_npkg_lms_signing_message_v3(&inputs)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgExecArch {
    X86_64,
    Aarch64,
    Riscv64,
}

impl NpkgExecArch {
    pub const fn native() -> Option<Self> {
        if cfg!(target_arch = "x86_64") { Some(Self::X86_64) }
        else if cfg!(target_arch = "aarch64") { Some(Self::Aarch64) }
        else if cfg!(target_arch = "riscv64") { Some(Self::Riscv64) }
        else { None }
    }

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

    pub const fn trap_fill_byte(self) -> u8 {
        match self { Self::X86_64 => 0xCC, Self::Aarch64 | Self::Riscv64 => 0x00 }
    }

    pub const fn as_str(self) -> &'static str {
        match self { Self::X86_64 => "x86_64", Self::Aarch64 => "aarch64", Self::Riscv64 => "riscv64" }
    }
}

fn sym_rx_range(sym: &NpkgFlatSymbolEntry, max_len: usize) -> Result<Range<usize>, NpkgV3Error> {
    let start = usize::try_from(sym.exec_offset()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym offset overflow"))?;
    let len = usize::try_from(sym.size_bytes()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym size overflow"))?;
    let end = start.checked_add(len).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym end overflow"))?;
    if end > max_len {
        return struct_err(format!("sym `{}` RX bytes OOB", sym.name()));
    }
    Ok(start..end)
}

impl<'a> NpkgV3StructuralView<'a> {
    pub fn exec_image_for_arch(&self, arch: NpkgExecArch) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        let (mut has_arch, mut all_arch) = (false, true);
        for sym in &self.symbols {
            if NpkgExecArch::of_profile(resolve_symbol_isa_profile(sym.isa())?) == Some(arch) {
                has_arch = true;
            } else {
                all_arch = false;
            }
        }
        if !has_arch {
            return fail(NpkgV3ErrorKind::ExecArchAbsent, format!("no exported symbol in this .npkg v3 is `{}` code", arch.as_str()));
        }
        if all_arch {
            return Ok(Cow::Borrowed(self.exec_text_slice));
        }
        let mut image = vec![arch.trap_fill_byte(); self.exec_text_slice.len()];
        for sym in &self.symbols {
            if NpkgExecArch::of_profile(resolve_symbol_isa_profile(sym.isa())?) != Some(arch) {
                continue;
            }
            let r = sym_rx_range(sym, self.exec_text_slice.len())?;
            image[r.clone()].copy_from_slice(&self.exec_text_slice[r]);
        }
        Ok(Cow::Owned(image))
    }

    pub fn native_exec_image(&self) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        let arch = NpkgExecArch::native().ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::ExecArchAbsent, "this build target has no native .npkg v3 code architecture")
        })?;
        self.exec_image_for_arch(arch)
    }
}

#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub expected_statements: Option<&'a BTreeMap<(String, String), OptionBNoStdExprAst>>,
    pub symbol_bindings: Option<&'a BTreeMap<(String, String), DeltaCodeBinding>>,
    pub limits: KernelCheckLimits,
}

/// Consumer policy for `.npkg` v3 ADMISSION (audit findings C1/C2, enforced at compile time).
///
/// ```compile_fail,E0063
/// # use noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy;
/// # fn f(c: &noble_verify_core::BaseEnvCheckpoint,
/// #      s: &std::collections::BTreeMap<(String, String), noble_verify_core::OptionBNoStdExprAst>) {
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
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: c,
///     expected_symbol_spec_ids: None,
///     expected_statements: s,
///     symbol_bindings: None,
///     limits: noble_verify_core::KernelCheckLimits::default_nostd(),
/// };
/// # }
/// ```
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub expected_statements: &'a BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: KernelCheckLimits,
}

impl<'a> NpkgV3AdmissionPolicy<'a> {
    pub const fn replay_policy(&self) -> NpkgV3ReplayPolicy<'a> {
        let Self { base_checkpoint, expected_symbol_spec_ids, expected_statements, symbol_bindings, limits } = *self;
        NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements: Some(expected_statements),
            symbol_bindings: Some(symbol_bindings),
            limits,
        }
    }
}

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

/// Sealed, private-constructor `.npkg` v3 replay witness (zero `Deserialize`, zero `Default`).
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

fn read_arr<const N: usize>(bytes: &[u8], off: usize, ctx: &'static str) -> Result<[u8; N], NpkgV3Error> {
    let end = off.checked_add(N).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "header offset overflow"))?;
    let s = bytes.get(off..end).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, ctx))?;
    let mut out = [0u8; N];
    out.copy_from_slice(s);
    Ok(out)
}
fn read_arr_8(bytes: &[u8], off: usize) -> Result<[u8; 8], NpkgV3Error> { read_arr(bytes, off, "truncated .npkg v3 header") }
fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], NpkgV3Error> { read_arr(bytes, off, "truncated .npkg v3 header") }
fn read_arr_64(bytes: &[u8], off: usize) -> Result<[u8; 64], NpkgV3Error> { read_arr(bytes, off, "truncated .npkg v3 ext header") }
fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, NpkgV3Error> {
    read_u32_le(bytes, off).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated u32"))
}
fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, NpkgV3Error> {
    read_u64_le(bytes, off).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated u64"))
}
fn checked_slice<'a>(bytes: &'a [u8], off: u64, len: u64, name: &'static str) -> Result<&'a [u8], NpkgV3Error> {
    crate::npkg_core::checked_slice_with(bytes, off, len, name, |m| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, m))
}
fn decode_nul_padded(slice: &[u8], field: &'static str) -> Result<String, NpkgV3Error> {
    crate::npkg_core::decode_nul_padded_with(slice, field, |m| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, m))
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
        | NpkgV3CoreError::Riscv64CodeMisaligned
        | NpkgV3CoreError::SecondaryContainerForbidden
        | NpkgV3CoreError::TruncatedDepTableHeader
        | NpkgV3CoreError::BadDepTableMagic
        | NpkgV3CoreError::NonZeroDepTableReserved
        | NpkgV3CoreError::DepCountExceedsMax
        | NpkgV3CoreError::DepTableLenMismatch => NpkgV3ErrorKind::StructuralInvalid,
    };
    NpkgV3Error::new(kind, format!("{context} ({err:?})"))
}

fn verify_v3_zero_gaps(buf: &[u8], regions: &mut [(usize, usize, &'static str)]) -> Result<(), NpkgV3Error> {
    crate::npkg_core::verify_zero_gaps_with(
        buf,
        regions,
        |prev, name| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("regions `{prev}` and `{name}` overlap")),
        |trailing, b, off| {
            let lbl = if trailing { "non-zero trailing padding byte" } else { "non-zero padding byte" };
            NpkgV3Error::new(NpkgV3ErrorKind::ProofTampered, format!("{lbl} 0x{b:02x} at offset {off}"))
        },
    )
}

fn resolve_symbol_isa_profile(raw_isa: &str) -> Result<NpkgCoreIsaProfile, NpkgV3Error> {
    if let Some(exact) = NpkgCoreIsaProfile::parse_strict(raw_isa) {
        return Ok(exact);
    }
    if raw_isa == "x86_64" || raw_isa.starts_with("x86_64+") {
        return Ok(if raw_isa.contains("avx512") { NpkgCoreIsaProfile::X86_64Avx512Vl }
                  else if raw_isa.contains("avx2") { NpkgCoreIsaProfile::X86_64Avx2 }
                  else { NpkgCoreIsaProfile::X86_64Baseline });
    }
    if raw_isa == "aarch64" || raw_isa.starts_with("aarch64+") {
        return Ok(NpkgCoreIsaProfile::Aarch64Neon);
    }
    if raw_isa == "riscv64" || raw_isa.starts_with("riscv64+") || raw_isa.starts_with("riscv64-") {
        return Ok(NpkgCoreIsaProfile::Riscv64);
    }
    struct_err(format!("unsupported .npkg v3 symbol ISA `{raw_isa}`"))
}

/// Parses and structurally verifies an `.npkg` v3 container strictly in memory (`#![no_std]`).
pub fn verify_npkg_v3_structural_bytes<'a>(
    npkg_bytes: &'a [u8],
) -> Result<NpkgV3StructuralView<'a>, NpkgV3Error> {
    reject_legacy_v1_v2_container(npkg_bytes)?;
    if npkg_bytes.len() < NPKG_V3_HEADER_SIZE_USIZE {
        return struct_err(format!("input {} B < {NPKG_V3_HEADER_SIZE_USIZE} B .npkg v3 header", npkg_bytes.len()));
    }
    let file_len_u64 = u64::try_from(npkg_bytes.len()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "file length overflows u64"))?;
    if file_len_u64 > NPKG_MAX_FILE_BYTES {
        return struct_err(format!("file {file_len_u64} B > max {NPKG_MAX_FILE_BYTES} B"));
    }

    let magic = read_arr_8(npkg_bytes, 0)?;
    let version = hdr_u32(npkg_bytes, 8)?;
    if magic != NPKG_MAGIC_V3 || version != NPKG_VERSION_V3 {
        return struct_err(format!("expected .npkg v3 magic/version, got version={version}"));
    }
    let flags = hdr_u32(npkg_bytes, 12)?;
    if (flags & !NPKG_V3_KNOWN_FLAGS_MASK) != 0 {
        return struct_err(format!("unknown .npkg v3 flags 0x{flags:08x}"));
    }

    let (spec_id, contract_id, abi_id, artifact_blake3) = (
        read_arr_32(npkg_bytes, 16)?, read_arr_32(npkg_bytes, 48)?,
        read_arr_32(npkg_bytes, 80)?, read_arr_32(npkg_bytes, 112)?,
    );
    let (symtab_off, symtab_count, symtab_entry_size) = (hdr_u64(npkg_bytes, 144)?, hdr_u32(npkg_bytes, 152)?, hdr_u32(npkg_bytes, 156)?);
    let (metadata_off, metadata_len) = (hdr_u64(npkg_bytes, 160)?, hdr_u64(npkg_bytes, 168)?);
    let (payload_off, payload_len) = (hdr_u64(npkg_bytes, 176)?, hdr_u64(npkg_bytes, 184)?);
    let (exec_text_off, exec_text_len) = (hdr_u64(npkg_bytes, 192)?, hdr_u64(npkg_bytes, 200)?);
    let (witness_off, witness_len) = (hdr_u64(npkg_bytes, 208)?, hdr_u64(npkg_bytes, 216)?);
    let (approval_off, approval_len) = (hdr_u64(npkg_bytes, 224)?, hdr_u64(npkg_bytes, 232)?);
    let (total_file_len, reserved_zero) = (hdr_u64(npkg_bytes, 240)?, hdr_u64(npkg_bytes, 248)?);
    let (symtab_blake3, metadata_blake3, payload_blake3, exec_text_blake3) = (
        read_arr_32(npkg_bytes, 256)?, read_arr_32(npkg_bytes, 288)?,
        read_arr_32(npkg_bytes, 320)?, read_arr_32(npkg_bytes, 352)?,
    );
    let (witness_blake3, approval_blake3, ext_hdr_blake3_claimed, header_blake3) = (
        read_arr_32(npkg_bytes, 384)?, read_arr_32(npkg_bytes, 416)?,
        read_arr_32(npkg_bytes, 448)?, read_arr_32(npkg_bytes, 480)?,
    );

    // 64-byte v3 extension header [512..576)
    let ext_hdr_64 = read_arr_64(npkg_bytes, NPKG_HEADER_SIZE)?;
    let (proof_table_off, proof_table_len) = (hdr_u64(npkg_bytes, 512)?, hdr_u64(npkg_bytes, 520)?);
    let (proof_table_count, proof_table_entry_size) = (hdr_u32(npkg_bytes, 528)?, hdr_u32(npkg_bytes, 532)?);
    let (verification_depth, v3_reserved_zero) = (hdr_u32(npkg_bytes, 536)?, hdr_u32(npkg_bytes, 540)?);
    let proof_table_blake3 = read_arr_32(npkg_bytes, 544)?;

    if reserved_zero != 0 || v3_reserved_zero != 0 {
        return struct_err("non-zero reserved field in .npkg v3 header");
    }
    if total_file_len != file_len_u64 {
        return struct_err(format!("header total_file_len {total_file_len} != actual {file_len_u64}"));
    }
    if !ct_root_eq(&compute_v3_ext_header_blake3(&ext_hdr_64), &ext_hdr_blake3_claimed) {
        return fail(NpkgV3ErrorKind::ProofTampered, ".npkg v3 extension header BLAKE3 mismatch");
    }
    if !ct_root_eq(blake3::hash(&npkg_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes(), &header_blake3) {
        return fail(NpkgV3ErrorKind::ProofTampered, ".npkg v3 header BLAKE3 mismatch");
    }

    let elf_kind = match ((flags & NPKG_FLAG_ELF_EXEC) != 0, (flags & NPKG_FLAG_ELF_DYN) != 0) {
        (true, false) => NpkgElfKind::Exec,
        (false, true) => NpkgElfKind::Dyn,
        (false, false) | (true, true) => return struct_err("exactly one of ELF_EXEC or ELF_DYN must be set"),
    };
    if ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    {
        return struct_err("section flags disagree with section lengths");
    }
    if usize::try_from(symtab_entry_size).ok() != Some(NPKG_SYMTAB_ENTRY_SIZE)
        || symtab_count == 0
        || symtab_count > NPKG_MAX_SYMBOLS
    {
        return struct_err("invalid .npkg v3 symtab entry size or count");
    }
    if metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES {
        return struct_err("invalid metadata length");
    }
    if payload_len == 0 || payload_off % NPKG_PAGE_SIZE != 0 {
        return struct_err("payload empty or not 4096-byte aligned");
    }
    if exec_text_len == 0 || exec_text_off % NPKG_PAGE_SIZE != 0 {
        return struct_err("exec_text empty or not 4096-byte aligned");
    }

    validate_npkg_v3_section_layout(
        version, flags, verification_depth, file_len_u64, symtab_count,
        payload_off, payload_len, exec_text_off, exec_text_len,
        proof_table_off, proof_table_len, proof_table_count, proof_table_entry_size,
    )
    .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_section_layout"))?;

    let symtab_len = u64::from(symtab_count).checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab length overflow"))?;
    let symtab_slice = checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(npkg_bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_slice(npkg_bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_slice(npkg_bytes, approval_off, approval_len, "approval")?;
    let proof_table_slice = checked_slice(npkg_bytes, proof_table_off, proof_table_len, "proof_table")?;

    let mut regions: Vec<(usize, usize, &'static str)> = Vec::with_capacity(8);
    regions.push((0, NPKG_V3_HEADER_SIZE_USIZE, "header_v3"));
    for (off, len, name) in [
        (symtab_off, symtab_len, "symtab"), (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"), (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"), (approval_off, approval_len, "approval"),
        (proof_table_off, proof_table_len, "proof_table"),
    ] {
        if len > 0 {
            let start = usize::try_from(off).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} offset overflow")))?;
            let sz = usize::try_from(len).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} len overflow")))?;
            let end = start.checked_add(sz).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{name} end overflow")))?;
            regions.push((start, end, name));
        }
    }
    verify_v3_zero_gaps(npkg_bytes, &mut regions)?;

    let section_hashes_ok = [
        (symtab_slice, &symtab_blake3), (metadata_slice, &metadata_blake3),
        (exec_text_slice, &exec_text_blake3), (payload_slice, &payload_blake3),
        (witness_slice, &witness_blake3), (approval_slice, &approval_blake3),
        (proof_table_slice, &proof_table_blake3),
    ]
    .iter()
    .all(|(s, expected)| ct_root_eq(blake3::hash(s).as_bytes(), expected))
        && ct_root_eq(&artifact_blake3, &payload_blake3);
    if !section_hashes_ok {
        return fail(NpkgV3ErrorKind::ProofTampered, ".npkg v3 section BLAKE3 integrity mismatch");
    }

    let layout = NpkgFatLayoutMode::from_is_fat_flag(flags);
    let sym_count_usize = usize::try_from(symtab_count).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab_count overflow"))?;
    let mut symbols = Vec::with_capacity(sym_count_usize);
    let mut sym_stack_bounds = Vec::with_capacity(sym_count_usize);
    let mut sym_isa_wire_ids = Vec::with_capacity(sym_count_usize);
    let mut sym_profiles = Vec::with_capacity(sym_count_usize);
    let mut seen_single: BTreeSet<String> = BTreeSet::new();
    let mut seen_fat: BTreeSet<(String, String)> = BTreeSet::new();

    for idx in 0..sym_count_usize {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &symtab_slice[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded(&entry[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let (offset, size, stack_bound, sym_reserved) =
            (hdr_u32(entry, 64)?, hdr_u32(entry, 68)?, hdr_u32(entry, 72)?, hdr_u32(entry, 76)?);
        if sym_reserved != 0 || size == 0 {
            return struct_err(format!("symtab[{idx}] `{name}` invalid reserved/size"));
        }
        validate_npkg_header_geometry(file_len_u64, NPKG_V3_HEADER_SIZE, exec_text_off, exec_text_len, u64::from(offset), u64::from(size))
            .map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("symtab[{idx}] `{name}` exceeds exec_text")))?;
        let isa_raw = decode_nul_padded(&entry[80..80 + NPKG_SYM_ISA_MAX], "sym.isa")?;
        let profile = resolve_symbol_isa_profile(&isa_raw)?;
        if let Some(isa) = match profile {
            NpkgCoreIsaProfile::Riscv64 => Some(TargetIsa::Riscv64),
            NpkgCoreIsaProfile::Aarch64Neon => Some(TargetIsa::Aarch64),
            NpkgCoreIsaProfile::X86_64Baseline | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Avx512Vl | NpkgCoreIsaProfile::Wasm32 => None,
        } {
            validate_isa_code_slice(isa, u64::from(offset), u64::from(size), exec_text_len).map_err(|_| {
                NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("{} symbol `{name}` not 4-byte aligned", profile.as_str()))
            })?;
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => {
                if NpkgCoreIsaProfile::parse_strict(&isa_raw).is_none() {
                    return struct_err(format!("fat v3 symtab[{idx}] requires canonical ISA profile, got `{isa_raw}`"));
                }
                if !seen_fat.insert((name.clone(), isa_raw.clone())) {
                    return struct_err(format!("duplicate fat symbol `{name}@{isa_raw}`"));
                }
            }
            NpkgFatLayoutMode::SingleIsa => {
                if let Some(&first_profile) = sym_profiles.first() {
                    if profile != first_profile {
                        return struct_err(format!("single-ISA .npkg v3 requires homogeneous ISA profile (expected `{}`, got `{}`)", first_profile.as_str(), profile.as_str()));
                    }
                }
                if !seen_single.insert(name.clone()) {
                    return struct_err(format!("duplicate symbol `{name}`"));
                }
            }
        }
        sym_stack_bounds.push(stack_bound);
        sym_isa_wire_ids.push(profile.wire_id());
        sym_profiles.push(profile);
        symbols.push(crate::npkg_core::new_flat_symbol_entry_internal(name, offset, size, stack_bound, isa_raw));
    }

    verify_v3_exec_text_coverage_and_padding(exec_text_slice, &symbols, &sym_profiles)?;

    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => {
            let &single_profile = sym_profiles.first().ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "single-ISA .npkg v3 symtab empty"))?;
            if payload_slice.starts_with(&ELF_MAGIC) {
                let pf_x = verify_v3_elf64_payload_for_isa(payload_slice, elf_kind, single_profile)?;
                if pf_x.as_slice() != exec_text_slice {
                    return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("ELF64 PF_X executable bytes ({} B) disagree with verified exec_text ({} B)", pf_x.len(), exec_text_slice.len()));
                }
            } else if payload_slice != exec_text_slice {
                return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("non-ELF single-ISA payload ({} B) disagrees with verified exec_text ({} B)", payload_slice.len(), exec_text_slice.len()));
            }
            Vec::new()
        }
        NpkgFatLayoutMode::FatMultiIsa => decode_v3_nfat_directory(payload_slice, elf_kind, exec_text_slice, &symbols, &sym_profiles)?,
    };

    let pt_hdr = parse_npkg_v3_proof_table_header(proof_table_slice, symtab_count)
        .map_err(|e| map_v3_core_err(e, "verus parse_npkg_v3_proof_table_header"))?;
    let mut geoms = Vec::with_capacity(sym_count_usize);
    let mut raw_entries = Vec::with_capacity(sym_count_usize);
    let (dir_header_usize, entry_bytes_usize) = (NPKG_PROOF_TABLE_HEADER_BYTES as usize, NPKG_PROOF_ENTRY_BYTES as usize);
    for idx in 0..sym_count_usize {
        let off = dir_header_usize.saturating_add(idx.saturating_mul(entry_bytes_usize));
        let e = &proof_table_slice[off..off.saturating_add(entry_bytes_usize)];
        let entry_reserved = hdr_u32(e, 188)?;
        if entry_reserved != 0 {
            return struct_err(format!("proof_table[{idx}] reserved field non-zero"));
        }
        geoms.push(NpkgV3ProofEntryGeom {
            nld1_off: hdr_u64(e, 160)?, nld1_len: hdr_u64(e, 168)?,
            stack_bound_bytes: hdr_u32(e, 176)?, isa_wire_id: hdr_u32(e, 180)?,
            verification_depth: hdr_u32(e, 184)?,
        });
        raw_entries.push((
            read_arr_32(e, 0)?, read_arr_32(e, 32)?, read_arr_32(e, 64)?,
            read_arr_32(e, 96)?, read_arr_32(e, 128)?,
            decode_nul_padded(&e[192..256], "proof_entry.target_root")?,
        ));
    }

    validate_npkg_v3_proof_bijection(proof_table_len, pt_hdr.dir_end, &geoms, &sym_stack_bounds, &sym_isa_wire_ids)
        .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_proof_bijection"))?;
    validate_npkg_v3_proof_table_zero_gaps(proof_table_slice, pt_hdr.dir_end, &geoms)
        .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_proof_table_zero_gaps"))?;

    let mut proof_entries = Vec::with_capacity(sym_count_usize);
    for (idx, ((geom, raw), (sym, &profile))) in geoms.into_iter().zip(raw_entries).zip(symbols.iter().zip(sym_profiles.iter())).enumerate() {
        let (entry_spec_id, entry_contract_id, entry_abi_id, entry_artifact_b3, entry_nld1_b3, target_root) = raw;
        if !ct_root_eq(&entry_contract_id, &contract_id) || !ct_root_eq(&entry_abi_id, &abi_id) {
            return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("proof_table[{idx}] contract_id/abi_id disagrees with container header"));
        }
        let sym_rx_bytes = &exec_text_slice[sym_rx_range(sym, exec_text_slice.len())?];
        if !ct_root_eq(blake3::hash(sym_rx_bytes).as_bytes(), &entry_artifact_b3) {
            return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("proof_table[{idx}] `{}` artifact_blake3 disagrees with actual RX bytes", sym.name()));
        }
        let nld1_slice = checked_slice(proof_table_slice, geom.nld1_off, geom.nld1_len, "embedded_nld1")?;
        if !ct_root_eq(blake3::hash(nld1_slice).as_bytes(), &entry_nld1_b3) {
            return fail(NpkgV3ErrorKind::ProofTampered, format!("proof_table[{idx}] `{}` embedded NLD1 BLAKE3 mismatch", sym.name()));
        }
        let _decoded = decode_binary_delta_export_with_limit(nld1_slice, MAX_DELTA_WIRE_BYTES).map_err(|e| {
            NpkgV3Error::new(NpkgV3ErrorKind::ProofTampered, format!("proof_table[{idx}] `{}` invalid NLD1 wire: {e}", sym.name()))
        })?;
        proof_entries.push(NpkgV3ProofEntry {
            symbol_index: idx, symbol_name: sym.name().to_owned(), isa_profile: profile,
            spec_id: entry_spec_id, contract_id: entry_contract_id, abi_id: entry_abi_id,
            artifact_blake3: entry_artifact_b3, nld1_blake3: entry_nld1_b3,
            stack_bound_bytes: geom.stack_bound_bytes, verification_depth: geom.verification_depth,
            target_root, nld1_slice, rx_bytes: sym_rx_bytes,
        });
    }

    Ok(NpkgV3StructuralView {
        layout, version, flags, elf_kind, verification_depth, spec_id, contract_id, abi_id,
        artifact_blake3, header_blake3, symtab_blake3, metadata_blake3, payload_blake3,
        exec_text_blake3, witness_blake3, approval_blake3, proof_table_blake3, exec_text_off,
        exec_text_len, payload_off, payload_len, proof_table_off, proof_table_len, total_file_len,
        symtab_slice, metadata_slice, payload_slice, exec_text_slice, witness_slice, approval_slice,
        proof_table_slice, symbols, fat_slices, proof_entries,
    })
}

const AARCH64_NOP_LE: [u8; 4] = [0x1f, 0x20, 0x03, 0xd5];
const RISCV64_NOP_LE: [u8; 4] = [0x13, 0x00, 0x00, 0x00];

fn verify_v3_word4_gap(gap: &[u8], gap_offset: usize, label: &str, nop: [u8; 4], nop_hex: &str) -> Result<(), NpkgV3Error> {
    if gap.iter().all(|&b| b == 0x00) {
        return Ok(());
    }
    if gap_offset % 4 != 0 || gap.len() % 4 != 0 {
        return fail(NpkgV3ErrorKind::ProofTampered, format!("unaligned non-zero {label} gap at exec_text+{gap_offset} (len={})", gap.len()));
    }
    for (idx, chunk) in gap.chunks_exact(4).enumerate() {
        if chunk != [0, 0, 0, 0] && chunk != nop {
            return fail(
                NpkgV3ErrorKind::ProofTampered,
                format!("unverified executable {label} gap word at exec_text+{} (expected 0x00000000 or NOP {nop_hex})", gap_offset.saturating_add(idx.saturating_mul(4))),
            );
        }
    }
    Ok(())
}

fn verify_v3_gap_padding_for_isa(gap: &[u8], gap_offset: usize, isa: NpkgCoreIsaProfile) -> Result<(), NpkgV3Error> {
    if gap.is_empty() {
        return Ok(());
    }
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::Wasm32 => {
            let allow_x86 = !matches!(isa, NpkgCoreIsaProfile::Wasm32);
            for (rel, &b) in gap.iter().enumerate() {
                if b != 0x00 && (!allow_x86 || (b != 0x90 && b != 0xcc)) {
                    let expected = if allow_x86 { "0x00/0x90/0xCC" } else { "0x00" };
                    return fail(
                        NpkgV3ErrorKind::ProofTampered,
                        format!("unverified executable gap byte 0x{b:02x} at exec_text+{} (expected {expected} padding)", gap_offset.saturating_add(rel)),
                    );
                }
            }
            Ok(())
        }
        NpkgCoreIsaProfile::Aarch64Neon => verify_v3_word4_gap(gap, gap_offset, "AArch64", AARCH64_NOP_LE, "0x1f2003d5"),
        NpkgCoreIsaProfile::Riscv64 => verify_v3_word4_gap(gap, gap_offset, "RISC-V 64", RISCV64_NOP_LE, "0x00000013"),
    }
}

fn verify_v3_exec_text_coverage_and_padding(
    exec_text_slice: &[u8],
    symbols: &[NpkgFlatSymbolEntry],
    sym_profiles: &[NpkgCoreIsaProfile],
) -> Result<(), NpkgV3Error> {
    if symbols.is_empty() || symbols.len() != sym_profiles.len() {
        return struct_err("missing symbols for exec_text coverage verification");
    }
    let mut intervals = Vec::with_capacity(symbols.len());
    for (sym, &profile) in symbols.iter().zip(sym_profiles.iter()) {
        let r = sym_rx_range(sym, exec_text_slice.len())?;
        intervals.push((r.start, r.end, profile, sym.name()));
    }
    intervals.sort_by_key(|&(start, end, _, _)| (start, end));

    let (mut cursor, mut prev_profile, mut prev_name) = (0usize, None, "exec_text_start");
    for &(start, end, profile, name) in &intervals {
        if start < cursor {
            return struct_err(format!("overlapping executable symbol spans `{prev_name}` (end={cursor}) and `{name}` (start={start})"));
        }
        let gap_isa = match prev_profile {
            None => profile,
            Some(pp) if pp == profile => profile,
            Some(_) => NpkgCoreIsaProfile::Wasm32,
        };
        verify_v3_gap_padding_for_isa(&exec_text_slice[cursor..start], cursor, gap_isa)?;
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
    // TCB Invariant #9: PT_DYNAMIC must lie inside a non-executable PT_LOAD with identical mapped bytes.
    let dyn_slice = checked_slice(elf_bytes, dyn_off, dyn_filesz, "elf_pt_dynamic")?;
    let dyn_vend = dyn_vaddr.checked_add(dyn_filesz)
        .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PT_DYNAMIC vaddr overflow"))?;
    let mut mapped_ok = false;
    for seg in pt_loads {
        if (seg.p_flags & PF_X) != 0 {
            continue;
        }
        let Some(seg_vend) = seg.p_vaddr.checked_add(seg.p_filesz) else { continue };
        if dyn_vaddr >= seg.p_vaddr && dyn_vend <= seg_vend {
            let mapped_off = seg.p_offset.checked_add(dyn_vaddr - seg.p_vaddr)
                .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PT_DYNAMIC mapped offset overflow"))?;
            if checked_slice(elf_bytes, mapped_off, dyn_filesz, "elf_pt_dynamic_mapped")? != dyn_slice {
                return struct_err("ELF64 PT_DYNAMIC file bytes disagree with PT_LOAD mapped bytes (split-view)");
            }
            mapped_ok = true;
            break;
        }
    }
    if !mapped_ok {
        return struct_err("ELF64 PT_DYNAMIC is not mapped inside any non-executable PT_LOAD segment");
    }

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
        let d_tag = hdr_u64(dyn_slice, off)? as i64;
        let val_u64 = hdr_u64(dyn_slice, off + 8)?;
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
            return struct_err(format!("ELF64 PT_DYNAMIC contains non-allowlisted dynamic tag 0x{d_tag:x} (d_val=0x{val_u64:x})"));
        }
        off += 16;
    }
    if !saw_null {
        return struct_err("ELF64 PT_DYNAMIC missing DT_NULL terminator");
    }
    Ok(())
}

fn verify_v3_elf64_payload_for_isa(
    elf_bytes: &[u8],
    elf_kind: NpkgElfKind,
    isa_profile: NpkgCoreIsaProfile,
) -> Result<Vec<u8>, NpkgV3Error> {
    let target_isa = match isa_profile {
        NpkgCoreIsaProfile::X86_64Avx512Vl | NpkgCoreIsaProfile::X86_64Avx2 | NpkgCoreIsaProfile::X86_64Baseline => TargetIsa::X86_64,
        NpkgCoreIsaProfile::Aarch64Neon => TargetIsa::Aarch64,
        NpkgCoreIsaProfile::Riscv64 => TargetIsa::Riscv64,
        NpkgCoreIsaProfile::Wasm32 => return struct_err("wasm32 slice must not contain an ELF64 payload"),
    };
    let hdr = parse_elf64_header_for_isa(elf_bytes, target_isa).map_err(|e| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("ELF64 payload header/e_machine invalid for `{}`: {e:?}", isa_profile.as_str()))
    })?;
    let expected_e_type = match elf_kind { NpkgElfKind::Exec => ET_EXEC, NpkgElfKind::Dyn => ET_DYN };
    if hdr.e_type != expected_e_type {
        return struct_err(format!("ELF64 e_type {} disagrees with .npkg v3 header elf_kind {elf_kind:?}", hdr.e_type));
    }
    validate_isa_entry_point(target_isa, hdr.e_entry).map_err(|e| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("ELF64 e_entry 0x{:x} misaligned for `{}`: {e:?}", hdr.e_entry, isa_profile.as_str()))
    })?;
    if matches!(elf_kind, NpkgElfKind::Exec) {
        validate_static_pvh_phdr_and_shdr(elf_bytes, &hdr).map_err(|e| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("ELF64 ET_EXEC phdr/shdr audit failed: {e:?}"))
        })?;
    }
    if hdr.e_phnum == 0 {
        return struct_err("ELF64 payload must have at least one PT_LOAD segment (e_phnum == 0 forbidden)");
    }

    let phoff = usize::try_from(hdr.e_phoff).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 e_phoff overflow"))?;
    let phent = usize::from(ELF64_PHENTSIZE);
    let mut pt_loads: Vec<PtLoadEntry> = Vec::new();
    let mut pt_dynamic: Option<(u64, u64, u64)> = None;
    let mut entry_in_pf_x = false;

    for idx in 0..usize::from(hdr.e_phnum) {
        let base = idx.checked_mul(phent).and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 phdr offset overflow"))?;
        let (p_type, p_flags) = (hdr_u32(elf_bytes, base)?, hdr_u32(elf_bytes, base.saturating_add(4))?);
        if p_type == PT_INTERP || p_type == PT_TLS {
            return struct_err(format!("forbidden ELF64 phdr type 0x{p_type:x}"));
        }
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0 {
            return struct_err("ELF64 executable PT_GNU_STACK violates W^X");
        }
        if p_type == PT_DYNAMIC || p_type == PT_LOAD {
            let p_offset = hdr_u64(elf_bytes, base.saturating_add(8))?;
            let p_vaddr = hdr_u64(elf_bytes, base.saturating_add(16))?;
            let p_paddr = hdr_u64(elf_bytes, base.saturating_add(24))?;
            let p_filesz = hdr_u64(elf_bytes, base.saturating_add(32))?;
            let p_memsz = hdr_u64(elf_bytes, base.saturating_add(40))?;
            if p_type == PT_DYNAMIC {
                if matches!(elf_kind, NpkgElfKind::Exec) {
                    return struct_err("ELF64 ET_EXEC forbids PT_DYNAMIC");
                }
                if pt_dynamic.is_some() {
                    return struct_err("duplicate ELF64 PT_DYNAMIC phdr");
                }
                if p_filesz != p_memsz || p_filesz == 0 || (p_filesz % 16) != 0 {
                    return struct_err("invalid ELF64 PT_DYNAMIC size/memsz");
                }
                pt_dynamic = Some((p_offset, p_vaddr, p_filesz));
            } else {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return struct_err(format!("ELF64 PT_LOAD[{idx}] violates W^X (PF_W | PF_X)"));
                }
                if hdr.e_entry != 0 && (p_flags & PF_X) != 0 {
                    let seg_end = p_vaddr.checked_add(p_filesz)
                        .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 PF_X segment vaddr overflow"))?;
                    if hdr.e_entry >= p_vaddr && hdr.e_entry < seg_end {
                        entry_in_pf_x = true;
                    }
                }
                pt_loads.push(PtLoadEntry { p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz });
            }
        }
    }

    if pt_loads.is_empty() {
        return struct_err("ELF64 payload contains zero PT_LOAD segments");
    }
    pt_loads.sort_by_key(|s| s.p_vaddr);
    let elf_len_u64 = u64::try_from(elf_bytes.len()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 size overflows u64"))?;
    validate_pt_load_geometry(&pt_loads, elf_len_u64)
        .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("verus validate_pt_load_geometry failed: {e:?}")))?;
    match elf_kind {
        NpkgElfKind::Exec => validate_pvh_physical_placement(&pt_loads)
            .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("verus ELF64 PVH physical placement failed: {e:?}")))?,
        NpkgElfKind::Dyn => validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads)
            .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("verus ELF64 page congruence failed: {e:?}")))?,
    }
    if hdr.e_entry != 0 && !entry_in_pf_x {
        return struct_err(format!("ELF64 e_entry 0x{:x} does not fall inside any PF_X PT_LOAD", hdr.e_entry));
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
                return struct_err("ELF64 payload must contain exactly one PF_X PT_LOAD segment");
            }
            if seg.p_filesz != seg.p_memsz {
                return struct_err("ELF64 PF_X PT_LOAD must be 100% file-backed (p_filesz == p_memsz)");
            }
            pf_x.extend_from_slice(checked_slice(elf_bytes, seg.p_offset, seg.p_filesz, "elf_pf_x")?);
        }
    }
    if pf_x_count != 1 || pf_x.is_empty() {
        return struct_err("ELF64 payload must contain exactly one non-empty PF_X PT_LOAD segment");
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
    let nfat_hdr = parse_nfat_header(payload).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("fat directory header invalid: {e:?}")))?;
    let count_usize = usize::try_from(nfat_hdr.slice_count).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "fat slice count overflow"))?;
    let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "fat payload len overflow"))?;

    let mut entries: Vec<NfatSliceEntry> = Vec::with_capacity(count_usize);
    let mut meta: Vec<(NpkgCoreIsaProfile, [u8; 32])> = Vec::with_capacity(count_usize);
    for idx in 0..count_usize {
        let entry = parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count)
            .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("fat directory record[{idx}] invalid: {e:?}")))?;
        let Some(isa_profile) = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id) else {
            return struct_err(format!("fat directory record[{idx}] unknown ISA wire_id={}", entry.isa_wire_id));
        };
        let rec_off = NFAT_HEADER_BYTES.saturating_add(idx.saturating_mul(NFAT_RECORD_BYTES));
        entries.push(entry);
        meta.push((isa_profile, read_arr_32(payload, rec_off.saturating_add(32))?));
    }

    let _ = verify_nfat_slice_table_and_zero_gaps(payload, nfat_hdr.dir_end, &entries, NFAT_SLICE_ALIGN_8, payload_len_u64)
        .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("fat slice table & zero gaps invalid: {e:?}")))?;

    let mut records = Vec::with_capacity(count_usize);
    let mut covered_isas: BTreeSet<NpkgCoreIsaProfile> = BTreeSet::new();
    for (entry, (isa_profile, rec_b3)) in entries.into_iter().zip(meta) {
        let slice_bytes = checked_slice(payload, entry.offset, entry.len, "fat_payload_slice")?;
        if !ct_root_eq(blake3::hash(slice_bytes).as_bytes(), &rec_b3) {
            return fail(NpkgV3ErrorKind::ProofTampered, format!("fat slice `{}` artifact BLAKE3 mismatch", isa_profile.as_str()));
        }
        let mut span: Option<(usize, usize)> = None;
        for (sym, &prof) in symbols.iter().zip(sym_profiles.iter()) {
            if prof == isa_profile {
                let lo = sym.exec_offset() as usize;
                let hi = lo.saturating_add(sym.size_bytes() as usize);
                span = Some(match span { None => (lo, hi), Some((a, b)) => (a.min(lo), b.max(hi)) });
            }
        }
        let Some((lo, hi)) = span else {
            return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("orphan NFAT payload slice for `{}` has no matching symtab entries", isa_profile.as_str()));
        };
        let bound_code: Vec<u8> = if slice_bytes.starts_with(&ELF_MAGIC) {
            verify_v3_elf64_payload_for_isa(slice_bytes, elf_kind, isa_profile)?
        } else {
            slice_bytes.to_vec()
        };
        let end = lo.checked_add(bound_code.len())
            .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::ArtifactBindingMismatch, "NFAT bound code span overflow"))?;
        if end < hi
            || end > exec_text_slice.len()
            || bound_code.as_slice() != &exec_text_slice[lo..end]
            || symbols.iter().zip(sym_profiles.iter()).any(|(sym, &prof)| {
                let s = sym.exec_offset() as usize;
                let e = s.saturating_add(sym.size_bytes() as usize);
                prof != isa_profile && s < end && e > lo
            })
        {
            return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("NFAT `{}` executable bytes disagree with verified exec_text span [{lo}..{end})", isa_profile.as_str()));
        }
        covered_isas.insert(isa_profile);
        records.push(crate::npkg_core::new_fat_slice_record_internal(isa_profile, entry.offset, entry.len, rec_b3, slice_bytes));
    }
    for &prof in sym_profiles {
        if !covered_isas.contains(&prof) {
            return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, format!("missing NFAT payload slice covering symtab ISA `{}`", prof.as_str()));
        }
    }
    Ok(records)
}

fn check_opt_pin(actual: &[u8; 32], expected: &Option<[u8; 32]>, kind: NpkgV3ErrorKind, msg: &'static str) -> Result<(), NpkgV3Error> {
    if let Some(exp) = expected {
        if !ct_root_eq(actual, exp) {
            return fail(kind, msg);
        }
    }
    Ok(())
}

/// Authenticate publisher identity / optional pins + enforce production dev-key firewall.
pub fn verify_npkg_v3_auth(
    structure: &NpkgV3StructuralView<'_>,
    auth: &NpkgV3Auth<'_>,
) -> Result<NpkgAuthVerdict, NpkgV3Error> {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins { expected_spec_id, expected_exec_text_blake3, expected_artifact_blake3 } => {
            check_opt_pin(structure.spec_id(), expected_spec_id, NpkgV3ErrorKind::SpecIdMismatch, "container spec_id disagrees with expected consumer pin")?;
            check_opt_pin(structure.exec_text_blake3(), expected_exec_text_blake3, NpkgV3ErrorKind::ArtifactBindingMismatch, "container exec_text_blake3 disagrees with expected consumer pin")?;
            check_opt_pin(structure.artifact_blake3(), expected_artifact_blake3, NpkgV3ErrorKind::ArtifactBindingMismatch, "container artifact_blake3 disagrees with expected consumer pin")?;
            Ok(keyless_verdict(expected_exec_text_blake3, expected_artifact_blake3))
        }
        NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature, custody }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey, signature, custody } => {
            enforce_release_lms_key_custody(pubkey, *custody)?;
            let embedded = matches!(auth, NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey: _, signature: _, custody: _ });
            if embedded && structure.approval_slice().is_empty() {
                return fail(NpkgV3ErrorKind::LmsSignatureInvalid, "embedded LMS v3 verification requires non-empty approval section");
            }
            let msg = if embedded { structure.canonical_embedded_lms_signing_message_v3() } else { structure.canonical_lms_signing_message_v3() };
            let verified = verify_lms_signature(pubkey, signature, &msg).map_err(|e| {
                NpkgV3Error::new(NpkgV3ErrorKind::LmsSignatureInvalid, format!("SP 800-208 LMS v3 verification failed: {e}"))
            })?;
            Ok(NpkgAuthVerdict::LmsVerified(verified))
        }
        NpkgV3Auth::PinnedHssSignatureV3 { pubkey, signature, custody } => {
            enforce_release_hss_key_custody(pubkey, *custody)?;
            let msg = structure.canonical_lms_signing_message_v3();
            let audit = verify_hss_signature(pubkey, &msg, signature).map_err(|e| {
                NpkgV3Error::new(NpkgV3ErrorKind::LmsSignatureInvalid, format!("SP 800-208 HSS v3 verification failed: {e}"))
            })?;
            Ok(NpkgAuthVerdict::HssVerified(audit))
        }
    }
}

/// Complete `#![no_std]` `.npkg` v3 verifier & UNCONDITIONAL embedded `NLD1` CIC replayer.
pub fn verify_npkg_v3_and_replay_nld1<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
    let structure = verify_npkg_v3_structural_bytes(npkg_bytes)?;
    let auth_verdict = verify_npkg_v3_auth(&structure, auth)?;

    let kernel = NoStdLeanKernel::new();
    let mut replayed_symbols = Vec::with_capacity(structure.proof_entries().len());
    for entry in structure.proof_entries() {
        let isa_str = entry.isa_profile().as_str();
        let sym_name = entry.symbol_name();
        let key = (isa_str.to_owned(), sym_name.to_owned());
        if let Some(expected_specs) = replay_policy.expected_symbol_spec_ids {
            let Some(exp_spec) = expected_specs.get(&key) else {
                return fail(NpkgV3ErrorKind::SpecIdMismatch, format!("exported symbol `{sym_name}@{isa_str}` missing from consumer expected spec_id map"));
            };
            if !ct_root_eq(entry.spec_id(), exp_spec) {
                return fail(NpkgV3ErrorKind::SpecIdMismatch, format!("symbol `{sym_name}@{isa_str}` spec_id disagrees with consumer expected spec_id"));
            }
        }
        if replay_policy.base_checkpoint.base_decl_names().contains(entry.target_root()) {
            return fail(NpkgV3ErrorKind::MissingEmbeddedNld1, format!("symbol `{sym_name}` target_root `{}` is already in base checkpoint", entry.target_root()));
        }

        let expected_stmt = replay_policy.expected_statements.and_then(|map| map.get(&key).cloned());
        if replay_policy.expected_statements.is_some() && expected_stmt.is_none() {
            return fail(NpkgV3ErrorKind::UnboundStatement, format!("exported symbol `{sym_name}@{isa_str}` missing from consumer expected_statements map"));
        }
        let binding = replay_policy.symbol_bindings.and_then(|map| map.get(&key));
        if replay_policy.symbol_bindings.is_some() && binding.is_none() {
            return fail(NpkgV3ErrorKind::BindingRequired, format!("exported symbol `{sym_name}@{isa_str}` missing from consumer symbol_bindings map"));
        }
        if binding.is_some() && expected_stmt.is_none() {
            return fail(NpkgV3ErrorKind::UnboundStatement, format!("symbol `{sym_name}@{isa_str}` has a code binding but no consumer expected statement"));
        }

        let policy = DeltaVerifyPolicy {
            target_root: Some(entry.target_root().to_owned()),
            expected_statement: expected_stmt,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: replay_policy.limits,
        };
        let replayed = match binding {
            Some(b) => kernel.verify_binary_delta_export_with_code_binding(replay_policy.base_checkpoint, entry.nld1_slice(), &policy, b, entry.rx_bytes()),
            None => kernel.verify_binary_delta_export(replay_policy.base_checkpoint, entry.nld1_slice(), &policy),
        };
        let report = replayed.map_err(|e| {
            let kind = match e.code {
                E_DELTA_CODE_BINDING_MISMATCH => NpkgV3ErrorKind::CodeBindingMismatch,
                E_DELTA_CODE_NOT_REFERENCED => NpkgV3ErrorKind::CodeNotReferenced,
                E_DELTA_MEANING_CLOSURE_MISMATCH => NpkgV3ErrorKind::MeaningClosureMismatch,
                _ => NpkgV3ErrorKind::ReplayFailed,
            };
            NpkgV3Error::new(kind, format!("NoStdLeanKernel CIC replay rejected symbol `{sym_name}@{isa_str}` (root `{}`): {e}", entry.target_root()))
        })?;
        if binding.is_some() && report.meaning_closure_blake3().is_none() {
            return fail(NpkgV3ErrorKind::CodeBindingMismatch, "code-bound replay returned no verified meaning closure");
        }
        if report.delta_checked_decls() == 0 || report.delta_checked_theorems() == 0 {
            return fail(NpkgV3ErrorKind::MissingEmbeddedNld1, format!("symbol `{sym_name}@{isa_str}` embedded NLD1 proved zero new delta theorems"));
        }

        replayed_symbols.push(NpkgV3ReplayedSymbolReceipt {
            symbol_name: sym_name.to_owned(),
            isa_profile: entry.isa_profile(),
            target_root: entry.target_root().to_owned(),
            spec_id: *entry.spec_id(),
            artifact_blake3: *entry.artifact_blake3(),
            nld1_blake3: *entry.nld1_blake3(),
            kernel_report: report,
        });
    }

    if replayed_symbols.len() != structure.symbols().len() || replayed_symbols.is_empty() {
        return fail(NpkgV3ErrorKind::MissingEmbeddedNld1, "incomplete per-symbol NLD1 replay coverage");
    }

    let statement_bound = replay_policy.expected_statements.is_some();
    let code_bound = replay_policy.symbol_bindings.is_some()
        && replayed_symbols.iter().all(|r| r.kernel_report().meaning_closure_blake3().is_some());

    Ok(NpkgV3SpecVerifiedView { structure, auth_verdict, replayed_symbols, statement_bound, code_bound })
}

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

pub const fn npkg_v3_auth_is_unauthenticated(auth: &NpkgV3Auth<'_>) -> bool {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => expected_exec_text_blake3.is_none() || expected_artifact_blake3.is_none(),
        NpkgV3Auth::PinnedLmsSignatureV3 { pubkey: _, signature: _, custody: _ }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey: _, signature: _, custody: _ }
        | NpkgV3Auth::PinnedHssSignatureV3 { pubkey: _, signature: _, custody: _ } => false,
    }
}

/// Code-bound `.npkg` v3 replay proof (minted only by [`verify_npkg_v3_and_replay_code_bound`]).
///
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView};
/// # fn forge<'a>(view: NpkgV3SpecVerifiedView<'a>) -> NpkgV3CodeBound<'a> {
/// NpkgV3CodeBound { view }
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView};
/// # fn needs_code_bound(_: &NpkgV3CodeBound<'_>) {}
/// # fn statement_only(view: &NpkgV3SpecVerifiedView<'_>) {
/// needs_code_bound(view);
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
}

impl<'a> NpkgV3CodeBound<'a> {
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { &self.view }

    pub fn mint_code_bound_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let image = self.view.structure().native_exec_image()?;
        Ok(SealPermit {
            exec_len: image.len(),
            exec_image_blake3: *blake3::hash(image.as_ref()).as_bytes(),
            provenance: SealPermitProvenance::CodeBoundOnly,
        })
    }
}

/// Admitted `.npkg` v3 execution proof (minted only by [`verify_npkg_v3_and_admit`]).
///
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound};
/// # fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3Admitted<'a> {
/// NpkgV3Admitted { code_bound }
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound};
/// # fn needs_admitted(_: &NpkgV3Admitted<'_>) {}
/// # fn unauthenticated(code_bound: &NpkgV3CodeBound<'_>) {
/// needs_admitted(code_bound);
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}

impl<'a> NpkgV3Admitted<'a> {
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { self.code_bound.view() }
    pub const fn code_bound(&self) -> &NpkgV3CodeBound<'a> { &self.code_bound }

    pub fn mint_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let image = self.view().structure().native_exec_image()?;
        Ok(SealPermit {
            exec_len: image.len(),
            exec_image_blake3: *blake3::hash(image.as_ref()).as_bytes(),
            provenance: SealPermitProvenance::Admitted,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealPermitProvenance {
    Admitted,
    CodeBoundOnly,
    IntegrityBindingOnly,
}

/// Sealed witness for an integrity-only (non-ISA-refinement) byte-bound `.npkg` v3 package.
///
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3IntegrityAdmitted};
/// # fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3IntegrityAdmitted<'a> {
/// NpkgV3IntegrityAdmitted { code_bound }
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3IntegrityAdmitted};
/// # fn needs_isa_admitted(_: &NpkgV3Admitted<'_>) {}
/// # fn integrity_only(adm: &NpkgV3IntegrityAdmitted<'_>) {
/// needs_isa_admitted(adm);
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}

impl<'a> NpkgV3IntegrityAdmitted<'a> {
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { self.code_bound.view() }
    pub const fn code_bound(&self) -> &NpkgV3CodeBound<'a> { &self.code_bound }
    pub const fn semantics_class(&self) -> ProofSemanticsClass { ProofSemanticsClass::IntegrityByteBindingOnly }

    pub fn mint_integrity_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let img = self.view().structure().native_exec_image()?;
        Ok(SealPermit {
            exec_len: img.len(),
            exec_image_blake3: *blake3::hash(img.as_ref()).as_bytes(),
            provenance: SealPermitProvenance::IntegrityBindingOnly,
        })
    }
}

fn statement_is_integrity_only_nonempty(stmt: &OptionBNoStdExprAst) -> bool {
    match stmt {
        OptionBNoStdExprAst::Const(n) | OptionBNoStdExprAst::ConstLevels(n, _) => {
            let s = n.rsplit('.').next().unwrap_or(n.as_str());
            s == "dogfoodCodeNonEmpty" || s == "quineCodeNonEmpty" || s.ends_with("CodeNonEmpty")
        }
        OptionBNoStdExprAst::App(f, a) => statement_is_integrity_only_nonempty(f) || statement_is_integrity_only_nonempty(a),
        OptionBNoStdExprAst::Lam { ty, body } | OptionBNoStdExprAst::ForallE { ty, body } => {
            statement_is_integrity_only_nonempty(ty) || statement_is_integrity_only_nonempty(body)
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => {
            statement_is_integrity_only_nonempty(ty) || statement_is_integrity_only_nonempty(val) || statement_is_integrity_only_nonempty(body)
        }
        OptionBNoStdExprAst::Proj { type_name: _, idx: _, struct_expr } => statement_is_integrity_only_nonempty(struct_expr),
        OptionBNoStdExprAst::BVar(_) | OptionBNoStdExprAst::Sort(_) | OptionBNoStdExprAst::NatVal(_) | OptionBNoStdExprAst::StrVal(_) => false,
    }
}

/// Linear, non-cloneable, private-constructor RX-sealing permit.
///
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
    pub const fn exec_len(&self) -> usize { self.exec_len }
    pub const fn exec_image_blake3(&self) -> &[u8; 32] { &self.exec_image_blake3 }
    pub const fn provenance(&self) -> SealPermitProvenance { self.provenance }
    pub const fn is_admitted(&self) -> bool { matches!(self.provenance, SealPermitProvenance::Admitted) }
    pub const fn is_integrity_admitted(&self) -> bool { matches!(self.provenance, SealPermitProvenance::IntegrityBindingOnly) }

    pub fn matches_staged_bytes(&self, staged_code: &[u8]) -> bool {
        let Self { exec_len, exec_image_blake3, provenance: _ } = self;
        staged_code.len() == *exec_len && ct_root_eq(blake3::hash(staged_code).as_bytes(), exec_image_blake3)
    }
}

pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &policy.replay_policy())?;
    let (custody, is_dev_key) = auth_custody_and_dev_key(auth);
    verify_npkg_v3_custody_and_binding_counts(
        view.structure().version(), custody, is_dev_key, view.structure().symbols().len(),
        policy.expected_statements.len(), policy.symbol_bindings.len(),
    )
    .map_err(map_custody_binding_err)?;
    if !view.statement_bound() {
        return fail(NpkgV3ErrorKind::UnboundStatement, ".npkg v3 replay completed without full consumer statement binding");
    }
    if !view.code_bound() {
        return fail(NpkgV3ErrorKind::BindingRequired, ".npkg v3 replay completed without full consumer code binding");
    }
    Ok(NpkgV3CodeBound { view })
}

fn verify_admit_post_checks(
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
    code_bound: &NpkgV3CodeBound<'_>,
) -> Result<(), NpkgV3Error> {
    let (custody, is_dev_key) = auth_custody_and_dev_key(auth);
    verify_npkg_v3_custody_and_binding_counts(
        code_bound.view().structure().version(), custody, is_dev_key,
        code_bound.view().structure().symbols().len(),
        policy.expected_statements.len(), policy.symbol_bindings.len(),
    )
    .map_err(map_custody_binding_err)?;
    if !code_bound.view().authenticated() || !code_bound.view().admitted() {
        return fail(NpkgV3ErrorKind::Unauthenticated, ".npkg v3 replay completed without an authenticated publisher or byte pin");
    }
    Ok(())
}

pub fn verify_npkg_v3_and_admit<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    for ((isa, sym), stmt) in policy.expected_statements {
        if statement_is_integrity_only_nonempty(stmt) {
            return fail(
                NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement,
                format!("symbol `{sym}@{isa}` uses integrity-only `*CodeNonEmpty` predicate; call verify_npkg_v3_and_admit_integrity_only"),
            );
        }
    }
    if npkg_v3_auth_is_unauthenticated(auth) {
        return fail(NpkgV3ErrorKind::Unauthenticated, "refusing .npkg v3 admission in keyless mode without both exec-text and artifact BLAKE3 pins");
    }
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    verify_admit_post_checks(auth, policy, &code_bound)?;
    Ok(NpkgV3Admitted { code_bound })
}

pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3IntegrityAdmitted<'a>, NpkgV3Error> {
    if npkg_v3_auth_is_unauthenticated(auth) {
        return fail(NpkgV3ErrorKind::Unauthenticated, "refusing .npkg v3 integrity-only admission in keyless mode without both exec-text and artifact BLAKE3 pins");
    }
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    verify_admit_post_checks(auth, policy, &code_bound)?;
    Ok(NpkgV3IntegrityAdmitted { code_bound })
}

/// Single repository-wide production funnel into Verus [`wx_seal_rx_after_verify`] (Gate 17 + Gate 21).
fn seal_slot_with_verified_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
    provenance_ok: bool,
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_after_verify(staged, provenance_ok, permit.matches_staged_bytes(staged_code))
}

/// Seals a staged Verus W^X slot RX strictly using a linear [`SealPermit`].
///
/// ```compile_fail,E0308
/// # use noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage;
/// # use noble_verify_core::npkg_v3_core::wx_seal_rx_with_permit;
/// # fn f(code: &[u8]) {
/// let staged = wx_begin_stage(0x1000, 1, code.len() as u64, 1).unwrap();
/// let _ = wx_seal_rx_with_permit(staged, code, code);
/// # }
/// ```
///
/// ```compile_fail,E0308
/// # use noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage;
/// # use noble_verify_core::npkg_v3_core::{wx_seal_rx_with_permit, NpkgV3CodeBound};
/// # fn f(code_bound: &NpkgV3CodeBound<'_>, code: &[u8]) {
/// let staged = wx_begin_stage(0x1000, 1, code.len() as u64, 1).unwrap();
/// let _ = wx_seal_rx_with_permit(staged, code_bound, code);
/// # }
/// ```
pub fn wx_seal_rx_with_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(staged, permit, staged_code, permit.is_admitted())
}

pub fn wx_seal_rx_with_code_bound_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(
        staged, permit, staged_code,
        permit.is_admitted() || matches!(permit.provenance(), SealPermitProvenance::CodeBoundOnly),
    )
}

pub fn wx_seal_rx_with_integrity_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(staged, permit, staged_code, permit.is_admitted() || permit.is_integrity_admitted())
}

/// Seals a staged Verus W^X slot RX for an ADMITTED package (audit finding F4).
///
/// ```compile_fail,E0308
/// # use noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage;
/// # use noble_verify_core::npkg_v3_core::{wx_seal_rx_for_admitted, NpkgV3CodeBound};
/// # fn f(code_bound: &NpkgV3CodeBound<'_>, code: &[u8]) {
/// let staged = wx_begin_stage(0x1000, 1, code.len() as u64, 1).unwrap();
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

/// Single canonical `ExecMemoryPort` RX-sealing funnel gated on a linear [`SealPermit`].
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::stage_and_seal_exec_port_with_permit;
/// # use noble_verify_core::ports::ExecMemoryPort;
/// # fn f<M: ExecMemoryPort>(mem: &mut M, code: &[u8]) {
/// let _ = stage_and_seal_exec_port_with_permit(mem, code, code);
/// # }
/// ```
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(
    mem: &mut M,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<SealedExecRegion, ExecMemoryError> {
    if staged_code.is_empty() || !permit.matches_staged_bytes(staged_code) {
        return Err(ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, "SealPermit disagrees with staged native exec image"));
    }
    let region = mem.alloc_rw_pages(staged_code.len())?;
    mem.write_code(region, 0, staged_code)?;
    let sealed = mem.seal_rx_and_flush(region)?;
    if sealed.byte_len() != permit.exec_len() || !ct_root_eq(&sealed.code_blake3(), permit.exec_image_blake3()) {
        return Err(ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, "sealed RX region digest/length diverged from SealPermit"));
    }
    Ok(sealed)
}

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
