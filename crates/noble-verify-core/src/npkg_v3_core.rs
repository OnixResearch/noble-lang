#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX `.npkg` v3 Container, Mandatory Embedded `NLD1`
//! Proof-Table, Unconditional `NoStdLeanKernel` CIC Replay, Legacy Unreplayed Retirement,
//! and Production Dev-Key Firewall (`r[NPKGV3-WIRE-01]`, `r[NPKGV3-LOADER-01]`,
//! `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`, `r[RV64-NPKG-01]`).

use alloc::{borrow::{Cow, ToOwned}, collections::{BTreeMap, BTreeSet}, format, string::String, vec, vec::Vec};
use core::{fmt, ops::Range};
use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, validate_dynamic_carrier_header_and_pt_loads,
    validate_isa_code_slice, validate_isa_entry_point, validate_pt_load_geometry,
    validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr, PtLoadEntry, TargetIsa,
    ELF64_PHENTSIZE, ELF_MAGIC, ET_DYN, ET_EXEC, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS,
};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatSliceEntry, NFAT_HEADER_BYTES, NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_header_geometry, validate_npkg_v3_proof_bijection,
    validate_npkg_v3_proof_table_zero_gaps, validate_npkg_v3_section_layout,
    validate_single_executable_container_magic, verify_npkg_v3_custody_and_binding_counts,
    CoreNpkgCustodyProfile, NpkgV3CoreError, NpkgV3CustodyBindingError, NpkgV3ProofEntryGeom,
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES,
    NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
use noble_pcc_elf_core::ouroboros_binding_core::{verify_genesis_delta_code_binding, GenesisCodeBoundWitness, OuroborosBindingError};
use noble_pcc_elf_core::wx_hotswap_core::{wx_seal_rx_after_verify, WxHotswapError, WxPageSlot};
use crate::binary_delta_export::{decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES};
use crate::lean_kernel_nostd::{
    BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits,
    E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH,
};
use crate::npkg_core::{
    NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NpkgFatSliceRecord,
    NpkgFlatSymbolEntry, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC, NPKG_FLAG_HAS_APPROVAL,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_KNOWN_FLAGS_MASK, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_MAX_FILE_BYTES, NPKG_MAX_METADATA_BYTES,
    NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX,
    NPKG_VERSION, NPKG_VERSION_V2,
};
use crate::option_b_dag::OptionBNoStdExprAst;
use crate::ports::{ExecMemoryError, ExecMemoryPort, NoStdLeanKernel, SealedExecRegion};
use crate::pqc_lms::{ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature, LmsPublicKey, LmsSignature};

pub const NPKG_V3_HEADER_SIZE_USIZE: usize = NPKG_V3_HEADER_SIZE as usize;
pub const NPKG_V3_KNOWN_FLAGS_MASK: u32 = NPKG_KNOWN_FLAGS_MASK | NPKG_FLAG_HAS_PROOF_TABLE;
pub const NPKG_V3_EXT_HEADER_DIGEST_DOMAIN: &str = "noble-npkg-v3-ext-hdr/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V3: &str = "noble-lms-npkg/v3";
pub const NPKG_V3_TARGET_ROOT_MAX: usize = 64;
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7, 0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52, 0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];
pub const DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &str = "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8";

macro_rules! v3_errors {
    ($($var:ident => $c:ident = $s:literal),* $(,)?) => {
        $( pub const $c: &str = $s; )*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum NpkgV3ErrorKind { $( $var, )* }
        impl NpkgV3ErrorKind {
            pub const fn code(self) -> &'static str { match self { $( Self::$var => $c, )* } }
        }
    };
}
v3_errors!(
    LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED = "E_NPKG_LEGACY_UNREPLAYED_RETIRED",
    MissingEmbeddedNld1 => E_NPKG_V3_MISSING_EMBEDDED_NLD1 = "E_NPKG_V3_MISSING_EMBEDDED_NLD1",
    UnverifiedForbidden => E_NPKG_V3_UNVERIFIED_FORBIDDEN = "E_NPKG_V3_UNVERIFIED_FORBIDDEN",
    ProofTampered => E_NPKG_V3_PROOF_TAMPERED = "E_NPKG_V3_PROOF_TAMPERED",
    ArtifactBindingMismatch => E_NPKG_V3_ARTIFACT_BINDING_MISMATCH = "E_NPKG_V3_ARTIFACT_BINDING_MISMATCH",
    SpecIdMismatch => E_NPKG_V3_SPEC_ID_MISMATCH = "E_NPKG_V3_SPEC_ID_MISMATCH",
    ReplayFailed => E_NPKG_V3_REPLAY_FAILED = "E_NPKG_V3_REPLAY_FAILED",
    UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT = "E_NPKG_V3_UNBOUND_STATEMENT",
    BindingRequired => E_NPKG_V3_BINDING_REQUIRED = "E_NPKG_V3_BINDING_REQUIRED",
    CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH = "E_NPKG_V3_CODE_BINDING_MISMATCH",
    CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED = "E_NPKG_V3_CODE_NOT_REFERENCED",
    MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH = "E_NPKG_V3_MEANING_CLOSURE_MISMATCH",
    Unauthenticated => E_NPKG_V3_UNAUTHENTICATED = "E_NPKG_V3_UNAUTHENTICATED",
    LmsSignatureInvalid => E_NPKG_V3_LMS_SIGNATURE_INVALID = "E_NPKG_V3_LMS_SIGNATURE_INVALID",
    DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN = "E_RELEASE_DEV_KEY_FORBIDDEN",
    UnreplayedForbiddenByDefault => E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT = "E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT",
    StructuralInvalid => E_NPKG_V3_STRUCTURAL_INVALID = "E_NPKG_V3_STRUCTURAL_INVALID",
    ExecArchAbsent => E_NPKG_V3_EXEC_ARCH_ABSENT = "E_NPKG_V3_EXEC_ARCH_ABSENT",
    IntegrityOnlyNotIsaRefinement => E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT = "E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT",
);

macro_rules! v3_getters {
    ($($k:ident $n:ident : $t:ty);* $(;)?) => { $( v3_getters!(@one $k $n : $t); )* };
    (@one copy $n:ident : $t:ty) => { pub const fn $n(&self) -> $t { self.$n } };
    (@one cref $n:ident : $t:ty) => { pub const fn $n(&self) -> &$t { &self.$n } };
    (@one str $n:ident : $t:ty) => { pub fn $n(&self) -> &str { &self.$n } };
    (@one slice $n:ident : $t:ty) => { pub fn $n(&self) -> &[$t] { &self.$n } };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofSemanticsClass { IsaRefinement, IntegrityByteBindingOnly }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3Error { pub kind: NpkgV3ErrorKind, pub code: &'static str, pub message: String }
impl NpkgV3Error {
    pub fn new(kind: NpkgV3ErrorKind, message: impl Into<String>) -> Self { Self { kind, code: kind.code(), message: message.into() } }
}
impl fmt::Display for NpkgV3Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) }
}
impl core::error::Error for NpkgV3Error {}

#[inline]
fn fail<T>(kind: NpkgV3ErrorKind, msg: impl Into<String>) -> Result<T, NpkgV3Error> { Err(NpkgV3Error::new(kind, msg)) }
#[inline]
fn struct_err<T>(msg: impl Into<String>) -> Result<T, NpkgV3Error> { fail(NpkgV3ErrorKind::StructuralInvalid, msg) }
macro_rules! req_v3 { ($c:expr, $k:expr, $m:expr) => { if !$c { return fail($k, $m); } }; }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseKeyCustodyProfile { ProductionRelease, DevTestOnly }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseAdmissionMode { RequireSpecVerifiedReplay, AllowUnreplayedAuthOnly }

pub fn is_dev_ci_lms_pubkey_bytes(b: &[u8]) -> bool { crate::pqc_lms::is_dev_ci_lms_pubkey_bytes(b) }
pub fn is_dev_ci_hss_pubkey_bytes(b: &[u8]) -> bool { crate::pqc_lms::is_dev_ci_hss_pubkey_bytes(b) }
pub fn is_dev_ci_lms_pubkey(pk: &LmsPublicKey) -> bool { is_dev_ci_lms_pubkey_bytes(&pk.to_bytes()) }
pub fn is_dev_ci_hss_pubkey(pk: &HssPublicKey) -> bool { is_dev_ci_hss_pubkey_bytes(&pk.to_bytes()) }

fn custody_profile_to_core(p: ReleaseKeyCustodyProfile) -> CoreNpkgCustodyProfile {
    match p { ReleaseKeyCustodyProfile::ProductionRelease => CoreNpkgCustodyProfile::Production, ReleaseKeyCustodyProfile::DevTestOnly => CoreNpkgCustodyProfile::DevTestOnly }
}
fn auth_custody_and_dev_key(auth: &NpkgV3Auth<'_>) -> (CoreNpkgCustodyProfile, bool) {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins { expected_spec_id: _, expected_exec_text_blake3: _, expected_artifact_blake3: _ } => (CoreNpkgCustodyProfile::Production, false),
        NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature: _, custody } | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey, signature: _, custody } => (custody_profile_to_core(*custody), is_dev_ci_lms_pubkey(pubkey)),
        NpkgV3Auth::PinnedHssSignatureV3 { pubkey, signature: _, custody } => (custody_profile_to_core(*custody), is_dev_ci_hss_pubkey(pubkey)),
    }
}
fn map_custody_binding_err(err: NpkgV3CustodyBindingError) -> NpkgV3Error {
    let (kind, msg) = match err {
        NpkgV3CustodyBindingError::LegacyContainerRetired => (NpkgV3ErrorKind::LegacyUnreplayedRetired, "legacy .npkg v1/v2 retired"),
        NpkgV3CustodyBindingError::UnsupportedFutureVersion => (NpkgV3ErrorKind::StructuralInvalid, "unsupported .npkg version"),
        NpkgV3CustodyBindingError::DevKeyForbiddenInProduction => (NpkgV3ErrorKind::DevKeyForbidden, "CI dev LMS key forbidden in production"),
        NpkgV3CustodyBindingError::EmptyExecSymbols => (NpkgV3ErrorKind::MissingEmbeddedNld1, "requires >= 1 exported symbol"),
        NpkgV3CustodyBindingError::InsufficientStatements => (NpkgV3ErrorKind::UnboundStatement, "expected_statements incomplete"),
        NpkgV3CustodyBindingError::InsufficientCodeBindings => (NpkgV3ErrorKind::BindingRequired, "symbol_bindings incomplete"),
    };
    NpkgV3Error::new(kind, msg)
}
fn map_ouroboros_binding_err(err: OuroborosBindingError) -> NpkgV3Error {
    let kind = match err {
        OuroborosBindingError::NonNpkgV3Container => NpkgV3ErrorKind::StructuralInvalid,
        OuroborosBindingError::CodeDefNotReferenced => NpkgV3ErrorKind::CodeNotReferenced,
        OuroborosBindingError::MeaningClosureMismatch => NpkgV3ErrorKind::MeaningClosureMismatch,
        OuroborosBindingError::DevKeyNotRejected => NpkgV3ErrorKind::DevKeyForbidden,
        OuroborosBindingError::EmptyShippedCode | OuroborosBindingError::CodeBytesMismatch | OuroborosBindingError::UnanchoredCircularBootstrap | OuroborosBindingError::GenerationNotMonotone | OuroborosBindingError::SpecIdMismatch | OuroborosBindingError::StackWidened | OuroborosBindingError::StackExceedsAbiCap | OuroborosBindingError::CtLevelDowngraded | OuroborosBindingError::CtLevelBelowMinimum | OuroborosBindingError::StepBoundRegressed | OuroborosBindingError::NotSelfAdmitted | OuroborosBindingError::Stage0NonZeroRc | OuroborosBindingError::VerusSelfNonZeroRc | OuroborosBindingError::X86NonZeroRc | OuroborosBindingError::WasmNonZeroRc | OuroborosBindingError::CrossIsaDigestDivergence => NpkgV3ErrorKind::CodeBindingMismatch,
    };
    NpkgV3Error::new(kind, format!("verus ouroboros_binding_core rejected admission ({err:?})"))
}
pub fn enforce_release_lms_key_custody(pubkey: &LmsPublicKey, profile: ReleaseKeyCustodyProfile) -> Result<(), NpkgV3Error> {
    if matches!(profile, ReleaseKeyCustodyProfile::ProductionRelease) && is_dev_ci_lms_pubkey(pubkey) { return Err(map_custody_binding_err(NpkgV3CustodyBindingError::DevKeyForbiddenInProduction)); }
    Ok(())
}
pub fn enforce_release_hss_key_custody(pubkey: &HssPublicKey, profile: ReleaseKeyCustodyProfile) -> Result<(), NpkgV3Error> { enforce_release_lms_key_custody(pubkey.top_pk(), profile) }
pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), NpkgV3Error> { validate_single_executable_container_magic(bytes).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "E_SECONDARY_CONTAINER_FORBIDDEN: only .npkg v3 permitted")) }
pub fn reject_legacy_v1_v2_container(npkg_bytes: &[u8]) -> Result<(), NpkgV3Error> {
    if npkg_bytes.len() >= 12 {
        let (magic, version) = (&npkg_bytes[0..8], read_u32_le(npkg_bytes, 8).unwrap_or(0));
        req_v3!(!((magic == NPKG_MAGIC && version == NPKG_VERSION) || (magic == NPKG_MAGIC_V2 && version == NPKG_VERSION_V2)), NpkgV3ErrorKind::LegacyUnreplayedRetired, format!("legacy .npkg v{version} retired"));
    }
    Ok(())
}
pub fn enforce_default_spec_verified_mode(mode: ReleaseAdmissionMode) -> Result<(), NpkgV3Error> { req_v3!(matches!(mode, ReleaseAdmissionMode::AllowUnreplayedAuthOnly), NpkgV3ErrorKind::UnreplayedForbiddenByDefault, "unreplayed auth forbidden by default"); Ok(()) }
pub fn compute_v3_ext_header_blake3(ext_hdr_64: &[u8; 64]) -> [u8; 32] { crate::option_b_dag::hash_tagged_digests(NPKG_V3_EXT_HEADER_DIGEST_DOMAIN.as_bytes(), &[&[0u8], ext_hdr_64]) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV3 {
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32], pub metadata_blake3: [u8; 32], pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32], pub approval_blake3: [u8; 32], pub proof_table_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode, pub elf_kind: NpkgElfKind, pub version: u32, pub verification_depth: u32,
}
pub fn canonical_npkg_lms_signing_message_v3(inputs: &NpkgLmsSigningInputsV3) -> Vec<u8> {
    let NpkgLmsSigningInputsV3 { spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3, layout, elf_kind, version, verification_depth } = *inputs;
    let mut msg = Vec::with_capacity(360);
    msg.extend_from_slice(NPKG_LMS_SIGNING_DOMAIN_V3.as_bytes()); msg.push(0u8);
    for d in [spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3] { msg.extend_from_slice(&d); msg.push(0u8); }
    msg.push(layout.wire_byte()); msg.push(elf_kind.wire_byte());
    msg.extend_from_slice(&version.to_le_bytes()); msg.extend_from_slice(&verification_depth.to_le_bytes());
    msg
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgV3Auth<'a> {
    ProofReplayWithOptionalPins { expected_spec_id: Option<[u8; 32]>, expected_exec_text_blake3: Option<[u8; 32]>, expected_artifact_blake3: Option<[u8; 32]> },
    PinnedLmsSignatureV3 { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature, custody: ReleaseKeyCustodyProfile },
    PinnedEmbeddedLmsSignatureV3 { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature, custody: ReleaseKeyCustodyProfile },
    PinnedHssSignatureV3 { pubkey: &'a HssPublicKey, signature: &'a HssSignature, custody: ReleaseKeyCustodyProfile },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ProofEntry<'a> {
    symbol_index: usize, symbol_name: String, isa_profile: NpkgCoreIsaProfile, spec_id: [u8; 32],
    contract_id: [u8; 32], abi_id: [u8; 32], artifact_blake3: [u8; 32], nld1_blake3: [u8; 32],
    stack_bound_bytes: u32, verification_depth: u32, target_root: String, nld1_slice: &'a [u8], rx_bytes: &'a [u8],
}
impl<'a> NpkgV3ProofEntry<'a> {
    v3_getters!(
        copy rx_bytes: &'a [u8]; copy symbol_index: usize; str symbol_name: &str; copy isa_profile: NpkgCoreIsaProfile;
        cref spec_id: [u8; 32]; cref contract_id: [u8; 32]; cref abi_id: [u8; 32]; cref artifact_blake3: [u8; 32];
        cref nld1_blake3: [u8; 32]; copy stack_bound_bytes: u32; copy verification_depth: u32; str target_root: &str; copy nld1_slice: &'a [u8];
    );
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3StructuralView<'a> {
    layout: NpkgFatLayoutMode, version: u32, flags: u32, elf_kind: NpkgElfKind, verification_depth: u32,
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], artifact_blake3: [u8; 32], header_blake3: [u8; 32],
    symtab_blake3: [u8; 32], metadata_blake3: [u8; 32], payload_blake3: [u8; 32], exec_text_blake3: [u8; 32],
    witness_blake3: [u8; 32], approval_blake3: [u8; 32], proof_table_blake3: [u8; 32],
    exec_text_off: u64, exec_text_len: u64, payload_off: u64, payload_len: u64, proof_table_off: u64,
    proof_table_len: u64, total_file_len: u64, symtab_slice: &'a [u8], metadata_slice: &'a [u8],
    payload_slice: &'a [u8], exec_text_slice: &'a [u8], witness_slice: &'a [u8], approval_slice: &'a [u8],
    proof_table_slice: &'a [u8], symbols: Vec<NpkgFlatSymbolEntry>, fat_slices: Vec<NpkgFatSliceRecord<'a>>,
    proof_entries: Vec<NpkgV3ProofEntry<'a>>,
}
impl<'a> NpkgV3StructuralView<'a> {
    v3_getters!(
        copy layout: NpkgFatLayoutMode; copy version: u32; copy flags: u32; copy elf_kind: NpkgElfKind;
        copy verification_depth: u32; cref spec_id: [u8; 32]; cref contract_id: [u8; 32]; cref abi_id: [u8; 32];
        cref artifact_blake3: [u8; 32]; cref header_blake3: [u8; 32]; cref exec_text_blake3: [u8; 32];
        cref proof_table_blake3: [u8; 32]; copy exec_text_off: u64; copy exec_text_len: u64; copy payload_off: u64;
        copy payload_len: u64; copy proof_table_off: u64; copy proof_table_len: u64; copy total_file_len: u64;
        copy symtab_slice: &'a [u8]; copy metadata_slice: &'a [u8]; copy payload_slice: &'a [u8];
        copy exec_text_slice: &'a [u8]; copy witness_slice: &'a [u8]; copy approval_slice: &'a [u8];
        copy proof_table_slice: &'a [u8]; slice symbols: NpkgFlatSymbolEntry;
        slice fat_slices: NpkgFatSliceRecord<'a>; slice proof_entries: NpkgV3ProofEntry<'a>;
    );
    pub const fn is_fat_multi_isa(&self) -> bool { matches!(self.layout, NpkgFatLayoutMode::FatMultiIsa) }
    pub fn lms_signing_inputs_v3(&self) -> NpkgLmsSigningInputsV3 {
        NpkgLmsSigningInputsV3 {
            spec_id: self.spec_id, contract_id: self.contract_id, abi_id: self.abi_id, artifact_blake3: self.artifact_blake3,
            exec_text_blake3: self.exec_text_blake3, metadata_blake3: self.metadata_blake3, symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3, approval_blake3: self.approval_blake3, proof_table_blake3: self.proof_table_blake3,
            layout: self.layout, elf_kind: self.elf_kind, version: self.version, verification_depth: self.verification_depth,
        }
    }
    pub fn canonical_lms_signing_message_v3(&self) -> Vec<u8> { canonical_npkg_lms_signing_message_v3(&self.lms_signing_inputs_v3()) }
    pub fn canonical_embedded_lms_signing_message_v3(&self) -> Vec<u8> {
        let mut inputs = self.lms_signing_inputs_v3();
        inputs.approval_blake3 = *blake3::hash(b"").as_bytes();
        canonical_npkg_lms_signing_message_v3(&inputs)
    }
    pub fn exec_image_for_arch(&self, arch: NpkgExecArch) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        let arch_flags: Vec<bool> = self.symbols.iter().map(|s| Ok(NpkgExecArch::of_profile(resolve_symbol_isa_profile(s.isa())?) == Some(arch))).collect::<Result<_, NpkgV3Error>>()?;
        req_v3!(arch_flags.iter().any(|&m| m), NpkgV3ErrorKind::ExecArchAbsent, format!("no `{}` symbol", arch.as_str()));
        if arch_flags.iter().all(|&m| m) { return Ok(Cow::Borrowed(self.exec_text_slice)); }
        let mut image = vec![arch.trap_fill_byte(); self.exec_text_slice.len()];
        for (sym, &matches_arch) in self.symbols.iter().zip(arch_flags.iter()) {
            if matches_arch { let r = sym_rx_range(sym, self.exec_text_slice.len())?; image[r.clone()].copy_from_slice(&self.exec_text_slice[r]); }
        }
        Ok(Cow::Owned(image))
    }
    pub fn native_exec_image(&self) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        self.exec_image_for_arch(NpkgExecArch::native().ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::ExecArchAbsent, "no native arch"))?)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgExecArch { X86_64, Aarch64, Riscv64 }
impl NpkgExecArch {
    pub const fn native() -> Option<Self> {
        if cfg!(target_arch = "x86_64") { Some(Self::X86_64) } else if cfg!(target_arch = "aarch64") { Some(Self::Aarch64) } else if cfg!(target_arch = "riscv64") { Some(Self::Riscv64) } else { None }
    }
    pub const fn of_profile(p: NpkgCoreIsaProfile) -> Option<Self> {
        match p {
            NpkgCoreIsaProfile::X86_64Avx512Vl | NpkgCoreIsaProfile::X86_64Avx2 | NpkgCoreIsaProfile::X86_64Baseline => Some(Self::X86_64),
            NpkgCoreIsaProfile::Aarch64Neon => Some(Self::Aarch64), NpkgCoreIsaProfile::Riscv64 => Some(Self::Riscv64), NpkgCoreIsaProfile::Wasm32 => None,
        }
    }
    pub const fn trap_fill_byte(self) -> u8 { match self { Self::X86_64 => 0xCC, Self::Aarch64 | Self::Riscv64 => 0x00 } }
    pub const fn as_str(self) -> &'static str { match self { Self::X86_64 => "x86_64", Self::Aarch64 => "aarch64", Self::Riscv64 => "riscv64" } }
}

fn sym_rx_range(sym: &NpkgFlatSymbolEntry, max_len: usize) -> Result<Range<usize>, NpkgV3Error> {
    let start = usize::try_from(sym.exec_offset()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "sym offset overflow"))?;
    let end = usize::try_from(sym.size_bytes()).ok().and_then(|l| start.checked_add(l)).filter(|&e| e <= max_len)
        .ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("sym `{}` RX OOB", sym.name())))?;
    Ok(start..end)
}

#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint, pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub expected_statements: Option<&'a BTreeMap<(String, String), OptionBNoStdExprAst>>,
    pub symbol_bindings: Option<&'a BTreeMap<(String, String), DeltaCodeBinding>>, pub limits: KernelCheckLimits,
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
        NpkgV3ReplayPolicy { base_checkpoint, expected_symbol_spec_ids, expected_statements: Some(expected_statements), symbol_bindings: Some(symbol_bindings), limits }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ReplayedSymbolReceipt {
    symbol_name: String, isa_profile: NpkgCoreIsaProfile, target_root: String, spec_id: [u8; 32],
    artifact_blake3: [u8; 32], nld1_blake3: [u8; 32], kernel_report: BinaryDeltaKernelReport,
}
impl NpkgV3ReplayedSymbolReceipt {
    v3_getters!(
        str symbol_name: &str; copy isa_profile: NpkgCoreIsaProfile; str target_root: &str;
        cref spec_id: [u8; 32]; cref artifact_blake3: [u8; 32]; cref nld1_blake3: [u8; 32]; cref kernel_report: BinaryDeltaKernelReport;
    );
}

/// Sealed, private-constructor `.npkg` v3 replay witness (zero `Deserialize`, zero `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3SpecVerifiedView<'a> {
    structure: NpkgV3StructuralView<'a>, auth_verdict: NpkgAuthVerdict,
    replayed_symbols: Vec<NpkgV3ReplayedSymbolReceipt>, statement_bound: bool, code_bound: bool,
}
impl<'a> NpkgV3SpecVerifiedView<'a> {
    v3_getters!(
        cref structure: NpkgV3StructuralView<'a>; cref auth_verdict: NpkgAuthVerdict;
        slice replayed_symbols: NpkgV3ReplayedSymbolReceipt; copy statement_bound: bool; copy code_bound: bool;
    );
    pub const fn authenticated(&self) -> bool {
        match self.auth_verdict { NpkgAuthVerdict::Unauthenticated => false, NpkgAuthVerdict::KeylessBlake3Pin | NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_) => true }
    }
    pub const fn spec_verified(&self) -> bool { self.statement_bound && self.code_bound }
    pub const fn admitted(&self) -> bool { self.spec_verified() && self.authenticated() }
    pub const fn live_replayed(&self) -> bool { true }
    pub const fn independent_kernel_verified(&self) -> bool { false }
    pub fn replayed_symbol_count(&self) -> usize { self.replayed_symbols.len() }
}

fn read_arr<const N: usize>(bytes: &[u8], off: usize) -> Result<[u8; N], NpkgV3Error> {
    let s = off.checked_add(N).and_then(|e| bytes.get(off..e)).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "truncated .npkg v3 header"))?;
    let mut out = [0u8; N];
    out.copy_from_slice(s);
    Ok(out)
}
fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, NpkgV3Error> { Ok(u32::from_le_bytes(read_arr::<4>(bytes, off)?)) }
fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, NpkgV3Error> { Ok(u64::from_le_bytes(read_arr::<8>(bytes, off)?)) }
fn checked_slice<'a>(bytes: &'a [u8], off: u64, len: u64, name: &'static str) -> Result<&'a [u8], NpkgV3Error> {
    crate::npkg_core::checked_slice_with(bytes, off, len, name, |m| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, m))
}
fn decode_nul_padded(slice: &[u8], field: &'static str) -> Result<String, NpkgV3Error> {
    crate::npkg_core::decode_nul_padded_with(slice, field, |m| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, m))
}

fn map_v3_core_err(err: NpkgV3CoreError, context: &'static str) -> NpkgV3Error {
    let kind = match err {
        NpkgV3CoreError::UnverifiedDepthForbidden => NpkgV3ErrorKind::UnverifiedForbidden,
        NpkgV3CoreError::MissingProofTableFlag | NpkgV3CoreError::MissingEmbeddedNld1 | NpkgV3CoreError::ProofCountMismatch | NpkgV3CoreError::EmptyNld1Blob => NpkgV3ErrorKind::MissingEmbeddedNld1,
        NpkgV3CoreError::ProofPaddingTamper => NpkgV3ErrorKind::ProofTampered,
        NpkgV3CoreError::BadVersion | NpkgV3CoreError::BadProofEntrySize | NpkgV3CoreError::ProofTableUnaligned | NpkgV3CoreError::ProofTableOverflow
        | NpkgV3CoreError::ProofTableExceedsFile | NpkgV3CoreError::ProofTableOverlap | NpkgV3CoreError::SectionGeometryInvalid | NpkgV3CoreError::TruncatedProofTableHeader
        | NpkgV3CoreError::BadProofTableMagic | NpkgV3CoreError::NonZeroProofTableReserved | NpkgV3CoreError::ProofDirectoryExceedsSection | NpkgV3CoreError::ProofEntryCountExceedsMax
        | NpkgV3CoreError::Nld1BlobUnaligned | NpkgV3CoreError::Nld1BlobOverflow | NpkgV3CoreError::Nld1BlobExceedsSection | NpkgV3CoreError::Nld1BlobOverlapOrUnsorted
        | NpkgV3CoreError::ProofStackBoundMismatch | NpkgV3CoreError::ProofIsaWireIdMismatch | NpkgV3CoreError::Riscv64SliceInvalid | NpkgV3CoreError::Riscv64CodeMisaligned
        | NpkgV3CoreError::SecondaryContainerForbidden | NpkgV3CoreError::TruncatedDepTableHeader | NpkgV3CoreError::BadDepTableMagic | NpkgV3CoreError::NonZeroDepTableReserved
        | NpkgV3CoreError::DepCountExceedsMax | NpkgV3CoreError::DepTableLenMismatch => NpkgV3ErrorKind::StructuralInvalid,
    };
    NpkgV3Error::new(kind, format!("{context} ({err:?})"))
}

fn resolve_symbol_isa_profile(raw_isa: &str) -> Result<NpkgCoreIsaProfile, NpkgV3Error> {
    if let Some(exact) = NpkgCoreIsaProfile::parse_strict(raw_isa) { return Ok(exact); }
    if raw_isa == "x86_64" || raw_isa.starts_with("x86_64+") {
        return Ok(if raw_isa.contains("avx512") { NpkgCoreIsaProfile::X86_64Avx512Vl } else if raw_isa.contains("avx2") { NpkgCoreIsaProfile::X86_64Avx2 } else { NpkgCoreIsaProfile::X86_64Baseline });
    }
    if raw_isa == "aarch64" || raw_isa.starts_with("aarch64+") { return Ok(NpkgCoreIsaProfile::Aarch64Neon); }
    if raw_isa == "riscv64" || raw_isa.starts_with("riscv64+") || raw_isa.starts_with("riscv64-") { return Ok(NpkgCoreIsaProfile::Riscv64); }
    struct_err(format!("unsupported .npkg v3 symbol ISA `{raw_isa}`"))
}

/// Parses and structurally verifies an `.npkg` v3 container strictly in memory (`#![no_std]`).
pub fn verify_npkg_v3_structural_bytes<'a>(npkg_bytes: &'a [u8]) -> Result<NpkgV3StructuralView<'a>, NpkgV3Error> {
    reject_legacy_v1_v2_container(npkg_bytes)?;
    let file_len_u64 = u64::try_from(npkg_bytes.len()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "file len overflow"))?;
    req_v3!(npkg_bytes.len() >= NPKG_V3_HEADER_SIZE_USIZE && file_len_u64 <= NPKG_MAX_FILE_BYTES, NpkgV3ErrorKind::StructuralInvalid, "invalid .npkg v3 file length");
    let (magic, version, flags) = (read_arr::<8>(npkg_bytes, 0)?, hdr_u32(npkg_bytes, 8)?, hdr_u32(npkg_bytes, 12)?);
    req_v3!(magic == NPKG_MAGIC_V3 && version == NPKG_VERSION_V3 && (flags & !NPKG_V3_KNOWN_FLAGS_MASK) == 0, NpkgV3ErrorKind::StructuralInvalid, "invalid .npkg v3 magic/version/flags");

    let [spec_id, contract_id, abi_id, artifact_blake3] = [read_arr::<32>(npkg_bytes, 16)?, read_arr::<32>(npkg_bytes, 48)?, read_arr::<32>(npkg_bytes, 80)?, read_arr::<32>(npkg_bytes, 112)?];
    let (symtab_off, symtab_count, symtab_entry_size) = (hdr_u64(npkg_bytes, 144)?, hdr_u32(npkg_bytes, 152)?, hdr_u32(npkg_bytes, 156)?);
    let (metadata_off, metadata_len, payload_off, payload_len) = (hdr_u64(npkg_bytes, 160)?, hdr_u64(npkg_bytes, 168)?, hdr_u64(npkg_bytes, 176)?, hdr_u64(npkg_bytes, 184)?);
    let (exec_text_off, exec_text_len, witness_off, witness_len) = (hdr_u64(npkg_bytes, 192)?, hdr_u64(npkg_bytes, 200)?, hdr_u64(npkg_bytes, 208)?, hdr_u64(npkg_bytes, 216)?);
    let (approval_off, approval_len, total_file_len, reserved_zero) = (hdr_u64(npkg_bytes, 224)?, hdr_u64(npkg_bytes, 232)?, hdr_u64(npkg_bytes, 240)?, hdr_u64(npkg_bytes, 248)?);
    let [symtab_blake3, metadata_blake3, payload_blake3, exec_text_blake3, witness_blake3, approval_blake3, ext_hdr_blake3_claimed, header_blake3] = [
        read_arr::<32>(npkg_bytes, 256)?, read_arr::<32>(npkg_bytes, 288)?, read_arr::<32>(npkg_bytes, 320)?, read_arr::<32>(npkg_bytes, 352)?,
        read_arr::<32>(npkg_bytes, 384)?, read_arr::<32>(npkg_bytes, 416)?, read_arr::<32>(npkg_bytes, 448)?, read_arr::<32>(npkg_bytes, 480)?,
    ];
    let ext_hdr_64 = read_arr::<64>(npkg_bytes, NPKG_HEADER_SIZE)?;
    let (proof_table_off, proof_table_len, proof_table_count, proof_table_entry_size, verification_depth, v3_reserved_zero, proof_table_blake3) = (
        hdr_u64(npkg_bytes, 512)?, hdr_u64(npkg_bytes, 520)?, hdr_u32(npkg_bytes, 528)?, hdr_u32(npkg_bytes, 532)?,
        hdr_u32(npkg_bytes, 536)?, hdr_u32(npkg_bytes, 540)?, read_arr::<32>(npkg_bytes, 544)?,
    );
    req_v3!(reserved_zero == 0 && v3_reserved_zero == 0 && total_file_len == file_len_u64, NpkgV3ErrorKind::StructuralInvalid, "invalid reserved field or total_file_len");
    req_v3!(ct_root_eq(&compute_v3_ext_header_blake3(&ext_hdr_64), &ext_hdr_blake3_claimed), NpkgV3ErrorKind::ProofTampered, "ext header BLAKE3 mismatch");
    req_v3!(ct_root_eq(blake3::hash(&npkg_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes(), &header_blake3), NpkgV3ErrorKind::ProofTampered, "header BLAKE3 mismatch");

    let elf_kind = match ((flags & NPKG_FLAG_ELF_EXEC) != 0, (flags & NPKG_FLAG_ELF_DYN) != 0) {
        (true, false) => NpkgElfKind::Exec, (false, true) => NpkgElfKind::Dyn,
        (false, false) | (true, true) => return struct_err("exactly one of ELF_EXEC or ELF_DYN must be set"),
    };
    req_v3!(
        ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) == (exec_text_len > 0) && ((flags & NPKG_FLAG_HAS_WITNESS) != 0) == (witness_len > 0)
            && ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) == (approval_len > 0)
            && usize::try_from(symtab_entry_size).ok() == Some(NPKG_SYMTAB_ENTRY_SIZE) && symtab_count != 0 && symtab_count <= NPKG_MAX_SYMBOLS
            && metadata_len != 0 && metadata_len <= NPKG_MAX_METADATA_BYTES
            && payload_len != 0 && payload_off % NPKG_PAGE_SIZE == 0 && exec_text_len != 0 && exec_text_off % NPKG_PAGE_SIZE == 0,
        NpkgV3ErrorKind::StructuralInvalid, "header section flags/sizes/alignment invalid"
    );
    validate_npkg_v3_section_layout(version, flags, verification_depth, file_len_u64, symtab_count, payload_off, payload_len, exec_text_off, exec_text_len, proof_table_off, proof_table_len, proof_table_count, proof_table_entry_size)
        .map_err(|e| map_v3_core_err(e, "verus validate_npkg_v3_section_layout"))?;

    let symtab_len = u64::from(symtab_count).checked_mul(u64::from(symtab_entry_size)).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab len overflow"))?;
    let symtab_slice = checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(npkg_bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_slice(npkg_bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_slice(npkg_bytes, approval_off, approval_len, "approval")?;
    let proof_table_slice = checked_slice(npkg_bytes, proof_table_off, proof_table_len, "proof_table")?;

    let mut regions = vec![(0usize, NPKG_V3_HEADER_SIZE_USIZE, "header_v3")];
    for &(off, len, name) in &[(symtab_off, symtab_len, "symtab"), (metadata_off, metadata_len, "metadata"), (exec_text_off, exec_text_len, "exec_text"), (payload_off, payload_len, "payload"), (witness_off, witness_len, "witness"), (approval_off, approval_len, "approval"), (proof_table_off, proof_table_len, "proof_table")] {
        if len > 0 {
            let s = usize::try_from(off).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, name))?;
            let e = usize::try_from(len).ok().and_then(|l| s.checked_add(l)).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, name))?;
            regions.push((s, e, name));
        }
    }
    crate::npkg_core::verify_zero_gaps_with(
        npkg_bytes, &mut regions,
        |p, n| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("regions `{p}` and `{n}` overlap")),
        |_, b, off| NpkgV3Error::new(NpkgV3ErrorKind::ProofTampered, format!("non-zero padding 0x{b:02x} at {off}")),
    )?;
    req_v3!(
        [(symtab_slice, &symtab_blake3), (metadata_slice, &metadata_blake3), (exec_text_slice, &exec_text_blake3), (payload_slice, &payload_blake3), (witness_slice, &witness_blake3), (approval_slice, &approval_blake3), (proof_table_slice, &proof_table_blake3)]
            .iter().all(|(s, e)| ct_root_eq(blake3::hash(s).as_bytes(), e)) && ct_root_eq(&artifact_blake3, &payload_blake3),
        NpkgV3ErrorKind::ProofTampered, ".npkg v3 section BLAKE3 mismatch"
    );

    let (layout, sym_count_usize) = (NpkgFatLayoutMode::from_is_fat_flag(flags), usize::try_from(symtab_count).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab_count"))?);
    let (mut symbols, mut sym_stack_bounds, mut sym_isa_wire_ids, mut sym_profiles) = (Vec::with_capacity(sym_count_usize), Vec::with_capacity(sym_count_usize), Vec::with_capacity(sym_count_usize), Vec::with_capacity(sym_count_usize));
    let (mut seen_single, mut seen_fat) = (BTreeSet::new(), BTreeSet::new());
    for idx in 0..sym_count_usize {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &symtab_slice[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded(&entry[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let (offset, size, stack_bound, sym_reserved) = (hdr_u32(entry, 64)?, hdr_u32(entry, 68)?, hdr_u32(entry, 72)?, hdr_u32(entry, 76)?);
        req_v3!(sym_reserved == 0 && size != 0, NpkgV3ErrorKind::StructuralInvalid, "symtab invalid reserved/size");
        validate_npkg_header_geometry(file_len_u64, NPKG_V3_HEADER_SIZE, exec_text_off, exec_text_len, u64::from(offset), u64::from(size))
            .map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab exceeds exec_text"))?;
        let isa_raw = decode_nul_padded(&entry[80..80 + NPKG_SYM_ISA_MAX], "sym.isa")?;
        let profile = resolve_symbol_isa_profile(&isa_raw)?;
        if let Some(isa) = match profile { NpkgCoreIsaProfile::Riscv64 => Some(TargetIsa::Riscv64), NpkgCoreIsaProfile::Aarch64Neon => Some(TargetIsa::Aarch64), NpkgCoreIsaProfile::X86_64Baseline | NpkgCoreIsaProfile::X86_64Avx2 | NpkgCoreIsaProfile::X86_64Avx512Vl | NpkgCoreIsaProfile::Wasm32 => None } {
            validate_isa_code_slice(isa, u64::from(offset), u64::from(size), exec_text_len).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol not 4-byte aligned"))?;
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => { req_v3!(NpkgCoreIsaProfile::parse_strict(&isa_raw).is_some() && seen_fat.insert((name.clone(), isa_raw.clone())), NpkgV3ErrorKind::StructuralInvalid, "invalid/duplicate fat symbol"); },
            NpkgFatLayoutMode::SingleIsa => { req_v3!(sym_profiles.first().is_none_or(|&fp| fp == profile) && seen_single.insert(name.clone()), NpkgV3ErrorKind::StructuralInvalid, "non-homogeneous or duplicate single-ISA symbol"); },
        }
        sym_stack_bounds.push(stack_bound); sym_isa_wire_ids.push(profile.wire_id()); sym_profiles.push(profile);
        symbols.push(crate::npkg_core::new_flat_symbol_entry_internal(name, offset, size, stack_bound, isa_raw));
    }

    verify_v3_exec_text_coverage_and_padding(exec_text_slice, &symbols, &sym_profiles)?;
    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => {
            let &single_profile = sym_profiles.first().ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symtab empty"))?;
            let bound = verify_or_borrow_isa_code(payload_slice, elf_kind, single_profile)?;
            req_v3!(bound.as_ref() == exec_text_slice, NpkgV3ErrorKind::ArtifactBindingMismatch, "payload executable bytes != exec_text");
            Vec::new()
        }
        NpkgFatLayoutMode::FatMultiIsa => decode_v3_nfat_directory(payload_slice, elf_kind, exec_text_slice, &symbols, &sym_profiles)?,
    };

    let pt_hdr = parse_npkg_v3_proof_table_header(proof_table_slice, symtab_count).map_err(|e| map_v3_core_err(e, "verus parse_npkg_v3_proof_table_header"))?;
    let (mut geoms, mut raw_entries) = (Vec::with_capacity(sym_count_usize), Vec::with_capacity(sym_count_usize));
    for idx in 0..sym_count_usize {
        let off = (NPKG_PROOF_TABLE_HEADER_BYTES as usize).saturating_add(idx.saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize));
        let e = &proof_table_slice[off..off.saturating_add(NPKG_PROOF_ENTRY_BYTES as usize)];
        req_v3!(hdr_u32(e, 188)? == 0, NpkgV3ErrorKind::StructuralInvalid, "proof_table reserved non-zero");
        geoms.push(NpkgV3ProofEntryGeom { nld1_off: hdr_u64(e, 160)?, nld1_len: hdr_u64(e, 168)?, stack_bound_bytes: hdr_u32(e, 176)?, isa_wire_id: hdr_u32(e, 180)?, verification_depth: hdr_u32(e, 184)? });
        raw_entries.push((read_arr::<32>(e, 0)?, read_arr::<32>(e, 32)?, read_arr::<32>(e, 64)?, read_arr::<32>(e, 96)?, read_arr::<32>(e, 128)?, decode_nul_padded(&e[192..256], "proof_entry.target_root")?));
    }
    validate_npkg_v3_proof_bijection(proof_table_len, pt_hdr.dir_end, &geoms, &sym_stack_bounds, &sym_isa_wire_ids).map_err(|e| map_v3_core_err(e, "verus proof bijection"))?;
    validate_npkg_v3_proof_table_zero_gaps(proof_table_slice, pt_hdr.dir_end, &geoms).map_err(|e| map_v3_core_err(e, "verus proof zero gaps"))?;

    let mut proof_entries = Vec::with_capacity(sym_count_usize);
    for (idx, ((geom, (es, ec, ea, eart, enld, target_root)), (sym, &profile))) in geoms.into_iter().zip(raw_entries).zip(symbols.iter().zip(sym_profiles.iter())).enumerate() {
        req_v3!(ct_root_eq(&ec, &contract_id) && ct_root_eq(&ea, &abi_id), NpkgV3ErrorKind::ArtifactBindingMismatch, "proof_table contract_id/abi_id mismatch");
        let rx_bytes = &exec_text_slice[sym_rx_range(sym, exec_text_slice.len())?];
        req_v3!(ct_root_eq(blake3::hash(rx_bytes).as_bytes(), &eart), NpkgV3ErrorKind::ArtifactBindingMismatch, "proof_table artifact_blake3 != RX bytes");
        let nld1_slice = checked_slice(proof_table_slice, geom.nld1_off, geom.nld1_len, "embedded_nld1")?;
        req_v3!(ct_root_eq(blake3::hash(nld1_slice).as_bytes(), &enld), NpkgV3ErrorKind::ProofTampered, "embedded NLD1 BLAKE3 mismatch");
        let _ = decode_binary_delta_export_with_limit(nld1_slice, MAX_DELTA_WIRE_BYTES).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::ProofTampered, format!("invalid NLD1 wire: {e}")))?;
        proof_entries.push(NpkgV3ProofEntry { symbol_index: idx, symbol_name: sym.name().to_owned(), isa_profile: profile, spec_id: es, contract_id: ec, abi_id: ea, artifact_blake3: eart, nld1_blake3: enld, stack_bound_bytes: geom.stack_bound_bytes, verification_depth: geom.verification_depth, target_root, nld1_slice, rx_bytes });
    }
    Ok(NpkgV3StructuralView {
        layout, version, flags, elf_kind, verification_depth, spec_id, contract_id, abi_id, artifact_blake3,
        header_blake3, symtab_blake3, metadata_blake3, payload_blake3, exec_text_blake3, witness_blake3,
        approval_blake3, proof_table_blake3, exec_text_off, exec_text_len, payload_off, payload_len,
        proof_table_off, proof_table_len, total_file_len, symtab_slice, metadata_slice, payload_slice,
        exec_text_slice, witness_slice, approval_slice, proof_table_slice, symbols, fat_slices, proof_entries,
    })
}

fn verify_v3_gap_padding_for_isa(gap: &[u8], gap_offset: usize, isa: NpkgCoreIsaProfile) -> Result<(), NpkgV3Error> {
    if gap.is_empty() || gap.iter().all(|&b| b == 0) { return Ok(()); }
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline | NpkgCoreIsaProfile::X86_64Avx2 | NpkgCoreIsaProfile::X86_64Avx512Vl => {
            req_v3!(gap.iter().all(|&b| matches!(b, 0x00 | 0x90 | 0xcc)), NpkgV3ErrorKind::ProofTampered, "unverified x86_64 gap byte"); Ok(())
        }
        NpkgCoreIsaProfile::Wasm32 => fail(NpkgV3ErrorKind::ProofTampered, "non-zero gap in wasm32/mixed span"),
        NpkgCoreIsaProfile::Aarch64Neon | NpkgCoreIsaProfile::Riscv64 => {
            let nop = if matches!(isa, NpkgCoreIsaProfile::Aarch64Neon) { [0x1f, 0x20, 0x03, 0xd5] } else { [0x13, 0x00, 0x00, 0x00] };
            req_v3!(gap_offset % 4 == 0 && gap.len() % 4 == 0 && gap.chunks_exact(4).all(|c| c == [0, 0, 0, 0] || c == nop), NpkgV3ErrorKind::ProofTampered, "unverified 4-byte ISA gap word"); Ok(())
        }
    }
}

fn verify_v3_exec_text_coverage_and_padding(exec_text_slice: &[u8], symbols: &[NpkgFlatSymbolEntry], sym_profiles: &[NpkgCoreIsaProfile]) -> Result<(), NpkgV3Error> {
    req_v3!(!symbols.is_empty() && symbols.len() == sym_profiles.len(), NpkgV3ErrorKind::StructuralInvalid, "missing symbols");
    let mut intervals: Vec<(usize, usize, NpkgCoreIsaProfile)> = symbols.iter().zip(sym_profiles.iter())
        .map(|(s, &p)| { let r = sym_rx_range(s, exec_text_slice.len())?; Ok((r.start, r.end, p)) }).collect::<Result<_, NpkgV3Error>>()?;
    intervals.sort_by_key(|&(s, e, _)| (s, e));
    let (mut cursor, mut prev_profile) = (0usize, None);
    for &(start, end, profile) in &intervals {
        req_v3!(start >= cursor, NpkgV3ErrorKind::StructuralInvalid, "overlapping executable symbol spans");
        let gap_isa = match prev_profile { None => profile, Some(pp) if pp == profile => profile, Some(_) => NpkgCoreIsaProfile::Wasm32 };
        verify_v3_gap_padding_for_isa(&exec_text_slice[cursor..start], cursor, gap_isa)?;
        cursor = end; prev_profile = Some(profile);
    }
    if let Some(last) = prev_profile { verify_v3_gap_padding_for_isa(&exec_text_slice[cursor..], cursor, last)?; }
    Ok(())
}

fn verify_v3_elf64_pt_dynamic(elf_bytes: &[u8], pt_loads: &[PtLoadEntry], dyn_off: u64, dyn_vaddr: u64, dyn_filesz: u64) -> Result<(), NpkgV3Error> {
    let dyn_slice = checked_slice(elf_bytes, dyn_off, dyn_filesz, "elf_pt_dynamic")?;
    let dyn_vend = dyn_vaddr.checked_add(dyn_filesz).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "PT_DYNAMIC vaddr overflow"))?;
    let mut mapped_ok = false;
    for seg in pt_loads.iter().filter(|s| (s.p_flags & PF_X) == 0) {
        if seg.p_vaddr.checked_add(seg.p_filesz).is_some_and(|ve| dyn_vaddr >= seg.p_vaddr && dyn_vend <= ve) {
            let moff = seg.p_offset.checked_add(dyn_vaddr - seg.p_vaddr).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "PT_DYNAMIC mapped off"))?;
            req_v3!(checked_slice(elf_bytes, moff, dyn_filesz, "elf_pt_dynamic_mapped")? == dyn_slice, NpkgV3ErrorKind::StructuralInvalid, "PT_DYNAMIC split-view");
            mapped_ok = true; break;
        }
    }
    req_v3!(mapped_ok, NpkgV3ErrorKind::StructuralInvalid, "PT_DYNAMIC not mapped in non-exec PT_LOAD");
    let (mut saw_null, mut off) = (false, 0usize);
    while off.saturating_add(16) <= dyn_slice.len() {
        let (d_tag, val_u64) = (hdr_u64(dyn_slice, off)? as i64, hdr_u64(dyn_slice, off.saturating_add(8))?);
        if d_tag == 0 { saw_null = true; break; }
        req_v3!(matches!(d_tag, 4 | 5 | 6 | 10 | 14 | 0x6fff_fef5) || (d_tag == 11 && val_u64 == 24), NpkgV3ErrorKind::StructuralInvalid, format!("non-allowlisted dynamic tag 0x{d_tag:x}"));
        off = off.saturating_add(16);
    }
    req_v3!(saw_null, NpkgV3ErrorKind::StructuralInvalid, "PT_DYNAMIC missing DT_NULL");
    Ok(())
}

fn verify_v3_elf64_payload_for_isa(elf_bytes: &[u8], elf_kind: NpkgElfKind, isa_profile: NpkgCoreIsaProfile) -> Result<Vec<u8>, NpkgV3Error> {
    let target_isa = match isa_profile {
        NpkgCoreIsaProfile::X86_64Avx512Vl | NpkgCoreIsaProfile::X86_64Avx2 | NpkgCoreIsaProfile::X86_64Baseline => TargetIsa::X86_64,
        NpkgCoreIsaProfile::Aarch64Neon => TargetIsa::Aarch64, NpkgCoreIsaProfile::Riscv64 => TargetIsa::Riscv64,
        NpkgCoreIsaProfile::Wasm32 => return struct_err("wasm32 slice must not contain ELF64"),
    };
    let hdr = parse_elf64_header_for_isa(elf_bytes, target_isa).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("ELF64 header invalid: {e:?}")))?;
    req_v3!(hdr.e_type == match elf_kind { NpkgElfKind::Exec => ET_EXEC, NpkgElfKind::Dyn => ET_DYN } && hdr.e_phnum != 0, NpkgV3ErrorKind::StructuralInvalid, "ELF64 e_type/e_phnum invalid");
    validate_isa_entry_point(target_isa, hdr.e_entry).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("ELF64 e_entry misaligned: {e:?}")))?;
    if matches!(elf_kind, NpkgElfKind::Exec) { validate_static_pvh_phdr_and_shdr(elf_bytes, &hdr).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("PVH audit: {e:?}")))?; }

    let (phoff, phent) = (usize::try_from(hdr.e_phoff).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "e_phoff"))?, usize::from(ELF64_PHENTSIZE));
    let (mut pt_loads, mut pt_dynamic, mut entry_in_pf_x) = (Vec::new(), None, false);
    for idx in 0..usize::from(hdr.e_phnum) {
        let base = idx.checked_mul(phent).and_then(|o| phoff.checked_add(o)).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "phdr overflow"))?;
        let (p_type, p_flags) = (hdr_u32(elf_bytes, base)?, hdr_u32(elf_bytes, base.saturating_add(4))?);
        req_v3!(p_type != PT_INTERP && p_type != PT_TLS && !(p_type == PT_GNU_STACK && (p_flags & PF_X) != 0), NpkgV3ErrorKind::StructuralInvalid, "forbidden ELF64 phdr or exec stack");
        if p_type == PT_DYNAMIC || p_type == PT_LOAD {
            let (p_offset, p_vaddr, p_paddr, p_filesz, p_memsz) = (hdr_u64(elf_bytes, base.saturating_add(8))?, hdr_u64(elf_bytes, base.saturating_add(16))?, hdr_u64(elf_bytes, base.saturating_add(24))?, hdr_u64(elf_bytes, base.saturating_add(32))?, hdr_u64(elf_bytes, base.saturating_add(40))?);
            if p_type == PT_DYNAMIC {
                req_v3!(!matches!(elf_kind, NpkgElfKind::Exec) && pt_dynamic.is_none() && p_filesz == p_memsz && p_filesz != 0 && (p_filesz % 16) == 0, NpkgV3ErrorKind::StructuralInvalid, "invalid PT_DYNAMIC");
                pt_dynamic = Some((p_offset, p_vaddr, p_filesz));
            } else {
                req_v3!((p_flags & (PF_W | PF_X)) != (PF_W | PF_X), NpkgV3ErrorKind::StructuralInvalid, "PT_LOAD violates W^X");
                if hdr.e_entry != 0 && (p_flags & PF_X) != 0 && p_vaddr.checked_add(p_filesz).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "PF_X overflow"))?.gt(&hdr.e_entry) && hdr.e_entry >= p_vaddr {
                    entry_in_pf_x = true;
                }
                pt_loads.push(PtLoadEntry { p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz });
            }
        }
    }
    req_v3!(!pt_loads.is_empty(), NpkgV3ErrorKind::StructuralInvalid, "zero PT_LOAD segments");
    pt_loads.sort_by_key(|s| s.p_vaddr);
    let elf_len_u64 = u64::try_from(elf_bytes.len()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "ELF64 size"))?;
    validate_pt_load_geometry(&pt_loads, elf_len_u64).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("PT_LOAD geometry: {e:?}")))?;
    match elf_kind {
        NpkgElfKind::Exec => validate_pvh_physical_placement(&pt_loads).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("PVH placement: {e:?}")))?,
        NpkgElfKind::Dyn => validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("page congruence: {e:?}")))?,
    }
    req_v3!(hdr.e_entry == 0 || entry_in_pf_x, NpkgV3ErrorKind::StructuralInvalid, "e_entry outside PF_X");
    if let Some((doff, dv, dsz)) = pt_dynamic { verify_v3_elf64_pt_dynamic(elf_bytes, &pt_loads, doff, dv, dsz)?; }

    let exec_segs: Vec<&PtLoadEntry> = pt_loads.iter().filter(|s| (s.p_flags & PF_X) != 0).collect();
    req_v3!(exec_segs.len() == 1 && exec_segs[0].p_filesz == exec_segs[0].p_memsz && exec_segs[0].p_filesz != 0, NpkgV3ErrorKind::StructuralInvalid, "ELF64 must have exactly one non-empty file-backed PF_X PT_LOAD");
    Ok(checked_slice(elf_bytes, exec_segs[0].p_offset, exec_segs[0].p_filesz, "elf_pf_x")?.to_vec())
}

fn decode_v3_nfat_directory<'a>(payload: &'a [u8], elf_kind: NpkgElfKind, exec_text_slice: &[u8], symbols: &[NpkgFlatSymbolEntry], sym_profiles: &[NpkgCoreIsaProfile]) -> Result<Vec<NpkgFatSliceRecord<'a>>, NpkgV3Error> {
    let nfat_hdr = parse_nfat_header(payload).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("NFAT header: {e:?}")))?;
    let count_usize = usize::try_from(nfat_hdr.slice_count).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "NFAT count"))?;
    let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "NFAT len"))?;
    let (mut entries, mut meta) = (Vec::with_capacity(count_usize), Vec::with_capacity(count_usize));
    for idx in 0..count_usize {
        let entry: NfatSliceEntry = parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("NFAT[{idx}]: {e:?}")))?;
        let isa_profile = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "unknown ISA wire_id"))?;
        let rec_off = NFAT_HEADER_BYTES.saturating_add(idx.saturating_mul(NFAT_RECORD_BYTES));
        entries.push(entry); meta.push((isa_profile, read_arr::<32>(payload, rec_off.saturating_add(32))?));
    }
    let _ = verify_nfat_slice_table_and_zero_gaps(payload, nfat_hdr.dir_end, &entries, NFAT_SLICE_ALIGN_8, payload_len_u64)
        .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, format!("NFAT gaps: {e:?}")))?;

    let (mut records, mut covered_isas) = (Vec::with_capacity(count_usize), BTreeSet::new());
    for (entry, (isa_profile, rec_b3)) in entries.into_iter().zip(meta) {
        let slice_bytes = checked_slice(payload, entry.offset, entry.len, "fat_payload_slice")?;
        req_v3!(ct_root_eq(blake3::hash(slice_bytes).as_bytes(), &rec_b3), NpkgV3ErrorKind::ProofTampered, "fat slice BLAKE3 mismatch");
        let span = symbols.iter().zip(sym_profiles.iter()).filter(|(_, &p)| p == isa_profile).fold(None::<(usize, usize)>, |acc, (sym, _)| {
            let (lo, hi) = (sym.exec_offset() as usize, (sym.exec_offset() as usize).saturating_add(sym.size_bytes() as usize));
            Some(acc.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))))
        });
        let Some((lo, hi)) = span else { return fail(NpkgV3ErrorKind::ArtifactBindingMismatch, "orphan NFAT payload slice"); };
        let bound_code = verify_or_borrow_isa_code(slice_bytes, elf_kind, isa_profile)?;
        let end = lo.checked_add(bound_code.len()).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::ArtifactBindingMismatch, "NFAT span overflow"))?;
        let cross_overlap = symbols.iter().zip(sym_profiles.iter()).any(|(sym, &p)| { let s = sym.exec_offset() as usize; p != isa_profile && s < end && s.saturating_add(sym.size_bytes() as usize) > lo });
        req_v3!(end >= hi && end <= exec_text_slice.len() && bound_code.as_ref() == &exec_text_slice[lo..end] && !cross_overlap, NpkgV3ErrorKind::ArtifactBindingMismatch, "NFAT exec bytes != exec_text");
        covered_isas.insert(isa_profile);
        records.push(crate::npkg_core::new_fat_slice_record_internal(isa_profile, entry.offset, entry.len, rec_b3, slice_bytes));
    }
    req_v3!(sym_profiles.iter().all(|p| covered_isas.contains(p)), NpkgV3ErrorKind::ArtifactBindingMismatch, "missing NFAT slice for symtab ISA");
    Ok(records)
}

fn verify_or_borrow_isa_code<'a>(bytes: &'a [u8], elf_kind: NpkgElfKind, isa: NpkgCoreIsaProfile) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
    if bytes.starts_with(&ELF_MAGIC) { Ok(Cow::Owned(verify_v3_elf64_payload_for_isa(bytes, elf_kind, isa)?)) } else { Ok(Cow::Borrowed(bytes)) }
}
fn verify_optional_pin(actual: &[u8; 32], expected: Option<[u8; 32]>, kind: NpkgV3ErrorKind, msg: &str) -> Result<(), NpkgV3Error> {
    req_v3!(expected.is_none_or(|e| ct_root_eq(actual, &e)), kind, msg);
    Ok(())
}

/// Authenticate publisher identity / optional pins + enforce production dev-key firewall.
pub fn verify_npkg_v3_auth(structure: &NpkgV3StructuralView<'_>, auth: &NpkgV3Auth<'_>) -> Result<NpkgAuthVerdict, NpkgV3Error> {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins { expected_spec_id, expected_exec_text_blake3, expected_artifact_blake3 } => {
            verify_optional_pin(structure.spec_id(), *expected_spec_id, NpkgV3ErrorKind::SpecIdMismatch, "spec_id pin mismatch")?;
            verify_optional_pin(structure.exec_text_blake3(), *expected_exec_text_blake3, NpkgV3ErrorKind::ArtifactBindingMismatch, "exec_text_blake3 pin mismatch")?;
            verify_optional_pin(structure.artifact_blake3(), *expected_artifact_blake3, NpkgV3ErrorKind::ArtifactBindingMismatch, "artifact_blake3 pin mismatch")?;
            Ok(if expected_exec_text_blake3.is_some() && expected_artifact_blake3.is_some() { NpkgAuthVerdict::KeylessBlake3Pin } else { NpkgAuthVerdict::Unauthenticated })
        }
        NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature, custody } | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey, signature, custody } => {
            enforce_release_lms_key_custody(pubkey, *custody)?;
            let embedded = matches!(auth, NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey: _, signature: _, custody: _ });
            req_v3!(!embedded || !structure.approval_slice().is_empty(), NpkgV3ErrorKind::LmsSignatureInvalid, "embedded LMS requires non-empty approval");
            let msg = if embedded { structure.canonical_embedded_lms_signing_message_v3() } else { structure.canonical_lms_signing_message_v3() };
            Ok(NpkgAuthVerdict::LmsVerified(verify_lms_signature(pubkey, signature, &msg).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::LmsSignatureInvalid, format!("LMS v3 failed: {e}")))?))
        }
        NpkgV3Auth::PinnedHssSignatureV3 { pubkey, signature, custody } => {
            enforce_release_hss_key_custody(pubkey, *custody)?;
            Ok(NpkgAuthVerdict::HssVerified(verify_hss_signature(pubkey, &structure.canonical_lms_signing_message_v3(), signature).map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::LmsSignatureInvalid, format!("HSS v3 failed: {e}")))?))
        }
    }
}

/// Complete `#![no_std]` `.npkg` v3 verifier & UNCONDITIONAL embedded `NLD1` CIC replayer.
pub fn verify_npkg_v3_and_replay_nld1<'a>(npkg_bytes: &'a [u8], auth: &NpkgV3Auth<'_>, replay_policy: &NpkgV3ReplayPolicy<'_>) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
    let structure = verify_npkg_v3_structural_bytes(npkg_bytes)?;
    let auth_verdict = verify_npkg_v3_auth(&structure, auth)?;
    let (kernel, mut replayed_symbols) = (NoStdLeanKernel::new(), Vec::with_capacity(structure.proof_entries().len()));
    for entry in structure.proof_entries() {
        let key = (entry.isa_profile().as_str().to_owned(), entry.symbol_name().to_owned());
        if let Some(specs) = replay_policy.expected_symbol_spec_ids {
            req_v3!(specs.get(&key).is_some_and(|exp| ct_root_eq(entry.spec_id(), exp)), NpkgV3ErrorKind::SpecIdMismatch, "symbol spec_id mismatch");
        }
        req_v3!(!replay_policy.base_checkpoint.base_decl_names().contains(entry.target_root()), NpkgV3ErrorKind::MissingEmbeddedNld1, "target_root already in base");
        let expected_stmt = replay_policy.expected_statements.and_then(|m| m.get(&key).cloned());
        let binding = replay_policy.symbol_bindings.and_then(|m| m.get(&key));
        req_v3!(replay_policy.expected_statements.is_none() || expected_stmt.is_some(), NpkgV3ErrorKind::UnboundStatement, "symbol missing from expected_statements");
        req_v3!(replay_policy.symbol_bindings.is_none() || binding.is_some(), NpkgV3ErrorKind::BindingRequired, "symbol missing from symbol_bindings");
        req_v3!(binding.is_none() || expected_stmt.is_some(), NpkgV3ErrorKind::UnboundStatement, "code binding requires expected_statement");

        let policy = DeltaVerifyPolicy { target_root: Some(entry.target_root().to_owned()), expected_statement: expected_stmt, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: replay_policy.limits };
        let replayed = match binding {
            Some(b) => kernel.verify_binary_delta_export_with_code_binding(replay_policy.base_checkpoint, entry.nld1_slice(), &policy, b, entry.rx_bytes()),
            None => kernel.verify_binary_delta_export(replay_policy.base_checkpoint, entry.nld1_slice(), &policy),
        };
        let report = replayed.map_err(|e| NpkgV3Error::new(match e.code {
            E_DELTA_CODE_BINDING_MISMATCH => NpkgV3ErrorKind::CodeBindingMismatch,
            E_DELTA_CODE_NOT_REFERENCED => NpkgV3ErrorKind::CodeNotReferenced,
            E_DELTA_MEANING_CLOSURE_MISMATCH => NpkgV3ErrorKind::MeaningClosureMismatch,
            _ => NpkgV3ErrorKind::ReplayFailed,
        }, format!("NoStdLeanKernel CIC replay rejected `{}` ({}): {e}", entry.symbol_name(), entry.isa_profile().as_str())))?;
        req_v3!(binding.is_none() || report.meaning_closure_blake3().is_some(), NpkgV3ErrorKind::CodeBindingMismatch, "missing meaning closure");
        req_v3!(report.delta_checked_decls() > 0 && report.delta_checked_theorems() > 0, NpkgV3ErrorKind::MissingEmbeddedNld1, "zero delta theorems");
        replayed_symbols.push(NpkgV3ReplayedSymbolReceipt {
            symbol_name: entry.symbol_name().to_owned(), isa_profile: entry.isa_profile(), target_root: entry.target_root().to_owned(),
            spec_id: *entry.spec_id(), artifact_blake3: *entry.artifact_blake3(), nld1_blake3: *entry.nld1_blake3(), kernel_report: report,
        });
    }
    req_v3!(replayed_symbols.len() == structure.symbols().len() && !replayed_symbols.is_empty(), NpkgV3ErrorKind::MissingEmbeddedNld1, "incomplete replay coverage");
    let code_bound = replay_policy.symbol_bindings.is_some() && replayed_symbols.iter().all(|r| r.kernel_report().meaning_closure_blake3().is_some());
    Ok(NpkgV3SpecVerifiedView { structure, auth_verdict, replayed_symbols, statement_bound: replay_policy.expected_statements.is_some(), code_bound })
}

pub const fn npkg_v3_auth_is_unauthenticated(auth: &NpkgV3Auth<'_>) -> bool {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins { expected_spec_id: _, expected_exec_text_blake3, expected_artifact_blake3 } => expected_exec_text_blake3.is_none() || expected_artifact_blake3.is_none(),
        NpkgV3Auth::PinnedLmsSignatureV3 { pubkey: _, signature: _, custody: _ } | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 { pubkey: _, signature: _, custody: _ } | NpkgV3Auth::PinnedHssSignatureV3 { pubkey: _, signature: _, custody: _ } => false,
    }
}

fn native_exec_len_and_hash(view: &NpkgV3SpecVerifiedView<'_>) -> Result<(usize, [u8; 32]), NpkgV3Error> {
    let img = view.structure().native_exec_image()?;
    Ok((img.len(), *blake3::hash(img.as_ref()).as_bytes()))
}

/// Code-bound `.npkg` v3 replay proof (minted only by [`verify_npkg_v3_and_replay_code_bound`]).
///
/// ```compile_fail,E0451
/// # use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView};
/// # fn forge<'a>(view: NpkgV3SpecVerifiedView<'a>) -> NpkgV3CodeBound<'a> {
/// NpkgV3CodeBound { view, verus_genesis_witnesses: Vec::new() }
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
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: Vec<GenesisCodeBoundWitness>,
}
impl<'a> NpkgV3CodeBound<'a> {
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { &self.view }
    pub fn verus_genesis_witness_count(&self) -> usize { self.verus_genesis_witnesses.len() }
    pub fn verus_genesis_witnesses(&self) -> &[GenesisCodeBoundWitness] { &self.verus_genesis_witnesses }
    pub fn mint_code_bound_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let (exec_len, exec_image_blake3) = native_exec_len_and_hash(&self.view)?;
        Ok(SealPermit { exec_len, exec_image_blake3, provenance: SealPermitProvenance::CodeBoundOnly })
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
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl<'a> NpkgV3Admitted<'a> {
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { self.code_bound.view() }
    pub const fn code_bound(&self) -> &NpkgV3CodeBound<'a> { &self.code_bound }
    pub fn verus_genesis_witness_count(&self) -> usize { self.code_bound.verus_genesis_witness_count() }
    pub fn verus_genesis_witnesses(&self) -> &[GenesisCodeBoundWitness] { self.code_bound.verus_genesis_witnesses() }
    pub fn mint_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let (exec_len, exec_image_blake3) = native_exec_len_and_hash(self.view())?;
        Ok(SealPermit { exec_len, exec_image_blake3, provenance: SealPermitProvenance::Admitted })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealPermitProvenance { Admitted, CodeBoundOnly, IntegrityBindingOnly }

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
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    pub const fn view(&self) -> &NpkgV3SpecVerifiedView<'a> { self.code_bound.view() }
    pub const fn code_bound(&self) -> &NpkgV3CodeBound<'a> { &self.code_bound }
    pub fn verus_genesis_witness_count(&self) -> usize { self.code_bound.verus_genesis_witness_count() }
    pub const fn semantics_class(&self) -> ProofSemanticsClass { ProofSemanticsClass::IntegrityByteBindingOnly }
    pub fn mint_integrity_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let (exec_len, exec_image_blake3) = native_exec_len_and_hash(self.code_bound.view())?;
        Ok(SealPermit { exec_len, exec_image_blake3, provenance: SealPermitProvenance::IntegrityBindingOnly })
    }
}

fn statement_is_integrity_only_nonempty(stmt: &OptionBNoStdExprAst) -> bool {
    match stmt {
        OptionBNoStdExprAst::Const(n) | OptionBNoStdExprAst::ConstLevels(n, _) => {
            let s = n.rsplit('.').next().unwrap_or(n.as_str());
            s == "dogfoodCodeNonEmpty" || s == "quineCodeNonEmpty" || s.ends_with("CodeNonEmpty")
        }
        OptionBNoStdExprAst::App(a, b) | OptionBNoStdExprAst::Lam { ty: a, body: b } | OptionBNoStdExprAst::ForallE { ty: a, body: b } => {
            statement_is_integrity_only_nonempty(a) || statement_is_integrity_only_nonempty(b)
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => statement_is_integrity_only_nonempty(ty) || statement_is_integrity_only_nonempty(val) || statement_is_integrity_only_nonempty(body),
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

pub fn verify_npkg_v3_and_replay_code_bound<'a>(npkg_bytes: &'a [u8], auth: &NpkgV3Auth<'_>, policy: &NpkgV3AdmissionPolicy<'_>) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &policy.replay_policy())?;
    let (custody, is_dev_key) = auth_custody_and_dev_key(auth);
    verify_npkg_v3_custody_and_binding_counts(view.structure().version(), custody, is_dev_key, view.structure().symbols().len(), policy.expected_statements.len(), policy.symbol_bindings.len())
        .map_err(map_custody_binding_err)?;
    req_v3!(view.statement_bound(), NpkgV3ErrorKind::UnboundStatement, "missing consumer statement binding");
    req_v3!(view.code_bound(), NpkgV3ErrorKind::BindingRequired, "missing consumer code binding");
    let dev_key_ok = !(matches!(custody, CoreNpkgCustodyProfile::Production) && is_dev_key);
    let mut verus_genesis_witnesses = Vec::with_capacity(view.structure().proof_entries().len());
    for (entry, replayed) in view.structure().proof_entries().iter().zip(view.replayed_symbols().iter()) {
        let key = (entry.isa_profile().as_str().to_owned(), entry.symbol_name().to_owned());
        let binding = policy.symbol_bindings.get(&key).ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::BindingRequired, "symbol missing from symbol_bindings"))?;
        let observed_mc = replayed.kernel_report().meaning_closure_blake3().ok_or_else(|| NpkgV3Error::new(NpkgV3ErrorKind::CodeBindingMismatch, "missing meaning closure"))?;
        verus_genesis_witnesses.push(verify_genesis_delta_code_binding(npkg_bytes, entry.rx_bytes(), entry.rx_bytes(), true, &observed_mc, &binding.meaning_closure_blake3, dev_key_ok).map_err(map_ouroboros_binding_err)?);
    }
    req_v3!(verus_genesis_witnesses.len() == view.structure().symbols().len() && !verus_genesis_witnesses.is_empty(), NpkgV3ErrorKind::CodeBindingMismatch, "incomplete Verus Genesis witnesses");
    Ok(NpkgV3CodeBound { view, verus_genesis_witnesses })
}

fn check_authenticated_replay(code_bound: &NpkgV3CodeBound<'_>, auth: &NpkgV3Auth<'_>, policy: &NpkgV3AdmissionPolicy<'_>) -> Result<(), NpkgV3Error> {
    let (custody, is_dev_key) = auth_custody_and_dev_key(auth);
    verify_npkg_v3_custody_and_binding_counts(code_bound.view().structure().version(), custody, is_dev_key, code_bound.view().structure().symbols().len(), policy.expected_statements.len(), policy.symbol_bindings.len())
        .map_err(map_custody_binding_err)?;
    req_v3!(code_bound.view().authenticated() && code_bound.view().admitted() && code_bound.verus_genesis_witness_count() == code_bound.view().structure().symbols().len() && code_bound.verus_genesis_witness_count() >= 1, NpkgV3ErrorKind::Unauthenticated, "unauthenticated replay");
    Ok(())
}

pub fn verify_npkg_v3_and_admit<'a>(npkg_bytes: &'a [u8], auth: &NpkgV3Auth<'_>, policy: &NpkgV3AdmissionPolicy<'_>) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    req_v3!(!policy.expected_statements.values().any(statement_is_integrity_only_nonempty), NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement, "integrity-only `*CodeNonEmpty` requires verify_npkg_v3_and_admit_integrity_only");
    req_v3!(!npkg_v3_auth_is_unauthenticated(auth), NpkgV3ErrorKind::Unauthenticated, "refusing unauthenticated .npkg v3 admission");
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    check_authenticated_replay(&code_bound, auth, policy)?;
    Ok(NpkgV3Admitted { code_bound })
}

pub fn verify_npkg_v3_and_admit_integrity_only<'a>(npkg_bytes: &'a [u8], auth: &NpkgV3Auth<'_>, policy: &NpkgV3AdmissionPolicy<'_>) -> Result<NpkgV3IntegrityAdmitted<'a>, NpkgV3Error> {
    req_v3!(!npkg_v3_auth_is_unauthenticated(auth), NpkgV3ErrorKind::Unauthenticated, "refusing unauthenticated .npkg v3 admission");
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    check_authenticated_replay(&code_bound, auth, policy)?;
    Ok(NpkgV3IntegrityAdmitted { code_bound })
}

/// Single repository-wide production funnel into Verus [`wx_seal_rx_after_verify`] (Gate 17 + Gate 21).
fn seal_slot_with_verified_permit(staged: WxPageSlot, permit: &SealPermit, staged_code: &[u8], provenance_ok: bool) -> Result<WxPageSlot, WxHotswapError> { wx_seal_rx_after_verify(staged, provenance_ok, permit.matches_staged_bytes(staged_code)) }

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
pub fn wx_seal_rx_with_permit(staged: WxPageSlot, permit: &SealPermit, staged_code: &[u8]) -> Result<WxPageSlot, WxHotswapError> { seal_slot_with_verified_permit(staged, permit, staged_code, permit.is_admitted()) }
pub fn wx_seal_rx_with_code_bound_permit(staged: WxPageSlot, permit: &SealPermit, staged_code: &[u8]) -> Result<WxPageSlot, WxHotswapError> { seal_slot_with_verified_permit(staged, permit, staged_code, matches!(permit.provenance(), SealPermitProvenance::Admitted | SealPermitProvenance::CodeBoundOnly)) }
pub fn wx_seal_rx_with_integrity_permit(staged: WxPageSlot, permit: &SealPermit, staged_code: &[u8]) -> Result<WxPageSlot, WxHotswapError> { seal_slot_with_verified_permit(staged, permit, staged_code, matches!(permit.provenance(), SealPermitProvenance::Admitted | SealPermitProvenance::IntegrityBindingOnly)) }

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
pub fn wx_seal_rx_for_admitted(staged: WxPageSlot, admitted: &NpkgV3Admitted<'_>, staged_code: &[u8]) -> Result<WxPageSlot, WxHotswapError> { wx_seal_rx_with_permit(staged, &admitted.mint_seal_permit().map_err(|_| WxHotswapError::BytesHashMismatch)?, staged_code) }

/// Single canonical `ExecMemoryPort` RX-sealing funnel gated on a linear [`SealPermit`].
///
/// ```compile_fail,E0308
/// # use noble_verify_core::npkg_v3_core::stage_and_seal_exec_port_with_permit;
/// # use noble_verify_core::ports::ExecMemoryPort;
/// # fn f<M: ExecMemoryPort>(mem: &mut M, code: &[u8]) {
/// let _ = stage_and_seal_exec_port_with_permit(mem, code, code);
/// # }
/// ```
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(mem: &mut M, permit: &SealPermit, staged_code: &[u8]) -> Result<SealedExecRegion, ExecMemoryError> {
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

pub fn verify_npkg_v3_structural_only_unadmitted<'a>(npkg_bytes: &'a [u8], auth: &NpkgV3Auth<'_>, base_checkpoint: &BaseEnvCheckpoint, limits: KernelCheckLimits) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
    verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &NpkgV3ReplayPolicy { base_checkpoint, expected_symbol_spec_ids: None, expected_statements: None, symbol_bindings: None, limits })
}
