use alloc::{collections::BTreeMap, string::String, vec::Vec};
use core::fmt;

use noble_pcc_elf_core::elf64_loader::TargetIsa;
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    CicDeclEntry, CicEnvConfig, CicExprNode, DriverLimits, VerifiedDeltaReceipt,
};
use noble_pcc_elf_core::lean_kernel_level_core::LevelNode;
use noble_pcc_elf_core::ouroboros_binding_core::GenesisCodeBoundWitness;
use noble_pcc_elf_core::pqc_lms_core::{CoreHssL2Verified, CoreLmsSigHeader};

pub const PRODUCTION_FACADE_MAX_LOC: usize = 1_500;
pub const SELF_HOSTED_ADMITTER_SCHEMA: &str = "noble-pcc-self-admitter/v1";
pub const E_NPKG_V3_UNBOUND_STATEMENT: &str = "E_NPKG_V3_UNBOUND_STATEMENT";
pub const E_NPKG_V3_BINDING_REQUIRED: &str = "E_NPKG_V3_BINDING_REQUIRED";
pub const E_NPKG_V3_CODE_BINDING_MISMATCH: &str = "E_NPKG_V3_CODE_BINDING_MISMATCH";
pub const E_NPKG_V3_CODE_NOT_REFERENCED: &str = "E_NPKG_V3_CODE_NOT_REFERENCED";
pub const E_NPKG_V3_MEANING_CLOSURE_MISMATCH: &str = "E_NPKG_V3_MEANING_CLOSURE_MISMATCH";
pub const E_SECONDARY_CONTAINER_FORBIDDEN: &str = "E_SECONDARY_CONTAINER_FORBIDDEN";
pub const E_RELEASE_DEV_KEY_FORBIDDEN: &str = "E_RELEASE_DEV_KEY_FORBIDDEN";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmitErrorKind {
    LegacyUnreplayedRetired, MissingEmbeddedNld1, UnverifiedForbidden, ProofTampered,
    ArtifactBindingMismatch, SpecIdMismatch, ReplayFailed, UnboundStatement,
    BindingRequired, CodeBindingMismatch, CodeNotReferenced, MeaningClosureMismatch,
    SecondaryContainerForbidden, LmsSignatureInvalid, DevKeyForbidden, StructuralInvalid,
    ElfWxViolation, RxGapUnverified,
}

impl AdmitErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::LegacyUnreplayedRetired => "E_NPKG_LEGACY_UNREPLAYED_RETIRED",
            Self::MissingEmbeddedNld1 => "E_NPKG_V3_MISSING_EMBEDDED_NLD1",
            Self::UnverifiedForbidden => "E_NPKG_V3_UNVERIFIED_FORBIDDEN",
            Self::ProofTampered => "E_NPKG_V3_PROOF_TAMPERED",
            Self::ArtifactBindingMismatch => "E_NPKG_V3_ARTIFACT_BINDING_MISMATCH",
            Self::SpecIdMismatch => "E_NPKG_V3_SPEC_ID_MISMATCH",
            Self::ReplayFailed => "E_NPKG_V3_REPLAY_FAILED",
            Self::UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT,
            Self::BindingRequired => E_NPKG_V3_BINDING_REQUIRED,
            Self::CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH,
            Self::CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED,
            Self::MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
            Self::SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
            Self::LmsSignatureInvalid => "E_NPKG_V3_LMS_SIGNATURE_INVALID",
            Self::DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN,
            Self::StructuralInvalid => "E_NPKG_V3_STRUCTURAL_INVALID",
            Self::ElfWxViolation => "E_NPKG_V3_ELF_WX_VIOLATION",
            Self::RxGapUnverified => "E_NPKG_V3_RX_GAP_UNVERIFIED",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmitError { pub kind: AdmitErrorKind, pub code: &'static str, pub message: String }

impl AdmitError {
    pub fn new(kind: AdmitErrorKind, message: impl Into<String>) -> Self { Self { kind, code: kind.code(), message: message.into() } }
}
pub(crate) fn deny<T>(kind: AdmitErrorKind, msg: impl Into<String>) -> Result<T, AdmitError> { Err(AdmitError::new(kind, msg)) }
impl fmt::Display for AdmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MinimalIsaProfile { X86_64Avx512Vl, X86_64Avx2, X86_64Baseline, Aarch64Neon, Wasm32, Riscv64 }

impl MinimalIsaProfile {
    pub const fn wire_id(self) -> u32 {
        match self { Self::X86_64Avx512Vl => 1, Self::X86_64Avx2 => 2, Self::X86_64Baseline => 3, Self::Aarch64Neon => 4, Self::Wasm32 => 5, Self::Riscv64 => 6 }
    }
    pub const fn as_str(self) -> &'static str {
        match self { Self::X86_64Avx512Vl => "x86_64-avx512vl", Self::X86_64Avx2 => "x86_64-avx2", Self::X86_64Baseline => "x86_64-baseline", Self::Aarch64Neon => "aarch64-neon", Self::Wasm32 => "wasm32", Self::Riscv64 => "riscv64" }
    }
    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id { 1 => Some(Self::X86_64Avx512Vl), 2 => Some(Self::X86_64Avx2), 3 => Some(Self::X86_64Baseline), 4 => Some(Self::Aarch64Neon), 5 => Some(Self::Wasm32), 6 => Some(Self::Riscv64), _ => None }
    }
    pub fn parse_strict(raw: &str) -> Option<Self> {
        match raw { "x86_64-avx512vl" => Some(Self::X86_64Avx512Vl), "x86_64-avx2" => Some(Self::X86_64Avx2), "x86_64-baseline" => Some(Self::X86_64Baseline), "aarch64-neon" => Some(Self::Aarch64Neon), "wasm32" => Some(Self::Wasm32), "riscv64" => Some(Self::Riscv64), _ => None }
    }
    pub fn parse_symbol_isa(raw: &str) -> Option<Self> {
        if let Some(strict) = Self::parse_strict(raw) { return Some(strict); }
        if raw == "x86_64" || raw.starts_with("x86_64+") {
            return Some(if raw.contains("avx512") { Self::X86_64Avx512Vl } else if raw.contains("avx2") { Self::X86_64Avx2 } else { Self::X86_64Baseline });
        }
        if raw == "aarch64" || raw.starts_with("aarch64+") { return Some(Self::Aarch64Neon); }
        if raw == "riscv64" || raw.starts_with("riscv64+") || raw.starts_with("riscv64-") { return Some(Self::Riscv64); }
        None
    }
    pub const fn target_isa(self) -> Option<TargetIsa> {
        match self { Self::X86_64Avx512Vl | Self::X86_64Avx2 | Self::X86_64Baseline => Some(TargetIsa::X86_64), Self::Aarch64Neon => Some(TargetIsa::Aarch64), Self::Riscv64 => Some(TargetIsa::Riscv64), Self::Wasm32 => None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinimalElfKind { Exec, Dyn }
impl MinimalElfKind { pub const fn wire_byte(self) -> u8 { match self { Self::Exec => 0, Self::Dyn => 1 } } }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinimalFatLayout { SingleIsa, FatMultiIsa }
impl MinimalFatLayout { pub const fn wire_byte(self) -> u8 { match self { Self::SingleIsa => 0, Self::FatMultiIsa => 1 } } }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmitAuth<'a> {
    KeylessPinnedSpec { expected_spec_id: [u8; 32], expected_exec_text_blake3: Option<[u8; 32]>, expected_artifact_blake3: Option<[u8; 32]> },
    LmsV3 { pubkey_bytes: &'a [u8], sig_bytes: &'a [u8] },
    HssL2V3 { pubkey_bytes: &'a [u8], sig_bytes: &'a [u8] },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinimalAuthVerdict { KeylessPinnedSpec, LmsVerified(CoreLmsSigHeader), HssL2Verified(CoreHssL2Verified) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedStatement { canonical_stmt_blake3: [u8; 32] }
impl ExpectedStatement {
    pub const fn from_canonical_blake3(canonical_stmt_blake3: [u8; 32]) -> Self { Self { canonical_stmt_blake3 } }
    pub const fn canonical_blake3(&self) -> &[u8; 32] { &self.canonical_stmt_blake3 }
}

/// Consumer-owned C1/C2 Genesis code-binding requirement for one `(isa, symbol)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenesisCodeBinding { pub code_def_name: String, pub expected_meaning_closure_blake3: [u8; 32] }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinimalBaseCheckpoint {
    pub base_closure_blake3: [u8; 32], pub base_decl_count: u32, pub base_permitted_axiom_mask: u8,
    pub base_levels: Vec<LevelNode>, pub base_exprs: Vec<CicExprNode>, pub base_env: Vec<CicDeclEntry>,
    pub base_decl_names: BTreeMap<String, u32>, pub env_cfg: CicEnvConfig,
}

#[derive(Clone)]
pub struct AdmitPolicy<'a> {
    pub base_checkpoint: &'a MinimalBaseCheckpoint,
    pub expected_statements: Option<&'a BTreeMap<(String, String), ExpectedStatement>>,
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub limits: DriverLimits, pub fuel: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayedSymbolReceipt {
    symbol_name: String, isa_profile: MinimalIsaProfile, target_root: String,
    spec_id: [u8; 32], artifact_blake3: [u8; 32], nld1_blake3: [u8; 32],
    canonical_stmt_blake3: [u8; 32], delta_receipt: VerifiedDeltaReceipt,
}
impl ReplayedSymbolReceipt {
    pub(crate) fn new(
        symbol_name: String, isa_profile: MinimalIsaProfile, target_root: String,
        spec_id: [u8; 32], artifact_blake3: [u8; 32], nld1_blake3: [u8; 32],
        canonical_stmt_blake3: [u8; 32], delta_receipt: VerifiedDeltaReceipt,
    ) -> Self {
        Self { symbol_name, isa_profile, target_root, spec_id, artifact_blake3, nld1_blake3, canonical_stmt_blake3, delta_receipt }
    }
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub const fn isa_profile(&self) -> MinimalIsaProfile { self.isa_profile }
    pub fn target_root(&self) -> &str { &self.target_root }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn nld1_blake3(&self) -> &[u8; 32] { &self.nld1_blake3 }
    pub const fn canonical_stmt_blake3(&self) -> &[u8; 32] { &self.canonical_stmt_blake3 }
    pub const fn delta_receipt(&self) -> &VerifiedDeltaReceipt { &self.delta_receipt }
}

/// Non-forgeable per-symbol Genesis code-bound receipt wrapping the Verus-verified
/// [`GenesisCodeBoundWitness`].
#[derive(Debug, PartialEq, Eq)]
pub struct GenesisBoundSymbolReceipt { replayed: ReplayedSymbolReceipt, code_def_name: String, witness: GenesisCodeBoundWitness }
impl GenesisBoundSymbolReceipt {
    pub(crate) fn new(replayed: ReplayedSymbolReceipt, code_def_name: String, witness: GenesisCodeBoundWitness) -> Self { Self { replayed, code_def_name, witness } }
    pub const fn replayed(&self) -> &ReplayedSymbolReceipt { &self.replayed }
    pub fn code_def_name(&self) -> &str { &self.code_def_name }
    pub const fn witness(&self) -> &GenesisCodeBoundWitness { &self.witness }
    pub const fn meaning_closure_blake3(&self) -> [u8; 32] { self.witness.meaning_closure_blake3() }
    pub const fn code_len(&self) -> usize { self.witness.code_len() }
}

/// Non-forgeable Verus-backed Genesis `.npkg` v3 code-bound admission witness.
///
/// Minted ONLY by [`crate::canonical_admit_code_bound_genesis`]. Private fields, zero `pub fn new()`,
/// zero `Default`, zero `Clone`, zero `Copy`, and zero `Deserialize`.
///
/// External crates cannot construct `GenesisAdmitted` via a struct literal:
/// ```compile_fail,E0451
/// use noble_pcc_self::types::{GenesisAdmitted, MinimalAuthVerdict};
/// let _forged = GenesisAdmitted {
///     spec_id: [0u8; 32],
///     contract_id: [0u8; 32],
///     abi_id: [0u8; 32],
///     artifact_blake3: [0u8; 32],
///     exec_text_blake3: [0u8; 32],
///     proof_table_blake3: [0u8; 32],
///     auth_verdict: MinimalAuthVerdict::KeylessPinnedSpec,
///     bound_symbols: Vec::new(),
///     is_independent_kernel_verified: false,
/// };
/// ```
///
/// External crates cannot mutate or read private fields directly:
/// ```compile_fail,E0616
/// fn tamper(mut admitted: noble_pcc_self::types::GenesisAdmitted) {
///     admitted.spec_id = [0xffu8; 32];
/// }
/// ```
///
/// `GenesisAdmitted` does not implement `Default`:
/// ```compile_fail,E0599
/// let _forged = noble_pcc_self::types::GenesisAdmitted::default();
/// ```
///
/// `GenesisAdmitted` is linear (not `Clone`):
/// ```compile_fail,E0277
/// fn dup(admitted: &noble_pcc_self::types::GenesisAdmitted) -> noble_pcc_self::types::GenesisAdmitted {
///     Clone::clone(admitted)
/// }
/// ```
///
/// Underlying Verus `GenesisCodeBoundWitness` is also non-forgeable:
/// ```compile_fail,E0451
/// let _forged = noble_pcc_elf_core::ouroboros_binding_core::GenesisCodeBoundWitness {
///     code_len: 1,
///     meaning_closure_blake3: [0u8; 32],
///     thm_references_code_def: true,
///     dev_key_rejected: true,
///     single_container_npkg_v3: true,
/// };
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct GenesisAdmitted {
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32],
    artifact_blake3: [u8; 32], exec_text_blake3: [u8; 32], proof_table_blake3: [u8; 32],
    auth_verdict: MinimalAuthVerdict, bound_symbols: Vec<GenesisBoundSymbolReceipt>,
    is_independent_kernel_verified: bool,
}
impl GenesisAdmitted {
    pub(crate) fn mint(
        spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32],
        artifact_blake3: [u8; 32], exec_text_blake3: [u8; 32], proof_table_blake3: [u8; 32],
        auth_verdict: MinimalAuthVerdict, bound_symbols: Vec<GenesisBoundSymbolReceipt>,
    ) -> Self {
        Self {
            spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, proof_table_blake3,
            auth_verdict, bound_symbols, is_independent_kernel_verified: false,
        }
    }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] { &self.exec_text_blake3 }
    pub const fn proof_table_blake3(&self) -> &[u8; 32] { &self.proof_table_blake3 }
    pub const fn auth_verdict(&self) -> MinimalAuthVerdict { self.auth_verdict }
    pub fn bound_symbols(&self) -> &[GenesisBoundSymbolReceipt] { &self.bound_symbols }
    pub const fn is_independent_kernel_verified(&self) -> bool { self.is_independent_kernel_verified }
    pub const fn code_bound(&self) -> bool { true }
    pub const fn dev_key_rejected(&self) -> bool { true }
}

/// Private-constructor admission receipt (`is_independent_kernel_verified` is ALWAYS `false`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedNpkgV3Receipt {
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32],
    artifact_blake3: [u8; 32], exec_text_blake3: [u8; 32], proof_table_blake3: [u8; 32],
    auth_verdict: MinimalAuthVerdict, replayed_symbols: Vec<ReplayedSymbolReceipt>,
    is_independent_kernel_verified: bool,
}
impl AdmittedNpkgV3Receipt {
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] { &self.exec_text_blake3 }
    pub const fn proof_table_blake3(&self) -> &[u8; 32] { &self.proof_table_blake3 }
    pub const fn auth_verdict(&self) -> MinimalAuthVerdict { self.auth_verdict }
    pub fn replayed_symbols(&self) -> &[ReplayedSymbolReceipt] { &self.replayed_symbols }
    pub const fn is_independent_kernel_verified(&self) -> bool { self.is_independent_kernel_verified }
    pub const fn live_replayed(&self) -> bool { true }
    pub const fn statement_bound(&self) -> bool { true }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnboundRejection { pub code: &'static str, pub reason: String, pub is_independent_kernel_verified: bool }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdmitDecision { Admitted(AdmittedNpkgV3Receipt), UnboundRejected(UnboundRejection), Denied(AdmitError) }
