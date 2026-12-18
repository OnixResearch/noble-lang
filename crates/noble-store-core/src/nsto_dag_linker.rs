#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Multi-Module `.nsto` DAG Linker, `ArtifactBaseTable`
//! Slot Binder, Transitive Inclusive Resource Bound Composer (`caller_to_callee_inclusive_contract`),
//! and Zero-Reproof Callee Hot-Swap Engine.
//!
//! Security & TCB Invariants:
//! - Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//!   ZERO `..` struct wildcards, ZERO `Deserialize` on verified link / receipt witnesses.
//! - Delegates ALL `.nsto` parsing, header/trampoline/gap verification, pairwise W^X
//!   disjointness, slot address resolution, monotone subsumption (`c_new ⊑ c_old`),
//!   non-self-eviction (`check_hotswap_dep_not_evicted`), and global DAG acyclicity
//!   (`validate_nsto_dep_graph_acyclic`) directly to Verus-backed
//!   [`noble_verify_core::store_linked`] (zero duplicate unchecked verification logic).
//! - Delegates ALL contravariant-input / covariant-output refinement subtyping variance
//!   verification directly to [`crate::nsto_subtype_edges`] /
//!   `noble_verify_core::vcgen_refine_pipeline::refinements::check_refinement_subtyping_variance`.

use alloc::{
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::fmt;

use noble_verify_core::evidence::LeakagePolicyKind;
use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::store_linked::{
    check_hotswap_deps_survive, parse_and_verify_nsto, validate_nsto_dep_graph_acyclic,
    ArtifactBaseTableCore, NstoArtifact, NstoDepCoreError, NstoError, NstoErrorKind, NstoIsa,
    NSTO_MAX_FILE_BYTES,
};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    RefinementCalleeContract, E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

use crate::nsto_subtype_edges::{
    NstoSubtypeEdgeCatalog, NstoSubtypeError, VerifiedNstoUpgradeCert,
};

/// Maximum modules permitted in a single linked `.nsto` DAG (matches Verus `NSTO_MAX_BASE_SLOTS`).
pub const MAX_LINKED_DAG_MODULES: usize = 64;

/// Hardware 4 KiB W^X page alignment for `ArtifactBaseTable` RX slot allocation.
pub const NSTO_DAG_PAGE_SIZE_4K: u64 = 4096;

/// Domain separator for the canonical linked DAG state digest.
pub const NSTO_DAG_DIGEST_DOMAIN: &[u8] = b"noble-nsto-dag-link/v1\0";
/// Domain separator for checked compositional `.nsto` DAG peak-stack composition.
pub const NSTO_DAG_STACK_COMPOSITION_DOMAIN: &[u8] = b"noble-nsto-dag-stack-compose/v1\0";
/// Domain separator for non-widening `.nsto` DAG CT leakage policy composition.
pub const NSTO_DAG_CT_COMPOSITION_DOMAIN: &[u8] = b"noble-nsto-dag-ct-compose/v1\0";

/// Early-cutoff classification proving dependent callers remain admitted without re-proof.
pub const CALLER_ADMITTED_UNDER_TIGHTER_CALLEE: &str = "caller_admitted_under_tighter_callee";

/// Denial code: directed dependency cycle detected by Verus `validate_nsto_dep_graph_acyclic`.
pub const E_NSTO_CYCLE_DETECTED: &str = "E_NSTO_CYCLE_DETECTED";
/// Denial code: declared `.nsto` dependency artifact is absent from the candidate DAG.
pub const E_NSTO_MISSING_DEPENDENCY: &str = "E_NSTO_MISSING_DEPENDENCY";
/// Denial code: duplicate module `artifact_blake3` in the candidate DAG.
pub const E_NSTO_DUPLICATE_MODULE: &str = "E_NSTO_DUPLICATE_MODULE";
/// Denial code: caller's pinned `dep_abi_id` disagrees with target module's Layer-3 `abi_id`.
pub const E_NSTO_ABI_ID_MISMATCH: &str = "E_NSTO_ABI_ID_MISMATCH";
/// Denial code: module's Layer-2 `contract_id` disagrees with exported `.nsto` entry records.
pub const E_NSTO_CONTRACT_ID_MISMATCH: &str = "E_NSTO_CONTRACT_ID_MISMATCH";
/// Denial code: Layer-1 `spec_id` drifted during live callee hot-swap.
pub const E_NSTO_SPEC_ID_MISMATCH: &str = "E_NSTO_SPEC_ID_MISMATCH";
/// Denial code: modules in a single DAG disagree on target ISA profile.
pub const E_NSTO_ISA_MISMATCH: &str = "E_NSTO_ISA_MISMATCH";
/// Denial code: transitive inclusive stack bound overflowed `u64`.
pub const E_NSTO_STACK_BOUND_OVERFLOW: &str = "E_NSTO_STACK_BOUND_OVERFLOW";
/// Denial code: transitive inclusive instruction bound overflowed `u64`.
pub const E_NSTO_INSN_BOUND_OVERFLOW: &str = "E_NSTO_INSN_BOUND_OVERFLOW";
/// Denial code: transitive inclusive stack or instruction bound exceeded policy budget.
pub const E_NSTO_RESOURCE_LIMIT_EXCEEDED: &str = "E_NSTO_RESOURCE_LIMIT_EXCEEDED";
/// Denial code: empty DAG submitted to linker.
pub const E_NSTO_EMPTY_DAG: &str = "E_NSTO_EMPTY_DAG";
/// Denial code: DAG module count exceeds Verus `MAX_LINKED_DAG_MODULES` (`64`).
pub const E_NSTO_TOO_MANY_MODULES: &str = "E_NSTO_TOO_MANY_MODULES";
/// Denial code: hot-swap target depends on the old artifact being evicted from that exact slot.
pub const E_NSTO_HOTSWAP_DEP_EVICTED: &str = "E_NSTO_HOTSWAP_DEP_EVICTED";
/// Denial code: hot-swap candidate loosened `local_insn_bound` above active callee contract.
pub const E_NSTO_HOTSWAP_INSN_WIDENED: &str = "E_NSTO_HOTSWAP_INSN_WIDENED";
/// Denial code: hot-swap candidate widened transitive `inclusive_stack_bytes` above active callee.
pub const E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED: &str = "E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED";
/// Denial code: hot-swap candidate widened transitive `inclusive_insn_bound` above active callee.
pub const E_NSTO_HOTSWAP_INCLUSIVE_INSN_WIDENED: &str = "E_NSTO_HOTSWAP_INCLUSIVE_INSN_WIDENED";
/// Denial code: `hot_swap_tighter_callee` attempted unverified overwrite of `callee_contract`.
pub const E_NSTO_CALLEE_CONTRACT_OVERWRITE_FORBIDDEN: &str =
    "E_NSTO_CALLEE_CONTRACT_OVERWRITE_FORBIDDEN";
/// Denial code: hot-swap target module slot index does not exist.
pub const E_NSTO_INVALID_MODULE_SLOT: &str = "E_NSTO_INVALID_MODULE_SLOT";
/// Denial code: base address allocation overflowed `u64` or failed 4 KiB alignment.
pub const E_NSTO_BASE_ALLOC_OVERFLOW: &str = "E_NSTO_BASE_ALLOC_OVERFLOW";
/// Denial code: callee lacks a registered `RefinementCalleeContract` for subtype hot-swap.
pub const E_NSTO_REFINEMENT_CONTRACT_MISSING: &str = "E_NSTO_REFINEMENT_CONTRACT_MISSING";
/// Denial code: composed root-to-leaf peak stack bound exceeds `abi_max_stack_bytes`.
pub const E_NSTO_STACK_EXCEEDS_ABI_LIMIT: &str = "E_NSTO_STACK_EXCEEDS_ABI_LIMIT";
/// Denial code: constant-time caller attempted to link a weaker / non-constant-time callee.
pub const E_NSTO_CT_POLICY_DOWNGRADE: &str = "E_NSTO_CT_POLICY_DOWNGRADE";
/// Denial code: linked `.nsto` DAG slot lacks an explicit `NstoCtPolicy` declaration.
pub const E_NSTO_CT_POLICY_MISSING: &str = "E_NSTO_CT_POLICY_MISSING";

/// Closed machine-readable error kind for multi-module `.nsto` DAG linking & hot-swap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NstoDagLinkErrorKind {
    EmptyDag,
    TooManyModules,
    CycleDetected,
    MissingDependency,
    DuplicateModule,
    AbiIdMismatch,
    ContractIdMismatch,
    SpecIdMismatch,
    IsaMismatch,
    StackBoundOverflow,
    InsnBoundOverflow,
    ResourceLimitExceeded,
    HotswapDepEvicted,
    HotswapInsnWidened,
    HotswapInclusiveStackWidened,
    HotswapInclusiveInsnWidened,
    CalleeContractOverwriteForbidden,
    InvalidModuleSlot,
    BaseAllocOverflow,
    RefinementContractMissing,
    SubtypeVarianceViolation,
    StackExceedsAbiLimit,
    CtPolicyDowngrade,
    CtPolicyMissing,
    NstoCore(NstoErrorKind),
}

impl NstoDagLinkErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::EmptyDag => E_NSTO_EMPTY_DAG,
            Self::TooManyModules => E_NSTO_TOO_MANY_MODULES,
            Self::CycleDetected => E_NSTO_CYCLE_DETECTED,
            Self::MissingDependency => E_NSTO_MISSING_DEPENDENCY,
            Self::DuplicateModule => E_NSTO_DUPLICATE_MODULE,
            Self::AbiIdMismatch => E_NSTO_ABI_ID_MISMATCH,
            Self::ContractIdMismatch => E_NSTO_CONTRACT_ID_MISMATCH,
            Self::SpecIdMismatch => E_NSTO_SPEC_ID_MISMATCH,
            Self::IsaMismatch => E_NSTO_ISA_MISMATCH,
            Self::StackBoundOverflow => E_NSTO_STACK_BOUND_OVERFLOW,
            Self::InsnBoundOverflow => E_NSTO_INSN_BOUND_OVERFLOW,
            Self::ResourceLimitExceeded => E_NSTO_RESOURCE_LIMIT_EXCEEDED,
            Self::HotswapDepEvicted => E_NSTO_HOTSWAP_DEP_EVICTED,
            Self::HotswapInsnWidened => E_NSTO_HOTSWAP_INSN_WIDENED,
            Self::HotswapInclusiveStackWidened => E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED,
            Self::HotswapInclusiveInsnWidened => E_NSTO_HOTSWAP_INCLUSIVE_INSN_WIDENED,
            Self::CalleeContractOverwriteForbidden => E_NSTO_CALLEE_CONTRACT_OVERWRITE_FORBIDDEN,
            Self::InvalidModuleSlot => E_NSTO_INVALID_MODULE_SLOT,
            Self::BaseAllocOverflow => E_NSTO_BASE_ALLOC_OVERFLOW,
            Self::RefinementContractMissing => E_NSTO_REFINEMENT_CONTRACT_MISSING,
            Self::SubtypeVarianceViolation => E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            Self::StackExceedsAbiLimit => E_NSTO_STACK_EXCEEDS_ABI_LIMIT,
            Self::CtPolicyDowngrade => E_NSTO_CT_POLICY_DOWNGRADE,
            Self::CtPolicyMissing => E_NSTO_CT_POLICY_MISSING,
            Self::NstoCore(k) => k.code(),
        }
    }
}

/// Fail-closed structured error returned by `.nsto` DAG linking and hot-swap operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoDagLinkError {
    pub kind: NstoDagLinkErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl NstoDagLinkError {
    pub fn new(kind: NstoDagLinkErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }

    pub fn from_nsto_error(err: NstoError) -> Self {
        let NstoError {
            kind,
            code: _,
            message,
        } = err;
        Self::new(NstoDagLinkErrorKind::NstoCore(kind), message)
    }

    pub fn from_subtype_error(err: NstoSubtypeError) -> Self {
        let NstoSubtypeError {
            kind: _,
            code,
            message,
        } = err;
        Self {
            kind: NstoDagLinkErrorKind::SubtypeVarianceViolation,
            code,
            message,
        }
    }
}

impl fmt::Display for NstoDagLinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NstoDagLinkError {}

/// Resource budget enforced across transitive inclusive DAG bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoResourceBudget {
    pub max_inclusive_stack_bytes: u64,
    pub max_inclusive_insn_bound: u64,
}

/// Explicit configuration policy for [`link_nsto_dag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoDagLinkPolicy {
    pub expected_isa: Option<NstoIsa>,
    pub base_addr_start: u64,
    pub budget: NstoResourceBudget,
}

/// Input candidate module unit carrying its 4-layer content-addressed identity, local
/// instruction bound, raw `.nsto` binary bytes, and optional refinement callee contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoModuleUnit {
    pub module_name: String,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub local_insn_bound: u64,
    pub nsto_bytes: Vec<u8>,
    pub callee_contract: Option<RefinementCalleeContract>,
}

/// Resolved dependency edge binding a caller module to its callee's `ArtifactBaseTable` slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundDepEdge {
    pub dep_slot_index: usize,
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
    pub trampoline_base_addr: u64,
}

/// Sealed verified module slot inside [`LinkedNstoDag`] (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedModuleSlot {
    module_name: String,
    dep_slot_index: usize,
    topological_order_index: usize,
    base_addr: u64,
    generation: u64,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
    local_max_stack_bytes: u64,
    local_insn_bound: u64,
    inclusive_stack_bytes: u64,
    inclusive_insn_bound: u64,
    bound_deps: Vec<BoundDepEdge>,
    trampoline_addrs: Vec<u64>,
    callee_contract: Option<RefinementCalleeContract>,
}

impl LinkedModuleSlot {
    pub fn module_name(&self) -> &str {
        &self.module_name
    }

    pub const fn dep_slot_index(&self) -> usize {
        self.dep_slot_index
    }

    pub const fn topological_order_index(&self) -> usize {
        self.topological_order_index
    }

    pub const fn base_addr(&self) -> u64 {
        self.base_addr
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn code_blake3(&self) -> &[u8; 32] {
        &self.code_blake3
    }

    pub const fn local_max_stack_bytes(&self) -> u64 {
        self.local_max_stack_bytes
    }

    pub const fn local_insn_bound(&self) -> u64 {
        self.local_insn_bound
    }

    pub const fn inclusive_stack_bytes(&self) -> u64 {
        self.inclusive_stack_bytes
    }

    pub const fn inclusive_insn_bound(&self) -> u64 {
        self.inclusive_insn_bound
    }

    pub fn bound_deps(&self) -> &[BoundDepEdge] {
        &self.bound_deps
    }

    pub fn trampoline_addrs(&self) -> &[u64] {
        &self.trampoline_addrs
    }

    pub fn callee_contract(&self) -> Option<&RefinementCalleeContract> {
        self.callee_contract.as_ref()
    }
}

/// Sealed receipt returned on successful zero-reproof callee hot-swap inside [`LinkedNstoDag`]
/// (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedDagHotSwapReceipt {
    dep_slot_index: usize,
    old_artifact_blake3: [u8; 32],
    new_artifact_blake3: [u8; 32],
    old_base_addr: u64,
    new_base_addr: u64,
    new_generation: u64,
    early_cutoff: &'static str,
    preserved_caller_slots: Vec<usize>,
    upgrade_cert_blake3: Option<[u8; 32]>,
    dag_digest_blake3: [u8; 32],
}

impl LinkedDagHotSwapReceipt {
    pub const fn dep_slot_index(&self) -> usize {
        self.dep_slot_index
    }

    pub const fn old_artifact_blake3(&self) -> &[u8; 32] {
        &self.old_artifact_blake3
    }

    pub const fn new_artifact_blake3(&self) -> &[u8; 32] {
        &self.new_artifact_blake3
    }

    pub const fn old_base_addr(&self) -> u64 {
        self.old_base_addr
    }

    pub const fn new_base_addr(&self) -> u64 {
        self.new_base_addr
    }

    pub const fn new_generation(&self) -> u64 {
        self.new_generation
    }

    pub const fn early_cutoff(&self) -> &'static str {
        self.early_cutoff
    }

    pub fn preserved_caller_slots(&self) -> &[usize] {
        &self.preserved_caller_slots
    }

    pub const fn upgrade_cert_blake3(&self) -> Option<[u8; 32]> {
        self.upgrade_cert_blake3
    }

    pub const fn dag_digest_blake3(&self) -> &[u8; 32] {
        &self.dag_digest_blake3
    }
}

/// Sealed verified multi-module `.nsto` DAG bound into a Verus-verified [`ArtifactBaseTableCore`]
/// (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug)]
pub struct LinkedNstoDag {
    isa: NstoIsa,
    budget: NstoResourceBudget,
    next_alloc_addr: u64,
    base_table: ArtifactBaseTableCore,
    slots: Vec<LinkedModuleSlot>,
    name_to_slot: BTreeMap<String, usize>,
    artifact_to_slot: BTreeMap<[u8; 32], usize>,
    dag_digest_blake3: [u8; 32],
}

fn align_up_4k(len: u64) -> Result<u64, NstoDagLinkError> {
    if len == 0 {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::BaseAllocOverflow,
            "cannot allocate 4 KiB region for zero-length code image",
        ));
    }
    len.checked_add(NSTO_DAG_PAGE_SIZE_4K - 1)
        .map(|v| v & !(NSTO_DAG_PAGE_SIZE_4K - 1))
        .ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::BaseAllocOverflow,
                "4 KiB page alignment overflow",
            )
        })
}

fn artifact_local_max_stack(artifact: &NstoArtifact) -> u64 {
    let mut max_stack = 0u64;
    for entry in artifact.entries() {
        let s = u64::from(entry.stack_bound_bytes());
        if s > max_stack {
            max_stack = s;
        }
    }
    max_stack
}

fn compute_dag_digest(
    isa: NstoIsa,
    base_table: &ArtifactBaseTableCore,
    slots: &[LinkedModuleSlot],
) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(NSTO_DAG_DIGEST_DOMAIN);
    hasher.update(&isa.wire_id().to_le_bytes());
    hasher.update(&base_table.table_blake3());
    hasher.update(&(slots.len() as u32).to_le_bytes());
    for slot in slots {
        let LinkedModuleSlot {
            module_name,
            dep_slot_index,
            topological_order_index,
            base_addr,
            generation,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            code_blake3,
            local_max_stack_bytes,
            local_insn_bound,
            inclusive_stack_bytes,
            inclusive_insn_bound,
            bound_deps,
            trampoline_addrs,
            callee_contract: _,
        } = slot;
        hasher.update(&(module_name.len() as u32).to_le_bytes());
        hasher.update(module_name.as_bytes());
        hasher.update(&(*dep_slot_index as u32).to_le_bytes());
        hasher.update(&(*topological_order_index as u32).to_le_bytes());
        hasher.update(&base_addr.to_le_bytes());
        hasher.update(&generation.to_le_bytes());
        hasher.update(spec_id);
        hasher.update(contract_id);
        hasher.update(abi_id);
        hasher.update(artifact_blake3);
        hasher.update(code_blake3);
        hasher.update(&local_max_stack_bytes.to_le_bytes());
        hasher.update(&local_insn_bound.to_le_bytes());
        hasher.update(&inclusive_stack_bytes.to_le_bytes());
        hasher.update(&inclusive_insn_bound.to_le_bytes());
        hasher.update(&(bound_deps.len() as u32).to_le_bytes());
        for d in bound_deps {
            let BoundDepEdge {
                dep_slot_index: ds,
                dep_artifact_blake3,
                dep_abi_id,
                trampoline_base_addr,
            } = d;
            hasher.update(&(*ds as u32).to_le_bytes());
            hasher.update(dep_artifact_blake3);
            hasher.update(dep_abi_id);
            hasher.update(&trampoline_base_addr.to_le_bytes());
        }
        hasher.update(&(trampoline_addrs.len() as u32).to_le_bytes());
        for addr in trampoline_addrs {
            hasher.update(&addr.to_le_bytes());
        }
    }
    *hasher.finalize().as_bytes()
}

fn validate_module_contract_binding(
    unit: &NstoModuleUnit,
    artifact: &NstoArtifact,
) -> Result<(), NstoDagLinkError> {
    let matches_any = artifact
        .entries()
        .iter()
        .any(|e| ct_root_eq(&e.contract_id(), &unit.contract_id));
    if !matches_any {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::ContractIdMismatch,
            format!(
                "module `{}` Layer-2 contract_id does not match any exported .nsto entry",
                unit.module_name
            ),
        ));
    }
    if let Some(ref contract) = unit.callee_contract {
        let canonical_cid = contract.canonical_contract_id().map_err(|e| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::ContractIdMismatch,
                format!(
                    "module `{}` RefinementCalleeContract canonical_contract_id failed: {e}",
                    unit.module_name
                ),
            )
        })?;
        if !ct_root_eq(&canonical_cid, &unit.contract_id) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ContractIdMismatch,
                format!(
                    "module `{}` RefinementCalleeContract canonical_contract_id disagrees with unit.contract_id",
                    unit.module_name
                ),
            ));
        }
        let local_stack = artifact_local_max_stack(artifact);
        if local_stack > contract.max_stack_bytes {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ContractIdMismatch,
                format!(
                    "module `{}` .nsto stack_bound_bytes ({local_stack}) exceeds RefinementCalleeContract.max_stack_bytes ({})",
                    unit.module_name, contract.max_stack_bytes
                ),
            ));
        }
        if unit.local_insn_bound > contract.max_insn_bound {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ContractIdMismatch,
                format!(
                    "module `{}` local_insn_bound ({}) exceeds RefinementCalleeContract.max_insn_bound ({})",
                    unit.module_name, unit.local_insn_bound, contract.max_insn_bound
                ),
            ));
        }
    }
    Ok(())
}

/// Resolve, verify, topologically order, bind into a Verus-verified [`ArtifactBaseTableCore`],
/// and certify transitive inclusive stack & instruction bounds (`caller_to_callee_inclusive_contract`)
/// for an arbitrary acyclic multi-module `.nsto` DAG.
pub fn link_nsto_dag(
    units: &[NstoModuleUnit],
    policy: &NstoDagLinkPolicy,
) -> Result<LinkedNstoDag, NstoDagLinkError> {
    let NstoDagLinkPolicy {
        expected_isa,
        base_addr_start,
        budget,
    } = *policy;

    if units.is_empty() {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::EmptyDag,
            "cannot link an empty .nsto DAG",
        ));
    }
    if units.len() > MAX_LINKED_DAG_MODULES {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::TooManyModules,
            format!(
                "DAG contains {} modules, exceeding MAX_LINKED_DAG_MODULES ({MAX_LINKED_DAG_MODULES})",
                units.len()
            ),
        ));
    }
    if base_addr_start == 0 || !base_addr_start.is_multiple_of(NSTO_DAG_PAGE_SIZE_4K) {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::BaseAllocOverflow,
            format!("base_addr_start 0x{base_addr_start:016x} must be non-zero and 4 KiB aligned"),
        ));
    }

    // 1. Parse and verify every .nsto module via Verus-backed `parse_and_verify_nsto`.
    let mut parsed_artifacts: Vec<NstoArtifact> = Vec::with_capacity(units.len());
    let mut artifact_to_input_idx: BTreeMap<[u8; 32], usize> = BTreeMap::new();
    let mut abi_to_input_idx: BTreeMap<[u8; 32], Option<usize>> = BTreeMap::new();
    let mut dag_isa: Option<NstoIsa> = expected_isa;

    for (idx, unit) in units.iter().enumerate() {
        let artifact = parse_and_verify_nsto(&unit.nsto_bytes)
            .map_err(NstoDagLinkError::from_nsto_error)?;
        match dag_isa {
            None => dag_isa = Some(artifact.isa()),
            Some(required_isa) => {
                if artifact.isa() != required_isa {
                    return Err(NstoDagLinkError::new(
                        NstoDagLinkErrorKind::IsaMismatch,
                        format!(
                            "module `{}` ISA {} disagrees with DAG ISA {}",
                            unit.module_name,
                            artifact.isa().label(),
                            required_isa.label()
                        ),
                    ));
                }
            }
        }
        validate_module_contract_binding(unit, &artifact)?;
        let art_b3 = artifact.artifact_blake3();
        if artifact_to_input_idx.insert(art_b3, idx).is_some() {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::DuplicateModule,
                format!(
                    "duplicate .nsto artifact_blake3 in DAG for module `{}`",
                    unit.module_name
                ),
            ));
        }
        abi_to_input_idx
            .entry(unit.abi_id)
            .and_modify(|slot| *slot = None)
            .or_insert(Some(idx));
        parsed_artifacts.push(artifact);
    }

    let resolved_isa = dag_isa.ok_or_else(|| {
        NstoDagLinkError::new(NstoDagLinkErrorKind::EmptyDag, "no ISA resolved")
    })?;

    // 2. Resolve every declared dependency by exact (artifact_blake3, abi_id), or by unique
    //    Layer-3 `abi_id` when `dep_artifact_blake3 == [0u8; 32]` (logical 4-layer link).
    //    Collect edges `(callee -> caller)` so Verus topological ranks increase from leaves to roots.
    let zero_digest = [0u8; 32];
    let mut edge_from: Vec<usize> = Vec::new();
    let mut edge_to: Vec<usize> = Vec::new();
    let mut input_dep_targets: Vec<Vec<usize>> = Vec::with_capacity(units.len());

    for (caller_idx, artifact) in parsed_artifacts.iter().enumerate() {
        let mut deps_for_caller = Vec::with_capacity(artifact.deps().len());
        for dep in artifact.deps() {
            let callee_idx = if ct_root_eq(&dep.dep_artifact_blake3, &zero_digest) {
                match abi_to_input_idx.get(&dep.dep_abi_id) {
                    Some(Some(idx)) => *idx,
                    Some(None) => {
                        return Err(NstoDagLinkError::new(
                            NstoDagLinkErrorKind::DuplicateModule,
                            format!(
                                "module `{}` logical dep_abi_id is ambiguous across multiple modules",
                                units[caller_idx].module_name
                            ),
                        ));
                    }
                    None => {
                        return Err(NstoDagLinkError::new(
                            NstoDagLinkErrorKind::MissingDependency,
                            format!(
                                "module `{}` references missing logical dep_abi_id",
                                units[caller_idx].module_name
                            ),
                        ));
                    }
                }
            } else {
                let Some(&idx) = artifact_to_input_idx.get(&dep.dep_artifact_blake3) else {
                    return Err(NstoDagLinkError::new(
                        NstoDagLinkErrorKind::MissingDependency,
                        format!(
                            "module `{}` references missing .nsto dependency",
                            units[caller_idx].module_name
                        ),
                    ));
                };
                if !ct_root_eq(&dep.dep_abi_id, &units[idx].abi_id) {
                    return Err(NstoDagLinkError::new(
                        NstoDagLinkErrorKind::AbiIdMismatch,
                        format!(
                            "module `{}` dep_abi_id disagrees with callee `{}` Layer-3 abi_id",
                            units[caller_idx].module_name, units[idx].module_name
                        ),
                    ));
                }
                idx
            };
            edge_from.push(callee_idx);
            edge_to.push(caller_idx);
            deps_for_caller.push(callee_idx);
        }
        input_dep_targets.push(deps_for_caller);
    }

    // 3. Run Verus-verified `validate_nsto_dep_graph_acyclic` directly (zero duplicate cycle code!).
    let mut rank_buf = vec![0usize; units.len()];
    validate_nsto_dep_graph_acyclic(units.len(), &edge_from, &edge_to, &mut rank_buf).map_err(
        |err| match err {
            NstoDepCoreError::DepGraphCycle => NstoDagLinkError::new(
                NstoDagLinkErrorKind::CycleDetected,
                "directed cycle detected in .nsto module dependency graph (rejected fail-closed)",
            ),
            NstoDepCoreError::DepGraphEdgeSliceMismatch
            | NstoDepCoreError::DepGraphRankBufTooShort
            | NstoDepCoreError::DepGraphNodeOutOfBounds
            | NstoDepCoreError::DepRecordOutOfBounds
            | NstoDepCoreError::InvalidHotswapSlot
            | NstoDepCoreError::HotswapOldKeyMismatch
            | NstoDepCoreError::HotswapDepEvicted
            | NstoDepCoreError::HotswapDepNotAdmitted => NstoDagLinkError::new(
                NstoDagLinkErrorKind::CycleDetected,
                format!("Verus dependency graph validation failed: {err:?}"),
            ),
        },
    )?;

    // 4. Deterministic bottom-up topological order from Verus `rank_buf` (leaves first).
    let mut topo_input_order: Vec<usize> = (0..units.len()).collect();
    topo_input_order.sort_by_key(|&idx| (rank_buf[idx], idx));

    // 5. Bind each module in topological order into Verus-backed `ArtifactBaseTableCore`
    //    and compute transitive inclusive stack & instruction bounds (`caller_to_callee_inclusive_contract`).
    let mut base_table = ArtifactBaseTableCore::new();
    let mut slots: Vec<LinkedModuleSlot> = Vec::with_capacity(units.len());
    let mut input_to_slot: Vec<Option<usize>> = vec![None; units.len()];
    let mut name_to_slot: BTreeMap<String, usize> = BTreeMap::new();
    let mut artifact_to_slot: BTreeMap<[u8; 32], usize> = BTreeMap::new();
    let mut cursor_addr = base_addr_start;

    for (topo_pos, &input_idx) in topo_input_order.iter().enumerate() {
        let unit = &units[input_idx];
        let artifact = parsed_artifacts[input_idx].clone();
        let art_b3 = artifact.artifact_blake3();
        let code_b3 = artifact.code_blake3();
        let entry_count = artifact.entry_count();
        let code_len = artifact.code_len();
        let local_max_stack_bytes = artifact_local_max_stack(&artifact);

        let aligned_span = align_up_4k(code_len)?;
        let base_addr = cursor_addr;
        let next_cursor = cursor_addr.checked_add(aligned_span).ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::BaseAllocOverflow,
                "ArtifactBaseTable RX region allocation overflowed u64",
            )
        })?;

        let dep_slot_index = base_table
            .register_artifact(base_addr, artifact)
            .map_err(NstoDagLinkError::from_nsto_error)?;
        cursor_addr = next_cursor;

        let mut trampoline_addrs = Vec::with_capacity(entry_count as usize);
        for e_idx in 0..entry_count {
            let addr = base_table
                .resolve_slot_address(dep_slot_index, e_idx)
                .map_err(NstoDagLinkError::from_nsto_error)?;
            trampoline_addrs.push(addr);
        }

        // Compose inclusive stack and instruction bounds bottom-up over already-linked callees.
        let mut max_dep_inclusive_stack = 0u64;
        let mut sum_dep_inclusive_insn = 0u64;
        let mut bound_deps = Vec::with_capacity(input_dep_targets[input_idx].len());

        for &callee_input_idx in &input_dep_targets[input_idx] {
            let callee_slot_idx = input_to_slot[callee_input_idx].ok_or_else(|| {
                NstoDagLinkError::new(
                    NstoDagLinkErrorKind::CycleDetected,
                    "topological invariant violated: callee not yet bound before caller",
                )
            })?;
            let callee_slot = &slots[callee_slot_idx];
            if callee_slot.inclusive_stack_bytes > max_dep_inclusive_stack {
                max_dep_inclusive_stack = callee_slot.inclusive_stack_bytes;
            }
            sum_dep_inclusive_insn = sum_dep_inclusive_insn
                .checked_add(callee_slot.inclusive_insn_bound)
                .ok_or_else(|| {
                    NstoDagLinkError::new(
                        NstoDagLinkErrorKind::InsnBoundOverflow,
                        format!(
                            "transitive inclusive instruction bound overflow for module `{}`",
                            unit.module_name
                        ),
                    )
                })?;
            bound_deps.push(BoundDepEdge {
                dep_slot_index: callee_slot_idx,
                dep_artifact_blake3: callee_slot.artifact_blake3,
                dep_abi_id: callee_slot.abi_id,
                trampoline_base_addr: callee_slot.base_addr,
            });
        }

        let inclusive_stack_bytes = local_max_stack_bytes
            .checked_add(max_dep_inclusive_stack)
            .ok_or_else(|| {
                NstoDagLinkError::new(
                    NstoDagLinkErrorKind::StackBoundOverflow,
                    format!(
                        "transitive inclusive stack bound overflow for module `{}`",
                        unit.module_name
                    ),
                )
            })?;
        let inclusive_insn_bound = unit
            .local_insn_bound
            .checked_add(sum_dep_inclusive_insn)
            .ok_or_else(|| {
                NstoDagLinkError::new(
                    NstoDagLinkErrorKind::InsnBoundOverflow,
                    format!(
                        "transitive inclusive instruction bound overflow for module `{}`",
                        unit.module_name
                    ),
                )
            })?;

        if inclusive_stack_bytes > budget.max_inclusive_stack_bytes {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ResourceLimitExceeded,
                format!(
                    "module `{}` inclusive stack {}B exceeds policy budget {}B",
                    unit.module_name, inclusive_stack_bytes, budget.max_inclusive_stack_bytes
                ),
            ));
        }
        if inclusive_insn_bound > budget.max_inclusive_insn_bound {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ResourceLimitExceeded,
                format!(
                    "module `{}` inclusive instruction bound {} exceeds policy budget {}",
                    unit.module_name, inclusive_insn_bound, budget.max_inclusive_insn_bound
                ),
            ));
        }

        input_to_slot[input_idx] = Some(dep_slot_index);
        name_to_slot.insert(unit.module_name.clone(), dep_slot_index);
        artifact_to_slot.insert(art_b3, dep_slot_index);

        slots.push(LinkedModuleSlot {
            module_name: unit.module_name.clone(),
            dep_slot_index,
            topological_order_index: topo_pos,
            base_addr,
            generation: 1u64,
            spec_id: unit.spec_id,
            contract_id: unit.contract_id,
            abi_id: unit.abi_id,
            artifact_blake3: art_b3,
            code_blake3: code_b3,
            local_max_stack_bytes,
            local_insn_bound: unit.local_insn_bound,
            inclusive_stack_bytes,
            inclusive_insn_bound,
            bound_deps,
            trampoline_addrs,
            callee_contract: unit.callee_contract.clone(),
        });
    }

    let dag_digest_blake3 = compute_dag_digest(resolved_isa, &base_table, &slots);

    Ok(LinkedNstoDag {
        isa: resolved_isa,
        budget,
        next_alloc_addr: cursor_addr,
        base_table,
        slots,
        name_to_slot,
        artifact_to_slot,
        dag_digest_blake3,
    })
}

impl LinkedNstoDag {
    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub const fn budget(&self) -> NstoResourceBudget {
        self.budget
    }

    pub fn base_table(&self) -> &ArtifactBaseTableCore {
        &self.base_table
    }

    pub fn slots(&self) -> &[LinkedModuleSlot] {
        &self.slots
    }

    pub fn slot(&self, dep_slot_index: usize) -> Option<&LinkedModuleSlot> {
        self.slots.get(dep_slot_index)
    }

    pub fn slot_by_name(&self, module_name: &str) -> Option<&LinkedModuleSlot> {
        let &idx = self.name_to_slot.get(module_name)?;
        self.slots.get(idx)
    }

    pub fn slot_by_artifact(&self, artifact_blake3: &[u8; 32]) -> Option<&LinkedModuleSlot> {
        let &idx = self.artifact_to_slot.get(artifact_blake3)?;
        self.slots.get(idx)
    }

    pub const fn dag_digest_blake3(&self) -> &[u8; 32] {
        &self.dag_digest_blake3
    }

    /// Resolve `(dep_slot_index, entry_slot_index)` directly through the Verus-backed
    /// [`ArtifactBaseTableCore::resolve_slot_address`].
    pub fn resolve_trampoline_addr(
        &self,
        dep_slot_index: usize,
        entry_slot_index: u32,
    ) -> Result<u64, NstoDagLinkError> {
        self.base_table
            .resolve_slot_address(dep_slot_index, entry_slot_index)
            .map_err(NstoDagLinkError::from_nsto_error)
    }

    fn verify_candidate_deps_and_acyclicity(
        &self,
        slot_idx: usize,
        old_key: [u8; 32],
        new_artifact: &NstoArtifact,
    ) -> Result<Vec<usize>, NstoDagLinkError> {
        let new_key = new_artifact.artifact_blake3();
        let table_slots: Vec<[u8; 32]> = self.slots.iter().map(|s| s.artifact_blake3).collect();

        // 1. Verus-verified non-self-eviction check (`check_hotswap_dep_not_evicted`).
        check_hotswap_deps_survive(slot_idx, old_key, new_key, new_artifact.deps(), &table_slots)
            .map_err(|err| match err {
                NstoDepCoreError::HotswapDepEvicted => NstoDagLinkError::new(
                    NstoDagLinkErrorKind::HotswapDepEvicted,
                    "hot-swap candidate depends on the old artifact being evicted from this slot",
                ),
                NstoDepCoreError::HotswapDepNotAdmitted => NstoDagLinkError::new(
                    NstoDagLinkErrorKind::MissingDependency,
                    "hot-swap candidate declares an unadmitted dependency",
                ),
                NstoDepCoreError::InvalidHotswapSlot
                | NstoDepCoreError::HotswapOldKeyMismatch
                | NstoDepCoreError::DepRecordOutOfBounds
                | NstoDepCoreError::DepGraphEdgeSliceMismatch
                | NstoDepCoreError::DepGraphRankBufTooShort
                | NstoDepCoreError::DepGraphNodeOutOfBounds
                | NstoDepCoreError::DepGraphCycle => NstoDagLinkError::new(
                    NstoDagLinkErrorKind::InvalidModuleSlot,
                    format!("Verus hot-swap dep survival check failed: {err:?}"),
                ),
            })?;

        // 2. Map candidate deps to surviving slot indices and verify Layer-3 `abi_id`.
        let mut new_dep_slots = Vec::with_capacity(new_artifact.deps().len());
        for dep in new_artifact.deps() {
            let Some(&dep_slot) = self.artifact_to_slot.get(&dep.dep_artifact_blake3) else {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::MissingDependency,
                    "hot-swap candidate references missing dependency slot",
                ));
            };
            if dep_slot == slot_idx && !ct_root_eq(&old_key, &new_key) {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::HotswapDepEvicted,
                    "hot-swap candidate references self-evicted slot",
                ));
            }
            if !ct_root_eq(&dep.dep_abi_id, &self.slots[dep_slot].abi_id) {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::AbiIdMismatch,
                    "hot-swap candidate dep_abi_id disagrees with target slot abi_id",
                ));
            }
            new_dep_slots.push(dep_slot);
        }

        // 3. Run Verus-verified global DAG acyclicity check over ALL slots.
        let mut edge_from = Vec::new();
        let mut edge_to = Vec::new();
        for (s_idx, s) in self.slots.iter().enumerate() {
            if s_idx == slot_idx {
                for &d in &new_dep_slots {
                    edge_from.push(d);
                    edge_to.push(s_idx);
                }
            } else {
                for d in &s.bound_deps {
                    edge_from.push(d.dep_slot_index);
                    edge_to.push(s_idx);
                }
            }
        }
        let mut rank_buf = vec![0usize; self.slots.len()];
        validate_nsto_dep_graph_acyclic(self.slots.len(), &edge_from, &edge_to, &mut rank_buf)
            .map_err(|_| {
                NstoDagLinkError::new(
                    NstoDagLinkErrorKind::CycleDetected,
                    "hot-swap candidate introduces a directed dependency cycle",
                )
            })?;

        Ok(new_dep_slots)
    }

    fn recompute_inclusive_bounds_for_all_slots(
        &self,
        candidate_slots: &mut [LinkedModuleSlot],
    ) -> Result<(), NstoDagLinkError> {
        let mut edge_from = Vec::new();
        let mut edge_to = Vec::new();
        for (caller_idx, slot) in candidate_slots.iter().enumerate() {
            for dep in &slot.bound_deps {
                edge_from.push(dep.dep_slot_index);
                edge_to.push(caller_idx);
            }
        }
        let mut rank_buf = vec![0usize; candidate_slots.len()];
        validate_nsto_dep_graph_acyclic(
            candidate_slots.len(),
            &edge_from,
            &edge_to,
            &mut rank_buf,
        )
        .map_err(|_| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::CycleDetected,
                "cycle detected while recomputing inclusive DAG bounds",
            )
        })?;

        let mut order: Vec<usize> = (0..candidate_slots.len()).collect();
        order.sort_by_key(|&i| (rank_buf[i], i));

        for (topo_pos, &idx) in order.iter().enumerate() {
            let mut max_dep_stack = 0u64;
            let mut sum_dep_insn = 0u64;
            for dep in &candidate_slots[idx].bound_deps {
                let ds = &candidate_slots[dep.dep_slot_index];
                if ds.inclusive_stack_bytes > max_dep_stack {
                    max_dep_stack = ds.inclusive_stack_bytes;
                }
                sum_dep_insn = sum_dep_insn
                    .checked_add(ds.inclusive_insn_bound)
                    .ok_or_else(|| {
                        NstoDagLinkError::new(
                            NstoDagLinkErrorKind::InsnBoundOverflow,
                            "inclusive instruction bound overflow during hot-swap",
                        )
                    })?;
            }
            let inc_stack = candidate_slots[idx]
                .local_max_stack_bytes
                .checked_add(max_dep_stack)
                .ok_or_else(|| {
                    NstoDagLinkError::new(
                        NstoDagLinkErrorKind::StackBoundOverflow,
                        "inclusive stack bound overflow during hot-swap",
                    )
                })?;
            let inc_insn = candidate_slots[idx]
                .local_insn_bound
                .checked_add(sum_dep_insn)
                .ok_or_else(|| {
                    NstoDagLinkError::new(
                        NstoDagLinkErrorKind::InsnBoundOverflow,
                        "inclusive instruction bound overflow during hot-swap",
                    )
                })?;
            if inc_stack > self.budget.max_inclusive_stack_bytes
                || inc_insn > self.budget.max_inclusive_insn_bound
            {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::ResourceLimitExceeded,
                    "post-hotswap transitive inclusive bounds exceed policy budget",
                ));
            }
            candidate_slots[idx].topological_order_index = topo_pos;
            candidate_slots[idx].inclusive_stack_bytes = inc_stack;
            candidate_slots[idx].inclusive_insn_bound = inc_insn;
        }
        Ok(())
    }

    fn dependent_caller_slots(&self, target_slot: usize) -> Vec<usize> {
        let mut callers = Vec::new();
        for (idx, s) in self.slots.iter().enumerate() {
            if s.bound_deps
                .iter()
                .any(|d| d.dep_slot_index == target_slot)
            {
                callers.push(idx);
            }
        }
        callers
    }

    /// Perform an atomic zero-rebuild live hot-swap of an active callee slot `dep_slot_index`
    /// under Verus-verified monotone subsumption (`c_new ⊑ c_old`), identical `spec_id`/`abi_id`,
    /// tightened/equal `local_insn_bound`, Verus non-self-eviction, and Verus DAG acyclicity.
    ///
    /// On ANY error, `self` is completely untouched (atomic rollback).
    pub fn hot_swap_tighter_callee(
        &mut self,
        dep_slot_index: usize,
        candidate: &NstoModuleUnit,
    ) -> Result<LinkedDagHotSwapReceipt, NstoDagLinkError> {
        let old_slot = self.slots.get(dep_slot_index).ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::InvalidModuleSlot,
                format!("module slot {dep_slot_index} does not exist"),
            )
        })?;
        if !ct_root_eq(&old_slot.spec_id, &candidate.spec_id) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::SpecIdMismatch,
                "hot-swap candidate drifted Layer-1 spec_id",
            ));
        }
        if !ct_root_eq(&old_slot.abi_id, &candidate.abi_id) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::AbiIdMismatch,
                "hot-swap candidate drifted Layer-3 abi_id",
            ));
        }
        if candidate.local_insn_bound > old_slot.local_insn_bound {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::HotswapInsnWidened,
                format!(
                    "hot-swap candidate widened local_insn_bound ({} > {})",
                    candidate.local_insn_bound, old_slot.local_insn_bound
                ),
            ));
        }
        // P0-4: Forbid unverified `callee_contract` overwrite in `hot_swap_tighter_callee`!
        if candidate.callee_contract.is_some()
            && candidate.callee_contract.as_ref() != old_slot.callee_contract.as_ref()
        {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::CalleeContractOverwriteForbidden,
                "hot_swap_tighter_callee forbids unverified callee_contract replacement; use hot_swap_with_refinement_subtyping",
            ));
        }

        let old_inclusive_stack = old_slot.inclusive_stack_bytes;
        let old_inclusive_insn = old_slot.inclusive_insn_bound;
        let preserved_callee_contract = old_slot.callee_contract.clone();

        let new_artifact = parse_and_verify_nsto(&candidate.nsto_bytes)
            .map_err(NstoDagLinkError::from_nsto_error)?;
        validate_module_contract_binding(candidate, &new_artifact)?;

        let old_key = old_slot.artifact_blake3;
        let new_key = new_artifact.artifact_blake3();
        if let Some(&existing) = self.artifact_to_slot.get(&new_key) {
            if existing != dep_slot_index {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::DuplicateModule,
                    format!("hot-swap artifact already admitted at slot {existing}"),
                ));
            }
        }

        let new_dep_slots =
            self.verify_candidate_deps_and_acyclicity(dep_slot_index, old_key, &new_artifact)?;

        let aligned_span = align_up_4k(new_artifact.code_len())?;
        let new_base_addr = self.next_alloc_addr;
        let next_cursor = new_base_addr.checked_add(aligned_span).ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::BaseAllocOverflow,
                "hot-swap RX allocation overflowed u64",
            )
        })?;

        // Stage into a cloned base table so ANY failure leaves `self.base_table` untouched.
        let mut staged_table = self.base_table.clone();
        let new_generation = staged_table
            .hot_swap_artifact(dep_slot_index, new_base_addr, new_artifact.clone())
            .map_err(NstoDagLinkError::from_nsto_error)?;

        let mut new_trampolines = Vec::with_capacity(new_artifact.entry_count() as usize);
        for e_idx in 0..new_artifact.entry_count() {
            let addr = staged_table
                .resolve_slot_address(dep_slot_index, e_idx)
                .map_err(NstoDagLinkError::from_nsto_error)?;
            new_trampolines.push(addr);
        }

        let mut staged_slots = self.slots.clone();
        let old_base_addr = staged_slots[dep_slot_index].base_addr;
        let bound_deps: Vec<BoundDepEdge> = new_dep_slots
            .iter()
            .map(|&d| BoundDepEdge {
                dep_slot_index: d,
                dep_artifact_blake3: staged_slots[d].artifact_blake3,
                dep_abi_id: staged_slots[d].abi_id,
                trampoline_base_addr: staged_slots[d].base_addr,
            })
            .collect();

        staged_slots[dep_slot_index].base_addr = new_base_addr;
        staged_slots[dep_slot_index].generation = new_generation;
        staged_slots[dep_slot_index].artifact_blake3 = new_key;
        staged_slots[dep_slot_index].code_blake3 = new_artifact.code_blake3();
        staged_slots[dep_slot_index].local_max_stack_bytes =
            artifact_local_max_stack(&new_artifact);
        staged_slots[dep_slot_index].local_insn_bound = candidate.local_insn_bound;
        staged_slots[dep_slot_index].bound_deps = bound_deps;
        staged_slots[dep_slot_index].trampoline_addrs = new_trampolines;
        staged_slots[dep_slot_index].callee_contract = preserved_callee_contract;

        // Update dependent callers' bound trampoline base pointers (zero caller rebuild!).
        let preserved_caller_slots = self.dependent_caller_slots(dep_slot_index);
        for &caller_idx in &preserved_caller_slots {
            for dep in &mut staged_slots[caller_idx].bound_deps {
                if dep.dep_slot_index == dep_slot_index {
                    dep.dep_artifact_blake3 = new_key;
                    dep.trampoline_base_addr = new_base_addr;
                }
            }
        }

        self.recompute_inclusive_bounds_for_all_slots(&mut staged_slots)?;

        // P0-4: Enforce non-widening *inclusive* stack & instruction bounds on zero-reproof hot-swap!
        if staged_slots[dep_slot_index].inclusive_stack_bytes > old_inclusive_stack {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::HotswapInclusiveStackWidened,
                format!(
                    "zero-reproof hot-swap widened transitive inclusive_stack_bytes ({} > {})",
                    staged_slots[dep_slot_index].inclusive_stack_bytes, old_inclusive_stack
                ),
            ));
        }
        if staged_slots[dep_slot_index].inclusive_insn_bound > old_inclusive_insn {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::HotswapInclusiveInsnWidened,
                format!(
                    "zero-reproof hot-swap widened transitive inclusive_insn_bound ({} > {})",
                    staged_slots[dep_slot_index].inclusive_insn_bound, old_inclusive_insn
                ),
            ));
        }

        let new_digest = compute_dag_digest(self.isa, &staged_table, &staged_slots);

        // Atomic commit.
        self.base_table = staged_table;
        self.slots = staged_slots;
        self.next_alloc_addr = next_cursor;
        if !ct_root_eq(&old_key, &new_key) {
            let _ = self.artifact_to_slot.remove(&old_key);
        }
        self.artifact_to_slot.insert(new_key, dep_slot_index);
        self.dag_digest_blake3 = new_digest;

        Ok(LinkedDagHotSwapReceipt {
            dep_slot_index,
            old_artifact_blake3: old_key,
            new_artifact_blake3: new_key,
            old_base_addr,
            new_base_addr,
            new_generation,
            early_cutoff: CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
            preserved_caller_slots,
            upgrade_cert_blake3: None,
            dag_digest_blake3: new_digest,
        })
    }

    /// Perform an atomic zero-reproof live hot-swap of an active callee slot `dep_slot_index`
    /// authorized by a content-addressed refinement subtyping upgrade certificate (`C -> C'`)
    /// proving contravariant inputs (`in_C <: in_C'`), covariant output (`out_C' <: out_C`),
    /// and monotone resource bounds (`stack' <= stack && insn' <= insn`) via
    /// `check_refinement_subtyping_variance`.
    ///
    /// Rejects any weakened variance or loosened bound fail-closed with
    /// [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`] and zero mutation to active slots.
    pub fn hot_swap_with_refinement_subtyping(
        &mut self,
        dep_slot_index: usize,
        candidate: &NstoModuleUnit,
        catalog: &NstoSubtypeEdgeCatalog,
    ) -> Result<LinkedDagHotSwapReceipt, NstoDagLinkError> {
        let old_slot = self.slots.get(dep_slot_index).ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::InvalidModuleSlot,
                format!("module slot {dep_slot_index} does not exist"),
            )
        })?;
        if !ct_root_eq(&old_slot.spec_id, &candidate.spec_id) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::SpecIdMismatch,
                "subtype hot-swap candidate drifted Layer-1 spec_id",
            ));
        }
        let old_contract = old_slot.callee_contract.as_ref().ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::RefinementContractMissing,
                format!(
                    "active slot {dep_slot_index} (`{}`) has no RefinementCalleeContract",
                    old_slot.module_name
                ),
            )
        })?;
        let new_contract = candidate.callee_contract.as_ref().ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::RefinementContractMissing,
                format!(
                    "candidate `{}` has no RefinementCalleeContract",
                    candidate.module_name
                ),
            )
        })?;

        // 1. Verify contravariant-input / covariant-output subtyping variance & monotone bounds
        //    AND confirm all constituent subtyping edges exist in the verified catalog!
        let cert: VerifiedNstoUpgradeCert = catalog
            .authorize_zero_reproof_upgrade(old_contract, new_contract)
            .map_err(NstoDagLinkError::from_subtype_error)?;

        // P1-1(d): Validate calling-convention / primitive-width ABI compatibility on subtype swap.
        let zero_abi = [0u8; 32];
        if ct_root_eq(&candidate.abi_id, &zero_abi) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::AbiIdMismatch,
                "subtype hot-swap candidate abi_id must be non-zero",
            ));
        }
        if old_contract.param_types.len() != new_contract.param_types.len()
            || old_contract.return_type.base_prim() != new_contract.return_type.base_prim()
            || old_contract
                .param_types
                .iter()
                .zip(new_contract.param_types.iter())
                .any(|(o, n)| o.base_prim() != n.base_prim())
        {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::AbiIdMismatch,
                "subtype hot-swap candidate changed parameter/return calling-convention primitive ABI",
            ));
        }

        let old_inclusive_stack = old_slot.inclusive_stack_bytes;
        let old_inclusive_insn = old_slot.inclusive_insn_bound;

        // 2. Parse & verify candidate .nsto binary + contract_id binding.
        let new_artifact = parse_and_verify_nsto(&candidate.nsto_bytes)
            .map_err(NstoDagLinkError::from_nsto_error)?;
        if new_artifact.isa() != self.isa {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::IsaMismatch,
                "subtype hot-swap candidate ISA disagrees with linked DAG ISA",
            ));
        }
        validate_module_contract_binding(candidate, &new_artifact)?;
        if !ct_root_eq(&candidate.contract_id, &cert.new_contract_id()) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ContractIdMismatch,
                "candidate Layer-2 contract_id disagrees with RefinementUpgradeCertificate.new_contract_id",
            ));
        }
        if !ct_root_eq(&old_slot.contract_id, &cert.old_contract_id()) {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::ContractIdMismatch,
                "active slot Layer-2 contract_id disagrees with RefinementUpgradeCertificate.old_contract_id",
            ));
        }

        let old_key = old_slot.artifact_blake3;
        let new_key = new_artifact.artifact_blake3();
        if let Some(&existing) = self.artifact_to_slot.get(&new_key) {
            if existing != dep_slot_index {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::DuplicateModule,
                    format!("subtype hot-swap artifact already admitted at slot {existing}"),
                ));
            }
        }

        // 3. Verify Verus non-self-eviction and Verus global DAG acyclicity.
        let new_dep_slots =
            self.verify_candidate_deps_and_acyclicity(dep_slot_index, old_key, &new_artifact)?;

        // 4. Verify `old_slot` actually exports `cert.old_contract_id()` and allocate disjoint 4 KiB
        //    RX region, preserving ALL `ArtifactBaseTableCore` slot generations!
        let aligned_span = align_up_4k(new_artifact.code_len())?;
        let new_base_addr = self.next_alloc_addr;
        let next_cursor = new_base_addr.checked_add(aligned_span).ok_or_else(|| {
            NstoDagLinkError::new(
                NstoDagLinkErrorKind::BaseAllocOverflow,
                "subtype hot-swap RX allocation overflowed u64",
            )
        })?;
        let old_base_addr = old_slot.base_addr;

        // Stage into a cloned `ArtifactBaseTableCore` via `hot_swap_artifact_subtype` so ALL
        // other slots preserve their generations and slot `dep_slot_index` advances `gen -> gen + 1`!
        let mut staged_table = self.base_table.clone();
        let new_generation = staged_table
            .hot_swap_artifact_subtype(
                dep_slot_index,
                new_base_addr,
                new_artifact.clone(),
                &cert.old_contract_id(),
                &cert.new_contract_id(),
            )
            .map_err(NstoDagLinkError::from_nsto_error)?;

        let mut new_trampolines = Vec::with_capacity(new_artifact.entry_count() as usize);
        for e_idx in 0..new_artifact.entry_count() {
            let addr = staged_table
                .resolve_slot_address(dep_slot_index, e_idx)
                .map_err(NstoDagLinkError::from_nsto_error)?;
            new_trampolines.push(addr);
        }

        let mut staged_slots = self.slots.clone();
        let bound_deps: Vec<BoundDepEdge> = new_dep_slots
            .iter()
            .map(|&d| BoundDepEdge {
                dep_slot_index: d,
                dep_artifact_blake3: staged_slots[d].artifact_blake3,
                dep_abi_id: staged_slots[d].abi_id,
                trampoline_base_addr: staged_slots[d].base_addr,
            })
            .collect();

        staged_slots[dep_slot_index].base_addr = new_base_addr;
        staged_slots[dep_slot_index].generation = new_generation;
        staged_slots[dep_slot_index].contract_id = candidate.contract_id;
        staged_slots[dep_slot_index].abi_id = candidate.abi_id;
        staged_slots[dep_slot_index].artifact_blake3 = new_key;
        staged_slots[dep_slot_index].code_blake3 = new_artifact.code_blake3();
        staged_slots[dep_slot_index].local_max_stack_bytes =
            artifact_local_max_stack(&new_artifact);
        staged_slots[dep_slot_index].local_insn_bound = candidate.local_insn_bound;
        staged_slots[dep_slot_index].bound_deps = bound_deps;
        staged_slots[dep_slot_index].trampoline_addrs = new_trampolines;
        staged_slots[dep_slot_index].callee_contract = Some(new_contract.clone());

        let preserved_caller_slots = self.dependent_caller_slots(dep_slot_index);
        for &caller_idx in &preserved_caller_slots {
            for dep in &mut staged_slots[caller_idx].bound_deps {
                if dep.dep_slot_index == dep_slot_index {
                    dep.dep_artifact_blake3 = new_key;
                    dep.dep_abi_id = candidate.abi_id;
                    dep.trampoline_base_addr = new_base_addr;
                }
            }
        }

        self.recompute_inclusive_bounds_for_all_slots(&mut staged_slots)?;

        // P0-4: Enforce non-widening *inclusive* stack & instruction bounds on subtype hot-swap!
        if staged_slots[dep_slot_index].inclusive_stack_bytes > old_inclusive_stack {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::HotswapInclusiveStackWidened,
                format!(
                    "subtype hot-swap widened transitive inclusive_stack_bytes ({} > {})",
                    staged_slots[dep_slot_index].inclusive_stack_bytes, old_inclusive_stack
                ),
            ));
        }
        if staged_slots[dep_slot_index].inclusive_insn_bound > old_inclusive_insn {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::HotswapInclusiveInsnWidened,
                format!(
                    "subtype hot-swap widened transitive inclusive_insn_bound ({} > {})",
                    staged_slots[dep_slot_index].inclusive_insn_bound, old_inclusive_insn
                ),
            ));
        }

        let new_digest = compute_dag_digest(self.isa, &staged_table, &staged_slots);

        // Atomic commit.
        self.base_table = staged_table;
        self.slots = staged_slots;
        self.next_alloc_addr = next_cursor;
        if !ct_root_eq(&old_key, &new_key) {
            let _ = self.artifact_to_slot.remove(&old_key);
        }
        self.artifact_to_slot.insert(new_key, dep_slot_index);
        self.dag_digest_blake3 = new_digest;

        Ok(LinkedDagHotSwapReceipt {
            dep_slot_index,
            old_artifact_blake3: old_key,
            new_artifact_blake3: new_key,
            old_base_addr,
            new_base_addr,
            new_generation,
            early_cutoff: CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
            preserved_caller_slots,
            upgrade_cert_blake3: Some(cert.certificate_blake3()),
            dag_digest_blake3: new_digest,
        })
    }

    /// Compute and certify the compositional root-to-leaf peak stack bound of this linked
    /// `.nsto` DAG against an explicit `abi_max_stack_bytes` budget via
    /// [`compose_dag_peak_stack_bytes`].
    pub fn compose_dag_peak_stack_bytes(
        &self,
        abi_max_stack_bytes: u64,
    ) -> Result<ComposedDagStackBound, NstoDagLinkError> {
        let mut nodes = Vec::with_capacity(self.slots.len());
        for slot in &self.slots {
            let callee_indices: Vec<usize> = slot
                .bound_deps
                .iter()
                .map(|d| d.dep_slot_index)
                .collect();
            nodes.push(NstoDagStackNode {
                module_name: slot.module_name.clone(),
                local_peak_stack_bytes: slot.local_max_stack_bytes,
                callee_indices,
            });
        }
        compose_dag_peak_stack_bytes(&nodes, abi_max_stack_bytes)
    }

    /// Verify non-widening CT leakage composition across all linked edges of this `.nsto` DAG,
    /// where `slot_policies[i]` gives the explicit [`NstoCtPolicy`] of `self.slots()[i]`.
    ///
    /// Fails closed with [`E_NSTO_CT_POLICY_MISSING`] if `slot_policies.len() != self.slots().len()`,
    /// or [`E_NSTO_CT_POLICY_DOWNGRADE`] if any constant-time caller links a weaker callee.
    pub fn compose_dag_ct_policy(
        &self,
        slot_policies: &[NstoCtPolicy],
    ) -> Result<ComposedDagCtPolicy, NstoDagLinkError> {
        if slot_policies.len() != self.slots.len() {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::CtPolicyMissing,
                format!(
                    "slot_policies length ({}) must exactly match linked DAG slot count ({})",
                    slot_policies.len(),
                    self.slots.len()
                ),
            ));
        }
        let mut nodes = Vec::with_capacity(self.slots.len());
        for (slot, &ct_policy) in self.slots.iter().zip(slot_policies.iter()) {
            let callee_indices: Vec<usize> = slot
                .bound_deps
                .iter()
                .map(|d| d.dep_slot_index)
                .collect();
            nodes.push(NstoDagCtNode {
                module_name: slot.module_name.clone(),
                ct_policy,
                callee_indices,
            });
        }
        compose_dag_ct_policy(&nodes)
    }

    /// Verify non-widening CT leakage composition across this linked `.nsto` DAG using an explicit
    /// `module_name -> NstoCtPolicy` map. Fails closed with [`E_NSTO_CT_POLICY_MISSING`] if ANY
    /// linked module is absent (zero implicit fallback defaults).
    pub fn compose_dag_ct_policy_by_name(
        &self,
        policies_by_module: &BTreeMap<&str, NstoCtPolicy>,
    ) -> Result<ComposedDagCtPolicy, NstoDagLinkError> {
        let mut slot_policies = Vec::with_capacity(self.slots.len());
        for slot in &self.slots {
            let Some(&policy) = policies_by_module.get(slot.module_name.as_str()) else {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::CtPolicyMissing,
                    format!(
                        "linked .nsto module `{}` has no declared NstoCtPolicy",
                        slot.module_name
                    ),
                ));
            };
            slot_policies.push(policy);
        }
        self.compose_dag_ct_policy(&slot_policies)
    }
}

/// Closed non-widening constant-time leakage policy lattice for `.nsto` DAG composition.
///
/// Strict security order:
/// `NonConstantTime (0) < ConstantTimeControlAndAddress (1) < ConstantTimeFullMicroarchFence (2)`.
///
/// A caller with policy `P_caller` may ONLY invoke callees with `P_callee >= P_caller`:
/// - `ConstantTimeControlAndAddress` callers can NEVER silently link `NonConstantTime` callees.
/// - `ConstantTimeFullMicroarchFence` callers can NEVER silently link `NonConstantTime` or
///   unfenced `ConstantTimeControlAndAddress` callees.
/// - `NonConstantTime` callers may safely invoke any stronger CT callee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NstoCtPolicy {
    NonConstantTime,
    ConstantTimeControlAndAddress,
    ConstantTimeFullMicroarchFence,
}

impl NstoCtPolicy {
    pub const fn from_leakage_policy_kind(kind: LeakagePolicyKind) -> Self {
        match kind {
            LeakagePolicyKind::ConstantTimeControlAndAddress => Self::ConstantTimeControlAndAddress,
            LeakagePolicyKind::ConstantTimeFullMicroarchFence => {
                Self::ConstantTimeFullMicroarchFence
            }
        }
    }

    pub const fn rank(self) -> u8 {
        match self {
            Self::NonConstantTime => 0,
            Self::ConstantTimeControlAndAddress => 1,
            Self::ConstantTimeFullMicroarchFence => 2,
        }
    }

    pub const fn wire_byte(self) -> u8 {
        self.rank()
    }

    pub const fn is_constant_time(self) -> bool {
        self.rank() >= 1
    }

    /// Returns `true` iff a callee with policy `self` is allowed to be called by a caller with
    /// policy `caller_policy` without widening / downgrading the caller's CT guarantee.
    pub const fn satisfies_caller_requirement(self, caller_policy: Self) -> bool {
        self.rank() >= caller_policy.rank()
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NonConstantTime => "non_constant_time",
            Self::ConstantTimeControlAndAddress => "constant_time_control_and_address",
            Self::ConstantTimeFullMicroarchFence => "constant_time_full_microarch_fence",
        }
    }
}

/// Node descriptor for checked compositional `.nsto` DAG stack-bound aggregation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoDagStackNode {
    pub module_name: String,
    pub local_peak_stack_bytes: u64,
    /// Indices into the node slice naming direct callees invoked by this module.
    pub callee_indices: Vec<usize>,
}

/// Sealed, private-constructor witness certifying the checked root-to-leaf peak stack bound
/// across an acyclic `.nsto` call DAG.
///
/// Constructible SOLELY by [`compose_dag_peak_stack_bytes`]. Intentionally implements ZERO
/// `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedDagStackBound {
    dag_peak_stack_bytes: u64,
    abi_max_stack_bytes: u64,
    per_node_inclusive_stack_bytes: Vec<u64>,
    critical_path_node_indices: Vec<usize>,
    composition_blake3: [u8; 32],
}

impl ComposedDagStackBound {
    pub const fn dag_peak_stack_bytes(&self) -> u64 {
        self.dag_peak_stack_bytes
    }

    pub const fn abi_max_stack_bytes(&self) -> u64 {
        self.abi_max_stack_bytes
    }

    pub fn per_node_inclusive_stack_bytes(&self) -> &[u64] {
        &self.per_node_inclusive_stack_bytes
    }

    pub fn critical_path_node_indices(&self) -> &[usize] {
        &self.critical_path_node_indices
    }

    pub const fn composition_blake3(&self) -> &[u8; 32] {
        &self.composition_blake3
    }
}

/// Node descriptor for non-widening CT leakage policy composition across an `.nsto` call DAG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoDagCtNode {
    pub module_name: String,
    pub ct_policy: NstoCtPolicy,
    /// Indices into the node slice naming direct callees invoked by this module.
    pub callee_indices: Vec<usize>,
}

/// Sealed, private-constructor witness certifying non-widening constant-time leakage composition
/// across every edge of an acyclic `.nsto` call DAG.
///
/// Constructible SOLELY by [`compose_dag_ct_policy`]. Intentionally implements ZERO `Deserialize`
/// and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedDagCtPolicy {
    per_node_effective_ct_policy: Vec<NstoCtPolicy>,
    strictest_dag_ct_policy: NstoCtPolicy,
    weakest_dag_ct_policy: NstoCtPolicy,
    checked_edge_count: usize,
    composition_blake3: [u8; 32],
}

impl ComposedDagCtPolicy {
    pub fn per_node_effective_ct_policy(&self) -> &[NstoCtPolicy] {
        &self.per_node_effective_ct_policy
    }

    pub const fn strictest_dag_ct_policy(&self) -> NstoCtPolicy {
        self.strictest_dag_ct_policy
    }

    pub const fn weakest_dag_ct_policy(&self) -> NstoCtPolicy {
        self.weakest_dag_ct_policy
    }

    pub const fn checked_edge_count(&self) -> usize {
        self.checked_edge_count
    }

    pub const fn composition_blake3(&self) -> &[u8; 32] {
        &self.composition_blake3
    }
}

fn validate_dag_topology_and_order<T, F>(
    nodes: &[T],
    mut callees_of: F,
    mut name_of: impl FnMut(&T) -> &str,
) -> Result<(Vec<usize>, usize), NstoDagLinkError>
where
    F: FnMut(&T) -> &[usize],
{
    if nodes.is_empty() {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::EmptyDag,
            "cannot compose over an empty .nsto call DAG",
        ));
    }
    if nodes.len() > MAX_LINKED_DAG_MODULES {
        return Err(NstoDagLinkError::new(
            NstoDagLinkErrorKind::TooManyModules,
            format!(
                "call DAG contains {} modules, exceeding MAX_LINKED_DAG_MODULES ({MAX_LINKED_DAG_MODULES})",
                nodes.len()
            ),
        ));
    }
    let mut edge_from = Vec::new();
    let mut edge_to = Vec::new();
    for (caller_idx, node) in nodes.iter().enumerate() {
        for &callee_idx in callees_of(node) {
            if callee_idx >= nodes.len() {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::MissingDependency,
                    format!(
                        "module `{}` references out-of-bounds callee index {callee_idx} (len={})",
                        name_of(node),
                        nodes.len()
                    ),
                ));
            }
            edge_from.push(callee_idx);
            edge_to.push(caller_idx);
        }
    }
    let edge_count = edge_from.len();
    let mut rank_buf = vec![0usize; nodes.len()];
    validate_nsto_dep_graph_acyclic(nodes.len(), &edge_from, &edge_to, &mut rank_buf).map_err(
        |err| match err {
            NstoDepCoreError::DepGraphCycle => NstoDagLinkError::new(
                NstoDagLinkErrorKind::CycleDetected,
                "directed cycle detected in .nsto call DAG (rejected fail-closed)",
            ),
            NstoDepCoreError::DepGraphEdgeSliceMismatch
            | NstoDepCoreError::DepGraphRankBufTooShort
            | NstoDepCoreError::DepGraphNodeOutOfBounds
            | NstoDepCoreError::DepRecordOutOfBounds
            | NstoDepCoreError::InvalidHotswapSlot
            | NstoDepCoreError::HotswapOldKeyMismatch
            | NstoDepCoreError::HotswapDepEvicted
            | NstoDepCoreError::HotswapDepNotAdmitted => NstoDagLinkError::new(
                NstoDagLinkErrorKind::CycleDetected,
                format!("Verus call DAG acyclicity check failed: {err:?}"),
            ),
        },
    )?;

    let mut topo_order: Vec<usize> = (0..nodes.len()).collect();
    topo_order.sort_by_key(|&idx| (rank_buf[idx], idx));
    Ok((topo_order, edge_count))
}

/// Checked compositional stack-bound aggregation across an acyclic `.nsto` call DAG.
///
/// Computes the exact maximum root-to-leaf path sum using `u64::checked_add` in Verus-verified
/// bottom-up topological order:
/// - Rejects cycles fail-closed via Verus `validate_nsto_dep_graph_acyclic` (`E_NSTO_CYCLE_DETECTED`).
/// - Rejects `u64` arithmetic overflow (`E_NSTO_STACK_BOUND_OVERFLOW`).
/// - Rejects any path whose composed stack exceeds `abi_max_stack_bytes`
///   (`E_NSTO_STACK_EXCEEDS_ABI_LIMIT`).
pub fn compose_dag_peak_stack_bytes(
    nodes: &[NstoDagStackNode],
    abi_max_stack_bytes: u64,
) -> Result<ComposedDagStackBound, NstoDagLinkError> {
    let (topo_order, _edge_count) = validate_dag_topology_and_order(
        nodes,
        |n| &n.callee_indices,
        |n| n.module_name.as_str(),
    )?;

    let mut inclusive_stack = vec![0u64; nodes.len()];
    let mut best_callee: Vec<Option<usize>> = vec![None; nodes.len()];

    for &idx in &topo_order {
        let NstoDagStackNode {
            module_name,
            local_peak_stack_bytes,
            callee_indices,
        } = &nodes[idx];

        let mut max_callee_stack = 0u64;
        let mut chosen_callee: Option<usize> = None;
        for &callee_idx in callee_indices {
            let c_stack = inclusive_stack[callee_idx];
            let better = match chosen_callee {
                None => true,
                Some(prev) => c_stack > max_callee_stack || (c_stack == max_callee_stack && callee_idx < prev),
            };
            if better {
                max_callee_stack = c_stack;
                chosen_callee = Some(callee_idx);
            }
        }

        let composed = local_peak_stack_bytes
            .checked_add(max_callee_stack)
            .ok_or_else(|| {
                NstoDagLinkError::new(
                    NstoDagLinkErrorKind::StackBoundOverflow,
                    format!(
                        "compositional stack bound overflow for module `{module_name}` ({local_peak_stack_bytes} + {max_callee_stack})"
                    ),
                )
            })?;

        if composed > abi_max_stack_bytes {
            return Err(NstoDagLinkError::new(
                NstoDagLinkErrorKind::StackExceedsAbiLimit,
                format!(
                    "composed peak stack for module `{module_name}` ({composed}B) exceeds abi_max_stack_bytes ({abi_max_stack_bytes}B)"
                ),
            ));
        }

        inclusive_stack[idx] = composed;
        best_callee[idx] = chosen_callee;
    }

    let mut dag_peak_stack_bytes = 0u64;
    let mut worst_root_idx = 0usize;
    for (idx, &inc) in inclusive_stack.iter().enumerate() {
        if inc > dag_peak_stack_bytes {
            dag_peak_stack_bytes = inc;
            worst_root_idx = idx;
        }
    }

    let mut critical_path_node_indices = Vec::new();
    let mut cursor = Some(worst_root_idx);
    while let Some(curr) = cursor {
        critical_path_node_indices.push(curr);
        cursor = best_callee[curr];
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(NSTO_DAG_STACK_COMPOSITION_DOMAIN);
    hasher.update(&abi_max_stack_bytes.to_le_bytes());
    hasher.update(&dag_peak_stack_bytes.to_le_bytes());
    hasher.update(&(nodes.len() as u32).to_le_bytes());
    for (idx, node) in nodes.iter().enumerate() {
        let NstoDagStackNode {
            module_name,
            local_peak_stack_bytes,
            callee_indices,
        } = node;
        hasher.update(&(module_name.len() as u32).to_le_bytes());
        hasher.update(module_name.as_bytes());
        hasher.update(&local_peak_stack_bytes.to_le_bytes());
        hasher.update(&inclusive_stack[idx].to_le_bytes());
        hasher.update(&(callee_indices.len() as u32).to_le_bytes());
        for &c in callee_indices {
            hasher.update(&(c as u32).to_le_bytes());
        }
    }
    hasher.update(&(critical_path_node_indices.len() as u32).to_le_bytes());
    for &p in &critical_path_node_indices {
        hasher.update(&(p as u32).to_le_bytes());
    }
    let composition_blake3 = *hasher.finalize().as_bytes();

    Ok(ComposedDagStackBound {
        dag_peak_stack_bytes,
        abi_max_stack_bytes,
        per_node_inclusive_stack_bytes: inclusive_stack,
        critical_path_node_indices,
        composition_blake3,
    })
}

/// Non-widening constant-time leakage contract composition across an acyclic `.nsto` call DAG.
///
/// Enforces fail-closed across EVERY call edge `(caller -> callee)` in Verus-verified bottom-up
/// topological order:
/// - Rejects cycles fail-closed (`E_NSTO_CYCLE_DETECTED`).
/// - Rejects ANY CT downgrade (`callee.ct_policy.rank() < caller.ct_policy.rank()`, e.g., a
///   `ConstantTime*` caller linking a `NonConstantTime` callee, or a `ConstantTimeFullMicroarchFence`
///   caller linking an unfenced `ConstantTimeControlAndAddress` callee) with
///   [`E_NSTO_CT_POLICY_DOWNGRADE`].
/// - Permits safe strengthening (e.g., a `NonConstantTime` caller invoking a `ConstantTime*` callee).
pub fn compose_dag_ct_policy(
    nodes: &[NstoDagCtNode],
) -> Result<ComposedDagCtPolicy, NstoDagLinkError> {
    let (topo_order, checked_edge_count) = validate_dag_topology_and_order(
        nodes,
        |n| &n.callee_indices,
        |n| n.module_name.as_str(),
    )?;

    let mut effective_policies = vec![NstoCtPolicy::NonConstantTime; nodes.len()];

    for &idx in &topo_order {
        let NstoDagCtNode {
            module_name: caller_name,
            ct_policy: caller_policy,
            callee_indices,
        } = &nodes[idx];

        let mut subgraph_min = *caller_policy;
        for &callee_idx in callee_indices {
            let callee_node = &nodes[callee_idx];
            if !callee_node.ct_policy.satisfies_caller_requirement(*caller_policy) {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::CtPolicyDowngrade,
                    format!(
                        "CT leakage downgrade forbidden: caller `{caller_name}` ({}) cannot link callee `{}` ({})",
                        caller_policy.as_str(),
                        callee_node.module_name,
                        callee_node.ct_policy.as_str()
                    ),
                ));
            }
            let callee_eff = effective_policies[callee_idx];
            if !callee_eff.satisfies_caller_requirement(*caller_policy) {
                return Err(NstoDagLinkError::new(
                    NstoDagLinkErrorKind::CtPolicyDowngrade,
                    format!(
                        "transitive CT leakage downgrade forbidden: caller `{caller_name}` ({}) reaches weaker effective policy ({}) via `{}`",
                        caller_policy.as_str(),
                        callee_eff.as_str(),
                        callee_node.module_name
                    ),
                ));
            }
            if callee_eff.rank() < subgraph_min.rank() {
                subgraph_min = callee_eff;
            }
        }
        effective_policies[idx] = subgraph_min;
    }

    let mut strictest = effective_policies[0];
    let mut weakest = effective_policies[0];
    for &p in &effective_policies {
        if p.rank() > strictest.rank() {
            strictest = p;
        }
        if p.rank() < weakest.rank() {
            weakest = p;
        }
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(NSTO_DAG_CT_COMPOSITION_DOMAIN);
    hasher.update(&(nodes.len() as u32).to_le_bytes());
    hasher.update(&(checked_edge_count as u32).to_le_bytes());
    hasher.update(&[strictest.wire_byte(), weakest.wire_byte()]);
    for (idx, node) in nodes.iter().enumerate() {
        let NstoDagCtNode {
            module_name,
            ct_policy,
            callee_indices,
        } = node;
        hasher.update(&(module_name.len() as u32).to_le_bytes());
        hasher.update(module_name.as_bytes());
        hasher.update(&[ct_policy.wire_byte(), effective_policies[idx].wire_byte()]);
        hasher.update(&(callee_indices.len() as u32).to_le_bytes());
        for &c in callee_indices {
            hasher.update(&(c as u32).to_le_bytes());
        }
    }
    let composition_blake3 = *hasher.finalize().as_bytes();

    Ok(ComposedDagCtPolicy {
        per_node_effective_ct_policy: effective_policies,
        strictest_dag_ct_policy: strictest,
        weakest_dag_ct_policy: weakest,
        checked_edge_count,
        composition_blake3,
    })
}

/// Compile-time invariant check verifying page size and max file size alignment.
const _: () = assert!(NSTO_DAG_PAGE_SIZE_4K == 4096);
const _: () = assert!(NSTO_MAX_FILE_BYTES == 64 * 1024 * 1024);

#[cfg(test)]
mod p0_4_p1_1_hotswap_tests {
    use super::*;
    use crate::nsto_subtype_edges::parse_canonical_refined_type;
    use noble_verify_core::store_linked::{
        build_nsto_bytes, compute_nsto_artifact_blake3, NstoDepRecord, NstoEntrySpec,
    };
    use noble_verify_core::vcgen_refine_pipeline::refinements::RefinePrimType;

    fn tag(s: &str) -> [u8; 32] {
        *blake3::hash(s.as_bytes()).as_bytes()
    }

    fn mk_unit(
        name: &str,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        deps: &[([u8; 32], [u8; 32])],
        body: Vec<u8>,
        stack: u32,
        insn: u64,
        callee_contract: Option<RefinementCalleeContract>,
    ) -> NstoModuleUnit {
        let dep_recs: Vec<NstoDepRecord> = deps
            .iter()
            .map(|&(a, b)| NstoDepRecord {
                dep_artifact_blake3: a,
                dep_abi_id: b,
            })
            .collect();
        let nsto_bytes = build_nsto_bytes(
            NstoIsa::X86_64Baseline,
            &dep_recs,
            &[NstoEntrySpec {
                contract_id,
                body,
                stack_bound_bytes: stack,
                cap_mask: 0x03,
            }],
        )
        .expect("build nsto");
        NstoModuleUnit {
            module_name: String::from(name),
            spec_id,
            contract_id,
            abi_id,
            local_insn_bound: insn,
            nsto_bytes,
            callee_contract,
        }
    }

    #[test]
    fn neg_p0_4_transitive_inclusive_bound_widening_rejected() {
        let heavy = mk_unit(
            "heavy",
            tag("spec:heavy"),
            tag("cid:heavy"),
            tag("abi:heavy"),
            &[],
            vec![0x90, 0xC3],
            1000,
            500,
            None,
        );
        let heavy_b3 = compute_nsto_artifact_blake3(&heavy.nsto_bytes);

        let leaf_spec = tag("spec:leaf");
        let leaf_cid = tag("cid:leaf");
        let leaf_abi = tag("abi:leaf");
        let leaf = mk_unit(
            "leaf",
            leaf_spec,
            leaf_cid,
            leaf_abi,
            &[],
            vec![0xC3],
            128,
            50,
            None,
        );
        let leaf_b3 = compute_nsto_artifact_blake3(&leaf.nsto_bytes);

        let caller = mk_unit(
            "caller",
            tag("spec:caller"),
            tag("cid:caller"),
            tag("abi:caller"),
            &[(leaf_b3, leaf_abi)],
            vec![0x90, 0x90, 0xC3],
            64,
            20,
            None,
        );

        let policy = NstoDagLinkPolicy {
            expected_isa: Some(NstoIsa::X86_64Baseline),
            base_addr_start: 0x6000_0000,
            budget: NstoResourceBudget {
                max_inclusive_stack_bytes: 8192,
                max_inclusive_insn_bound: 8192,
            },
        };
        let mut dag = link_nsto_dag(&[heavy, leaf, caller], &policy).expect("link dag");
        let leaf_slot = dag.slot_by_name("leaf").expect("leaf").dep_slot_index();
        let digest_before = *dag.dag_digest_blake3();

        // Exploit: swap 128B leaf -> 64B local stack + 1000B admitted dep (= 1064B inclusive > 128B)!
        let widened_leaf = mk_unit(
            "leaf",
            leaf_spec,
            leaf_cid,
            leaf_abi,
            &[(heavy_b3, tag("abi:heavy"))],
            vec![0x48, 0x31, 0xC0, 0xC3],
            64,
            10,
            None,
        );
        let err = dag
            .hot_swap_tighter_callee(leaf_slot, &widened_leaf)
            .expect_err("transitive inclusive stack widening (1064B > 128B) MUST fail closed");
        assert_eq!(err.code, E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED);
        assert_eq!(*dag.dag_digest_blake3(), digest_before);
    }

    #[test]
    fn neg_p0_4_two_step_callee_contract_poisoning_rejected_and_generations_preserved() {
        let in_v1 = parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("in1");
        let out_v1 = parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("out1");
        let c_v1 = RefinementCalleeContract {
            param_types: vec![in_v1.clone()],
            return_type: out_v1.clone(),
            max_stack_bytes: 128,
            max_insn_bound: 100,
        };
        let cid_v1 = c_v1.canonical_contract_id().expect("cid1");
        let spec_a = tag("spec:a");
        let abi_a = tag("abi:a:v1");
        let mod_a = mk_unit(
            "mod_a",
            spec_a,
            cid_v1,
            abi_a,
            &[],
            vec![0xC3],
            128,
            100,
            Some(c_v1.clone()),
        );

        let spec_b = tag("spec:b");
        let cid_b = tag("cid:b");
        let abi_b = tag("abi:b");
        let mod_b = mk_unit(
            "mod_b",
            spec_b,
            cid_b,
            abi_b,
            &[],
            vec![0x90, 0xC3],
            64,
            50,
            None,
        );

        let policy = NstoDagLinkPolicy {
            expected_isa: Some(NstoIsa::X86_64Baseline),
            base_addr_start: 0x7000_0000,
            budget: NstoResourceBudget {
                max_inclusive_stack_bytes: 4096,
                max_inclusive_insn_bound: 4096,
            },
        };
        let mut dag = link_nsto_dag(&[mod_a, mod_b], &policy).expect("link");
        let slot_a = dag.slot_by_name("mod_a").expect("a").dep_slot_index();
        let slot_b = dag.slot_by_name("mod_b").expect("b").dep_slot_index();

        // Advance mod_b to generation 2 via regular hot-swap.
        let mod_b_v2 = mk_unit(
            "mod_b",
            spec_b,
            cid_b,
            abi_b,
            &[],
            vec![0x90, 0x90, 0xC3],
            32,
            25,
            None,
        );
        let r_b = dag
            .hot_swap_tighter_callee(slot_b, &mod_b_v2)
            .expect("swap b gen 1 -> 2");
        assert_eq!(r_b.new_generation(), 2);
        assert_eq!(dag.base_table().slot(slot_b).expect("slot b").generation(), 2);

        // Exploit: 2-step callee_contract poisoning via hot_swap_tighter_callee!
        let weak_contract = RefinementCalleeContract {
            param_types: vec![in_v1.clone()],
            return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 999999")
                .expect("weak"),
            max_stack_bytes: 128,
            max_insn_bound: 100,
        };
        let poison_a = mk_unit(
            "mod_a",
            spec_a,
            cid_v1,
            abi_a,
            &[],
            vec![0x90, 0xC3],
            96,
            80,
            Some(weak_contract),
        );
        let err_poison = dag
            .hot_swap_tighter_callee(slot_a, &poison_a)
            .expect_err("unverified callee_contract overwrite MUST be rejected fail-closed");
        assert_eq!(err_poison.code, E_NSTO_CALLEE_CONTRACT_OVERWRITE_FORBIDDEN);

        // Positive P1-1: Valid subtype hot-swap on mod_a MUST advance slot_a gen 1 -> 2
        // AND preserve slot_b's ArtifactBaseTableCore generation == 2 (NOT reset to 1)!
        let in_v2 = parse_canonical_refined_type(RefinePrimType::U64, "self <= 2048").expect("in2");
        let out_v2 = parse_canonical_refined_type(RefinePrimType::U64, "self <= 2048").expect("out2");
        let c_v2 = RefinementCalleeContract {
            param_types: vec![in_v2.clone()],
            return_type: out_v2.clone(),
            max_stack_bytes: 64,
            max_insn_bound: 60,
        };
        let cid_v2 = c_v2.canonical_contract_id().expect("cid2");
        let mut catalog = NstoSubtypeEdgeCatalog::new();
        catalog.prove_and_insert_edge(&in_v1, &in_v2).expect("in edge");
        catalog.prove_and_insert_edge(&out_v2, &out_v1).expect("out edge");

        let mod_a_v2 = mk_unit(
            "mod_a",
            spec_a,
            cid_v2,
            tag("abi:a:v2"),
            &[],
            vec![0x48, 0x89, 0xF8, 0xC3],
            64,
            60,
            Some(c_v2),
        );
        let r_sub = dag
            .hot_swap_with_refinement_subtyping(slot_a, &mod_a_v2, &catalog)
            .expect("valid subtype swap");
        assert_eq!(r_sub.new_generation(), 2);
        assert_eq!(
            dag.base_table().slot(slot_a).expect("slot a").generation(),
            2,
            "swapped slot generation in ArtifactBaseTableCore must advance to 2"
        );
        assert_eq!(
            dag.base_table().slot(slot_b).expect("slot b").generation(),
            2,
            "sibling slot generation in ArtifactBaseTableCore MUST be preserved (NOT reset to 1)"
        );
    }

    #[test]
    fn compositional_dag_peak_stack_bytes_computes_exact_critical_path_and_rejects_cycles_and_overflow() {
        // Diamond DAG: root(128) -> {left(192), right(512)} -> leaf(256)
        // Exact max root-to-leaf path sum: 128 + 512 + 256 = 896 (NOT 128 + 192 + 512 + 256!)
        let diamond = vec![
            NstoDagStackNode {
                module_name: String::from("leaf"),
                local_peak_stack_bytes: 256,
                callee_indices: vec![],
            },
            NstoDagStackNode {
                module_name: String::from("left"),
                local_peak_stack_bytes: 192,
                callee_indices: vec![0],
            },
            NstoDagStackNode {
                module_name: String::from("right"),
                local_peak_stack_bytes: 512,
                callee_indices: vec![0],
            },
            NstoDagStackNode {
                module_name: String::from("root"),
                local_peak_stack_bytes: 128,
                callee_indices: vec![1, 2],
            },
        ];

        let composed = compose_dag_peak_stack_bytes(&diamond, 1024).expect("diamond stack fits 1024B");
        assert_eq!(composed.dag_peak_stack_bytes(), 896);
        assert_eq!(composed.abi_max_stack_bytes(), 1024);
        assert_eq!(
            composed.per_node_inclusive_stack_bytes(),
            &[256, 448, 768, 896]
        );
        assert_eq!(composed.critical_path_node_indices(), &[3, 2, 0]);

        // Exact boundary fit (896 <= 896) succeeds; 895 fails closed with E_NSTO_STACK_EXCEEDS_ABI_LIMIT!
        assert_eq!(
            compose_dag_peak_stack_bytes(&diamond, 896)
                .expect("exact boundary fits")
                .dag_peak_stack_bytes(),
            896
        );
        let err_abi_limit = compose_dag_peak_stack_bytes(&diamond, 895)
            .expect_err("composed stack 896B > 895B abi limit must fail closed");
        assert_eq!(err_abi_limit.code, E_NSTO_STACK_EXCEEDS_ABI_LIMIT);

        // Arithmetic u64::MAX overflow in checked_add -> E_NSTO_STACK_BOUND_OVERFLOW
        let overflow_dag = vec![
            NstoDagStackNode {
                module_name: String::from("leaf"),
                local_peak_stack_bytes: u64::MAX - 16,
                callee_indices: vec![],
            },
            NstoDagStackNode {
                module_name: String::from("caller"),
                local_peak_stack_bytes: 64,
                callee_indices: vec![0],
            },
        ];
        let err_overflow = compose_dag_peak_stack_bytes(&overflow_dag, u64::MAX)
            .expect_err("u64 stack addition overflow must fail closed");
        assert_eq!(err_overflow.code, E_NSTO_STACK_BOUND_OVERFLOW);

        // Self-loop cycle (0 -> 0) -> E_NSTO_CYCLE_DETECTED
        let self_cycle = vec![NstoDagStackNode {
            module_name: String::from("rec"),
            local_peak_stack_bytes: 64,
            callee_indices: vec![0],
        }];
        assert_eq!(
            compose_dag_peak_stack_bytes(&self_cycle, 4096)
                .unwrap_err()
                .code,
            E_NSTO_CYCLE_DETECTED
        );

        // 3-node mutual recursion cycle (0 -> 1 -> 2 -> 0) -> E_NSTO_CYCLE_DETECTED
        let three_cycle = vec![
            NstoDagStackNode {
                module_name: String::from("a"),
                local_peak_stack_bytes: 32,
                callee_indices: vec![1],
            },
            NstoDagStackNode {
                module_name: String::from("b"),
                local_peak_stack_bytes: 32,
                callee_indices: vec![2],
            },
            NstoDagStackNode {
                module_name: String::from("c"),
                local_peak_stack_bytes: 32,
                callee_indices: vec![0],
            },
        ];
        assert_eq!(
            compose_dag_peak_stack_bytes(&three_cycle, 4096)
                .unwrap_err()
                .code,
            E_NSTO_CYCLE_DETECTED
        );

        // Out-of-bounds callee -> E_NSTO_MISSING_DEPENDENCY; empty DAG -> E_NSTO_EMPTY_DAG
        let oob = vec![NstoDagStackNode {
            module_name: String::from("dangling"),
            local_peak_stack_bytes: 32,
            callee_indices: vec![99],
        }];
        assert_eq!(
            compose_dag_peak_stack_bytes(&oob, 4096).unwrap_err().code,
            E_NSTO_MISSING_DEPENDENCY
        );
        assert_eq!(
            compose_dag_peak_stack_bytes(&[], 4096).unwrap_err().code,
            E_NSTO_EMPTY_DAG
        );
    }

    #[test]
    fn compositional_dag_ct_policy_enforces_non_widening_and_rejects_downgrades() {
        // Positive: Public/NonConstantTime caller -> CT(ControlAndAddress) -> CT(FullMicroarchFence)
        let safe_chain = vec![
            NstoDagCtNode {
                module_name: String::from("aead_leaf_fenced"),
                ct_policy: NstoCtPolicy::ConstantTimeFullMicroarchFence,
                callee_indices: vec![],
            },
            NstoDagCtNode {
                module_name: String::from("crypto_mid_ct"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![0],
            },
            NstoDagCtNode {
                module_name: String::from("public_handler"),
                ct_policy: NstoCtPolicy::NonConstantTime,
                callee_indices: vec![1],
            },
        ];
        let ok = compose_dag_ct_policy(&safe_chain)
            .expect("strengthening CT chain must be admitted");
        assert_eq!(ok.checked_edge_count(), 2);
        assert_eq!(
            ok.strictest_dag_ct_policy(),
            NstoCtPolicy::ConstantTimeFullMicroarchFence
        );
        assert_eq!(ok.weakest_dag_ct_policy(), NstoCtPolicy::NonConstantTime);
        assert_eq!(
            ok.per_node_effective_ct_policy(),
            &[
                NstoCtPolicy::ConstantTimeFullMicroarchFence,
                NstoCtPolicy::ConstantTimeControlAndAddress,
                NstoCtPolicy::NonConstantTime,
            ]
        );

        // Negative #1: Direct CT caller -> NonConstantTime callee downgrade -> E_NSTO_CT_POLICY_DOWNGRADE
        let direct_downgrade = vec![
            NstoDagCtNode {
                module_name: String::from("leaky_helper"),
                ct_policy: NstoCtPolicy::NonConstantTime,
                callee_indices: vec![],
            },
            NstoDagCtNode {
                module_name: String::from("secret_signer"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![0],
            },
        ];
        let err_direct = compose_dag_ct_policy(&direct_downgrade)
            .expect_err("CT caller linking NonCT callee MUST fail closed");
        assert_eq!(err_direct.code, E_NSTO_CT_POLICY_DOWNGRADE);

        // Negative #2: FullMicroarchFence caller -> unfenced ControlAndAddress callee -> E_NSTO_CT_POLICY_DOWNGRADE
        let fence_downgrade = vec![
            NstoDagCtNode {
                module_name: String::from("unfenced_ct"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![],
            },
            NstoDagCtNode {
                module_name: String::from("fenced_ct_caller"),
                ct_policy: NstoCtPolicy::ConstantTimeFullMicroarchFence,
                callee_indices: vec![0],
            },
        ];
        assert_eq!(
            compose_dag_ct_policy(&fence_downgrade).unwrap_err().code,
            E_NSTO_CT_POLICY_DOWNGRADE
        );

        // Negative #3: Diamond branch downgrade (CT root -> {CT left, NonCT right}) -> E_NSTO_CT_POLICY_DOWNGRADE
        let diamond_downgrade = vec![
            NstoDagCtNode {
                module_name: String::from("ct_left"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![],
            },
            NstoDagCtNode {
                module_name: String::from("non_ct_right"),
                ct_policy: NstoCtPolicy::NonConstantTime,
                callee_indices: vec![],
            },
            NstoDagCtNode {
                module_name: String::from("ct_root"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![0, 1],
            },
        ];
        assert_eq!(
            compose_dag_ct_policy(&diamond_downgrade).unwrap_err().code,
            E_NSTO_CT_POLICY_DOWNGRADE
        );

        // Negative #4: Cycle in CT call DAG -> E_NSTO_CYCLE_DETECTED
        let ct_cycle = vec![
            NstoDagCtNode {
                module_name: String::from("a"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![1],
            },
            NstoDagCtNode {
                module_name: String::from("b"),
                ct_policy: NstoCtPolicy::ConstantTimeControlAndAddress,
                callee_indices: vec![0],
            },
        ];
        assert_eq!(
            compose_dag_ct_policy(&ct_cycle).unwrap_err().code,
            E_NSTO_CYCLE_DETECTED
        );
    }

    #[test]
    fn linked_nsto_dag_end_to_end_stack_and_ct_composition() {
        let leaf_abi = tag("abi:ct:leaf");
        let leaf = mk_unit(
            "ct_leaf",
            tag("spec:ct:leaf"),
            tag("cid:ct:leaf"),
            leaf_abi,
            &[],
            vec![0xC3],
            192,
            40,
            None,
        );
        let leaf_b3 = compute_nsto_artifact_blake3(&leaf.nsto_bytes);

        let mid_abi = tag("abi:ct:mid");
        let mid = mk_unit(
            "ct_mid",
            tag("spec:ct:mid"),
            tag("cid:ct:mid"),
            mid_abi,
            &[(leaf_b3, leaf_abi)],
            vec![0x90, 0xC3],
            128,
            30,
            None,
        );
        let mid_b3 = compute_nsto_artifact_blake3(&mid.nsto_bytes);

        let root = mk_unit(
            "ct_root",
            tag("spec:ct:root"),
            tag("cid:ct:root"),
            tag("abi:ct:root"),
            &[(mid_b3, mid_abi)],
            vec![0x90, 0x90, 0xC3],
            64,
            20,
            None,
        );

        let policy = NstoDagLinkPolicy {
            expected_isa: Some(NstoIsa::X86_64Baseline),
            base_addr_start: 0x8000_0000,
            budget: NstoResourceBudget {
                max_inclusive_stack_bytes: 1024,
                max_inclusive_insn_bound: 1024,
            },
        };
        let dag = link_nsto_dag(&[leaf, mid, root], &policy).expect("link 3-tier DAG");

        // Stack composition directly over LinkedNstoDag: 64 + 128 + 192 = 384B
        let stack_cert = dag
            .compose_dag_peak_stack_bytes(512)
            .expect("384B fits 512B ABI limit");
        assert_eq!(stack_cert.dag_peak_stack_bytes(), 384);
        assert_eq!(
            dag.compose_dag_peak_stack_bytes(383).unwrap_err().code,
            E_NSTO_STACK_EXCEEDS_ABI_LIMIT
        );

        // CT composition directly over LinkedNstoDag (positive)
        let mut good_policies = BTreeMap::new();
        good_policies.insert("ct_root", NstoCtPolicy::ConstantTimeControlAndAddress);
        good_policies.insert("ct_mid", NstoCtPolicy::ConstantTimeControlAndAddress);
        good_policies.insert("ct_leaf", NstoCtPolicy::ConstantTimeFullMicroarchFence);
        let ct_cert = dag
            .compose_dag_ct_policy_by_name(&good_policies)
            .expect("non-widening CT DAG succeeds");
        assert_eq!(ct_cert.checked_edge_count(), 2);

        // CT composition over LinkedNstoDag: CT caller -> NonCT leaf MUST fail closed!
        let mut bad_policies = BTreeMap::new();
        bad_policies.insert("ct_root", NstoCtPolicy::ConstantTimeControlAndAddress);
        bad_policies.insert("ct_mid", NstoCtPolicy::ConstantTimeControlAndAddress);
        bad_policies.insert("ct_leaf", NstoCtPolicy::NonConstantTime);
        assert_eq!(
            dag.compose_dag_ct_policy_by_name(&bad_policies)
                .unwrap_err()
                .code,
            E_NSTO_CT_POLICY_DOWNGRADE
        );

        // Missing policy declaration fails closed (zero silent default!)
        let mut incomplete = BTreeMap::new();
        incomplete.insert("ct_root", NstoCtPolicy::ConstantTimeControlAndAddress);
        assert_eq!(
            dag.compose_dag_ct_policy_by_name(&incomplete)
                .unwrap_err()
                .code,
            E_NSTO_CT_POLICY_MISSING
        );
    }
}
