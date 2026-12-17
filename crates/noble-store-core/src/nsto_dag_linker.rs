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
}
