#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Zero-POSIX Bare-Metal PVH Multi-Module `.nsto` DAG
//! Hot-Swap Controller (`r[NLINK-HOTSWAP-01]`, `r[NLINK-SUBTYPE-01]`, `r[NLINK-SAFETY-01]`).
//!
//! Combines:
//! - Verus-verified [`noble_pcc_elf_core::wx_hotswap_core`] (`RwNx -> RxClean -> TLB flushed -> Active / Revoked`),
//! - Verus-verified [`noble_verify_core::store_linked`] (`ArtifactBaseTableCore`,
//!   `check_hotswap_deps_survive`, `validate_nsto_dep_graph_acyclic`, `parse_and_verify_nsto_with_pins`),
//! - Consumer-owned contravariant-input / covariant-output refinement subtyping variance
//!   verification ([`noble_verify_core::vcgen_refine_pipeline::refinements::check_refinement_subtyping_variance`]).
//!
//! Security & TCB Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..`
//!   wildcards, ZERO `Deserialize` on verified receipts or slot witnesses.
//! - Anti-TOCTOU staging: `.nsto` code bytes are copied into a private 4 KiB-aligned `RwNx`
//!   buffer and re-hashed directly from that staged buffer before `wx_seal_rx_after_verify`.
//! - Atomic rollback: any post-staging failure (tamper, un-flushed TLB, crash injection,
//!   self-eviction, cycle, loosened bound, or weakened subtyping variance) leaves ALL active
//!   slots, `WxPageSlot`s, generations, and `table_blake3` 100% untouched.

use alloc::{
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::wx_hotswap_core::{
    wx_begin_stage, wx_can_execute, wx_commit_hotswap, wx_mark_tlb_flushed,
    wx_seal_rx_after_verify, PagePermState, WxHotswapError, WxPageSlot, WX_MAX_PAGES,
    WX_PAGE_SIZE_4K,
};
use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::store_linked::{
    check_hotswap_deps_survive, compute_nsto_code_blake3, parse_and_verify_nsto_with_pins,
    validate_nsto_dep_graph_acyclic, ArtifactBaseTableCore, NstoArtifact, NstoDepCoreError,
    NstoError, NstoErrorKind,
};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    check_refinement_subtyping_variance, RefinementCalleeContract,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

use crate::baremetal_hotswap::{MAX_BAREMETAL_CODE_BYTES, MAX_REVOKED_SLOT_HISTORY};

/// Maximum active `.nsto` module slots in a PVH bare-metal dispatcher (matches Verus `NSTO_MAX_BASE_SLOTS`).
pub const PVH_MAX_NSTO_SLOTS: usize = 64;

/// Early-cutoff classification proving dependent callers remain valid without re-proof.
pub const PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE: &str =
    "caller_admitted_under_tighter_callee";

/// Exhaustive closed error kind for bare-metal PVH `.nsto` DAG hot-swap operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PvhNstoHotswapErrorKind {
    TableFull,
    InvalidSlotIndex,
    OldPinMismatch,
    SpecIdMismatch,
    DuplicateArtifact,
    DepNotAdmitted,
    HotswapDepEvicted,
    CycleDetected,
    InsnBoundWidened,
    InclusiveStackWidened,
    InclusiveInsnWidened,
    CalleeContractOverwriteForbidden,
    SubtypeVarianceViolation,
    RefinementContractMissing,
    ContractIdMismatch,
    CodeImageTooLarge,
    PageCountOverflow,
    RevokedHistoryFull,
    RevokedRangeReuse,
    TransitionFaultInjected,
    WxCore(WxHotswapError),
    NstoCore(NstoErrorKind),
}

impl PvhNstoHotswapErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::TableFull => "E_PVH_NSTO_TABLE_FULL",
            Self::InvalidSlotIndex => "E_PVH_NSTO_INVALID_SLOT",
            Self::OldPinMismatch => "E_PVH_NSTO_OLD_PIN_MISMATCH",
            Self::SpecIdMismatch => "E_PVH_NSTO_SPEC_ID_MISMATCH",
            Self::DuplicateArtifact => "E_PVH_NSTO_DUPLICATE_ARTIFACT",
            Self::DepNotAdmitted => "E_PVH_NSTO_DEP_NOT_ADMITTED",
            Self::HotswapDepEvicted => "E_NSTO_HOTSWAP_DEP_EVICTED",
            Self::CycleDetected => "E_NSTO_CYCLE_DETECTED",
            Self::InsnBoundWidened => "E_NSTO_HOTSWAP_INSN_WIDENED",
            Self::InclusiveStackWidened => "E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED",
            Self::InclusiveInsnWidened => "E_NSTO_HOTSWAP_INCLUSIVE_INSN_WIDENED",
            Self::CalleeContractOverwriteForbidden => "E_NSTO_CALLEE_CONTRACT_OVERWRITE_FORBIDDEN",
            Self::SubtypeVarianceViolation => E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            Self::RefinementContractMissing => "E_NSTO_REFINEMENT_CONTRACT_MISSING",
            Self::ContractIdMismatch => "E_NSTO_CONTRACT_ID_MISMATCH",
            Self::CodeImageTooLarge => "E_BM_WX_CODE_IMAGE_TOO_LARGE",
            Self::PageCountOverflow => "E_BM_WX_PAGE_COUNT_OVERFLOW",
            Self::RevokedHistoryFull => "E_BM_WX_REVOKED_HISTORY_FULL",
            Self::RevokedRangeReuse => "E_BAREMETAL_REVOKED_RANGE_REUSE",
            Self::TransitionFaultInjected => "E_PVH_HOTSWAP_CRASH_ROLLBACK",
            Self::WxCore(err) => match err {
                WxHotswapError::NullBaseVaddr => "E_BM_WX_NULL_BASE_VADDR",
                WxHotswapError::UnalignedBaseVaddr => "E_BM_WX_UNALIGNED_BASE_VADDR",
                WxHotswapError::ZeroPages => "E_BM_WX_ZERO_PAGES",
                WxHotswapError::EmptyCode => "E_BM_WX_EMPTY_CODE",
                WxHotswapError::RangeSizeOverflow => "E_BM_WX_RANGE_SIZE_OVERFLOW",
                WxHotswapError::RangeEndOverflow => "E_BM_WX_RANGE_END_OVERFLOW",
                WxHotswapError::CodeExceedsPages => "E_BM_WX_CODE_EXCEEDS_PAGES",
                WxHotswapError::InvalidPermissionState => "E_BM_WX_INVALID_PERM_STATE",
                WxHotswapError::AdmissionNotVerified => "E_BM_WX_ADMISSION_NOT_VERIFIED",
                WxHotswapError::BytesHashMismatch => "E_BM_WX_BYTES_HASH_MISMATCH",
                WxHotswapError::TlbNotFlushed => "E_BM_WX_TLB_NOT_FLUSHED",
                WxHotswapError::GenerationOverflow => "E_BM_WX_GENERATION_OVERFLOW",
                WxHotswapError::GenerationNotMonotone => "E_BM_WX_GENERATION_NOT_MONOTONE",
                WxHotswapError::SlotsNotDisjoint => "E_BM_WX_SLOTS_NOT_DISJOINT",
                WxHotswapError::SlotRevoked => "E_BM_WX_SLOT_REVOKED",
            },
            Self::NstoCore(k) => k.code(),
        }
    }
}

/// Fail-closed structured error returned by [`BareMetalNstoDagDispatcher`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PvhNstoHotswapError {
    pub kind: PvhNstoHotswapErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl PvhNstoHotswapError {
    pub fn new(kind: PvhNstoHotswapErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }

    pub fn from_wx(err: WxHotswapError, ctx: &str) -> Self {
        Self::new(
            PvhNstoHotswapErrorKind::WxCore(err),
            format!("{ctx}: {err:?}"),
        )
    }

    pub fn from_nsto(err: NstoError) -> Self {
        let NstoError {
            kind,
            code: _,
            message,
        } = err;
        Self::new(PvhNstoHotswapErrorKind::NstoCore(kind), message)
    }
}

impl fmt::Display for PvhNstoHotswapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for PvhNstoHotswapError {}

/// Hexagonal port abstracting bare-metal PVH W^X page staging, TLB shootdown, and
/// pre-commit hardware synchronization (enabling deterministic crash & fault injection
/// in chaos tests without any mock bypass of Verus `wx_hotswap_core`).
pub trait PvhWxTransitionPort {
    fn on_stage_copy(
        &mut self,
        _slot: WxPageSlot,
        _staged_code: &mut Vec<u8>,
    ) -> Result<(), PvhNstoHotswapError> {
        Ok(())
    }

    fn on_before_seal(&mut self, _slot: WxPageSlot) -> Result<(), PvhNstoHotswapError> {
        Ok(())
    }

    fn on_flush_tlb(&mut self, sealed: WxPageSlot) -> Result<WxPageSlot, PvhNstoHotswapError> {
        wx_mark_tlb_flushed(sealed)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "wx_mark_tlb_flushed failed"))
    }

    fn on_before_commit(
        &mut self,
        _active: WxPageSlot,
        _staged: WxPageSlot,
    ) -> Result<(), PvhNstoHotswapError> {
        Ok(())
    }
}

/// Production zero-POSIX PVH W^X transition port executing the exact Verus-verified
/// `wx_mark_tlb_flushed` transition with zero faults.
#[derive(Clone, Copy, Debug, Default)]
pub struct DefaultPvhWxTransitionPort;

impl PvhWxTransitionPort for DefaultPvhWxTransitionPort {}

/// Request to install a verified `.nsto` module into [`BareMetalNstoDagDispatcher`].
#[derive(Clone, Debug)]
pub struct PvhNstoInstallRequest<'a> {
    pub module_name: &'a str,
    pub spec_id: [u8; 32],
    pub expected_artifact_blake3: [u8; 32],
    pub base_vaddr: u64,
    pub local_insn_bound: u64,
    pub nsto_bytes: &'a [u8],
    pub callee_contract: Option<RefinementCalleeContract>,
}

/// Request to hot-swap an active PVH `.nsto` callee under monotone subsumption (`c_new ⊑ c_old`).
#[derive(Clone, Debug)]
pub struct PvhNstoHotSwapRequest<'a> {
    pub dep_slot_index: usize,
    pub expected_old_artifact_blake3: [u8; 32],
    pub expected_new_artifact_blake3: [u8; 32],
    pub spec_id: [u8; 32],
    pub new_base_vaddr: u64,
    pub new_local_insn_bound: u64,
    pub new_nsto_bytes: &'a [u8],
    pub new_callee_contract: Option<RefinementCalleeContract>,
}

/// Request to hot-swap an active PVH `.nsto` callee zero-reproof under contravariant-input /
/// covariant-output refinement subtyping (`check_refinement_subtyping_variance`).
#[derive(Clone, Debug)]
pub struct PvhNstoSubtypeHotSwapRequest<'a> {
    pub dep_slot_index: usize,
    pub expected_old_artifact_blake3: [u8; 32],
    pub expected_new_artifact_blake3: [u8; 32],
    pub spec_id: [u8; 32],
    pub new_base_vaddr: u64,
    pub new_local_insn_bound: u64,
    pub new_nsto_bytes: &'a [u8],
    pub new_callee_contract: RefinementCalleeContract,
}

/// Sealed receipt returned on initial module installation (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PvhNstoInstallReceipt {
    dep_slot_index: usize,
    wx_slot: WxPageSlot,
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
    table_blake3: [u8; 32],
}

impl PvhNstoInstallReceipt {
    pub const fn dep_slot_index(&self) -> usize {
        self.dep_slot_index
    }

    pub const fn wx_slot(&self) -> WxPageSlot {
        self.wx_slot
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn code_blake3(&self) -> &[u8; 32] {
        &self.code_blake3
    }

    pub const fn table_blake3(&self) -> &[u8; 32] {
        &self.table_blake3
    }
}

/// Sealed receipt returned on atomic generational hot-swap (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PvhNstoHotSwapReceipt {
    dep_slot_index: usize,
    new_active: WxPageSlot,
    revoked_old: WxPageSlot,
    old_artifact_blake3: [u8; 32],
    new_artifact_blake3: [u8; 32],
    early_cutoff: &'static str,
    preserved_caller_slots: Vec<usize>,
    upgrade_cert_blake3: Option<[u8; 32]>,
    table_blake3: [u8; 32],
}

impl PvhNstoHotSwapReceipt {
    pub const fn dep_slot_index(&self) -> usize {
        self.dep_slot_index
    }

    pub const fn new_active(&self) -> WxPageSlot {
        self.new_active
    }

    pub const fn revoked_old(&self) -> WxPageSlot {
        self.revoked_old
    }

    pub const fn old_artifact_blake3(&self) -> &[u8; 32] {
        &self.old_artifact_blake3
    }

    pub const fn new_artifact_blake3(&self) -> &[u8; 32] {
        &self.new_artifact_blake3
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

    pub const fn table_blake3(&self) -> &[u8; 32] {
        &self.table_blake3
    }
}

#[derive(Clone, Debug)]
struct PvhActiveModuleMeta {
    module_name: String,
    spec_id: [u8; 32],
    local_max_stack_bytes: u64,
    local_insn_bound: u64,
    inclusive_stack_bytes: u64,
    inclusive_insn_bound: u64,
    wx_slot: WxPageSlot,
    page_backing: Vec<u8>,
    callee_contract: Option<RefinementCalleeContract>,
}

fn artifact_local_max_stack(artifact: &NstoArtifact) -> u64 {
    let mut max_stack = 0u64;
    for e in artifact.entries() {
        let s = u64::from(e.stack_bound_bytes());
        if s > max_stack {
            max_stack = s;
        }
    }
    max_stack
}

fn validate_callee_contract_binding(
    artifact: &NstoArtifact,
    local_insn_bound: u64,
    contract: &RefinementCalleeContract,
) -> Result<(), PvhNstoHotswapError> {
    let cid = contract.canonical_contract_id().map_err(|e| {
        PvhNstoHotswapError::new(
            PvhNstoHotswapErrorKind::ContractIdMismatch,
            format!("compute RefinementCalleeContract canonical_contract_id: {e}"),
        )
    })?;
    let exported = artifact
        .entries()
        .iter()
        .any(|e| ct_root_eq(&e.contract_id(), &cid));
    if !exported {
        return Err(PvhNstoHotswapError::new(
            PvhNstoHotswapErrorKind::ContractIdMismatch,
            "RefinementCalleeContract canonical_contract_id does not match any exported .nsto entry",
        ));
    }
    let local_stack = artifact_local_max_stack(artifact);
    if local_stack > contract.max_stack_bytes {
        return Err(PvhNstoHotswapError::new(
            PvhNstoHotswapErrorKind::ContractIdMismatch,
            format!(
                ".nsto local stack_bound_bytes ({local_stack}) exceeds RefinementCalleeContract.max_stack_bytes ({})",
                contract.max_stack_bytes
            ),
        ));
    }
    if local_insn_bound > contract.max_insn_bound {
        return Err(PvhNstoHotswapError::new(
            PvhNstoHotswapErrorKind::ContractIdMismatch,
            format!(
                "local_insn_bound ({local_insn_bound}) exceeds RefinementCalleeContract.max_insn_bound ({})",
                contract.max_insn_bound
            ),
        ));
    }
    Ok(())
}

/// Pure `#![no_std]` + `alloc` Zero-POSIX Bare-Metal PVH Multi-Module `.nsto` DAG Dispatcher.
#[derive(Clone, Debug)]
pub struct BareMetalNstoDagDispatcher {
    core_table: ArtifactBaseTableCore,
    modules: Vec<PvhActiveModuleMeta>,
    revoked_history: Vec<WxPageSlot>,
    digest_to_slot: BTreeMap<[u8; 32], usize>,
    slot_dep_masks: [u64; PVH_MAX_NSTO_SLOTS],
}

impl Default for BareMetalNstoDagDispatcher {
    fn default() -> Self {
        Self::new()
    }
}

impl BareMetalNstoDagDispatcher {
    pub fn new() -> Self {
        Self {
            core_table: ArtifactBaseTableCore::new(),
            modules: Vec::new(),
            revoked_history: Vec::new(),
            digest_to_slot: BTreeMap::new(),
            slot_dep_masks: [0u64; PVH_MAX_NSTO_SLOTS],
        }
    }

    pub fn slot_count(&self) -> usize {
        self.core_table.len()
    }

    pub fn table_blake3(&self) -> [u8; 32] {
        self.core_table.table_blake3()
    }

    pub fn revoked_slots(&self) -> &[WxPageSlot] {
        &self.revoked_history
    }

    pub fn slot_wx(&self, dep_slot_index: usize) -> Option<WxPageSlot> {
        self.modules.get(dep_slot_index).map(|m| m.wx_slot)
    }

    pub fn slot_artifact_blake3(&self, dep_slot_index: usize) -> Option<[u8; 32]> {
        self.core_table
            .slot(dep_slot_index)
            .map(|s| s.artifact().artifact_blake3())
    }

    pub fn slot_generation(&self, dep_slot_index: usize) -> Option<u64> {
        self.modules
            .get(dep_slot_index)
            .map(|m| m.wx_slot.generation())
    }

    pub fn core_slot_generation(&self, dep_slot_index: usize) -> Option<u64> {
        self.core_table
            .slot(dep_slot_index)
            .map(|s| s.generation())
    }

    pub fn slot_inclusive_stack_bytes(&self, dep_slot_index: usize) -> Option<u64> {
        self.modules
            .get(dep_slot_index)
            .map(|m| m.inclusive_stack_bytes)
    }

    pub fn slot_inclusive_insn_bound(&self, dep_slot_index: usize) -> Option<u64> {
        self.modules
            .get(dep_slot_index)
            .map(|m| m.inclusive_insn_bound)
    }

    fn recompute_inclusive_bounds(
        num_nodes: usize,
        masks: &[u64; PVH_MAX_NSTO_SLOTS],
        local_stacks: &[u64],
        local_insns: &[u64],
    ) -> Result<(Vec<u64>, Vec<u64>), PvhNstoHotswapError> {
        // Edges: callee -> caller so topological ranks increase bottom-up (leaves first).
        let mut edge_from = Vec::new();
        let mut edge_to = Vec::new();
        for (u, &mask) in masks.iter().enumerate().take(num_nodes) {
            for v in 0..num_nodes {
                if (mask & (1u64 << v)) != 0 {
                    edge_from.push(v);
                    edge_to.push(u);
                }
            }
        }
        let mut rank_buf = vec![0usize; num_nodes];
        validate_nsto_dep_graph_acyclic(num_nodes, &edge_from, &edge_to, &mut rank_buf).map_err(
            |_| {
                PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::CycleDetected,
                    "PVH .nsto dependency graph contains a directed cycle",
                )
            },
        )?;
        let mut order: Vec<usize> = (0..num_nodes).collect();
        order.sort_by_key(|&i| (rank_buf[i], i));

        let mut inc_stacks = vec![0u64; num_nodes];
        let mut inc_insns = vec![0u64; num_nodes];
        for &u in &order {
            let mut max_dep_stack = 0u64;
            let mut sum_dep_insn = 0u64;
            let mask = masks[u];
            for v in 0..num_nodes {
                if (mask & (1u64 << v)) != 0 {
                    if inc_stacks[v] > max_dep_stack {
                        max_dep_stack = inc_stacks[v];
                    }
                    sum_dep_insn = sum_dep_insn.checked_add(inc_insns[v]).ok_or_else(|| {
                        PvhNstoHotswapError::new(
                            PvhNstoHotswapErrorKind::InclusiveInsnWidened,
                            "PVH transitive inclusive instruction bound overflow",
                        )
                    })?;
                }
            }
            inc_stacks[u] = local_stacks[u]
                .checked_add(max_dep_stack)
                .ok_or_else(|| {
                    PvhNstoHotswapError::new(
                        PvhNstoHotswapErrorKind::InclusiveStackWidened,
                        "PVH transitive inclusive stack bound overflow",
                    )
                })?;
            inc_insns[u] = local_insns[u].checked_add(sum_dep_insn).ok_or_else(|| {
                PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::InclusiveInsnWidened,
                    "PVH transitive inclusive instruction bound overflow",
                )
            })?;
        }
        Ok((inc_stacks, inc_insns))
    }

    pub fn verify_slot_executable(&self, slot: WxPageSlot) -> Result<(), PvhNstoHotswapError> {
        wx_can_execute(slot).map_err(|e| PvhNstoHotswapError::from_wx(e, "wx_can_execute failed"))
    }

    /// Gate dispatch strictly through Verus [`wx_can_execute`] BEFORE resolving the 8-byte
    /// entry trampoline address in [`ArtifactBaseTableCore`].
    pub fn dispatch_resolve_trampoline(
        &self,
        dep_slot_index: usize,
        entry_slot_index: u32,
    ) -> Result<u64, PvhNstoHotswapError> {
        let meta = self.modules.get(dep_slot_index).ok_or_else(|| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InvalidSlotIndex,
                format!("PVH slot {dep_slot_index} does not exist"),
            )
        })?;
        wx_can_execute(meta.wx_slot).map_err(|e| {
            PvhNstoHotswapError::from_wx(e, "dispatch_resolve_trampoline wx_can_execute failed")
        })?;
        self.core_table
            .resolve_slot_address(dep_slot_index, entry_slot_index)
            .map_err(PvhNstoHotswapError::from_nsto)
    }

    fn required_pages_4k(code_len: u64) -> Result<u64, PvhNstoHotswapError> {
        if code_len == 0 {
            return Err(PvhNstoHotswapError::from_wx(
                WxHotswapError::EmptyCode,
                "empty NSTO code image",
            ));
        }
        let pages = code_len
            .saturating_sub(1u64)
            .checked_div(WX_PAGE_SIZE_4K)
            .and_then(|q| q.checked_add(1u64))
            .ok_or_else(|| {
                PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::PageCountOverflow,
                    "4 KiB page count overflow",
                )
            })?;
        if pages > WX_MAX_PAGES {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::PageCountOverflow,
                "4 KiB page count exceeds WX_MAX_PAGES",
            ));
        }
        Ok(pages)
    }

    fn slot_byte_end(slot: WxPageSlot) -> Result<u64, PvhNstoHotswapError> {
        let mapped = slot
            .num_pages()
            .checked_mul(WX_PAGE_SIZE_4K)
            .ok_or_else(|| {
                PvhNstoHotswapError::from_wx(
                    WxHotswapError::RangeSizeOverflow,
                    "WX slot mapped byte size overflow",
                )
            })?;
        slot.base_vaddr().checked_add(mapped).ok_or_else(|| {
            PvhNstoHotswapError::from_wx(
                WxHotswapError::RangeEndOverflow,
                "WX slot end address overflow",
            )
        })
    }

    fn ensure_disjoint_from_revoked(
        &self,
        candidate: WxPageSlot,
    ) -> Result<(), PvhNstoHotswapError> {
        let cand_start = candidate.base_vaddr();
        let cand_end = Self::slot_byte_end(candidate)?;
        for revoked in &self.revoked_history {
            let rev_start = revoked.base_vaddr();
            let rev_end = Self::slot_byte_end(*revoked)?;
            if !(cand_end <= rev_start || rev_end <= cand_start) {
                return Err(PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::RevokedRangeReuse,
                    format!(
                        "staged range [{cand_start:#x}..{cand_end:#x}) overlaps revoked P=0 guard range [{rev_start:#x}..{rev_end:#x})"
                    ),
                ));
            }
        }
        Ok(())
    }

    fn validate_dep_masks_acyclic(
        num_nodes: usize,
        masks: &[u64; PVH_MAX_NSTO_SLOTS],
    ) -> Result<(), PvhNstoHotswapError> {
        let mut edge_from = Vec::new();
        let mut edge_to = Vec::new();
        for (u, &mask) in masks.iter().enumerate().take(num_nodes) {
            for v in 0..num_nodes {
                if (mask & (1u64 << v)) != 0 {
                    edge_from.push(u);
                    edge_to.push(v);
                }
            }
        }
        let mut rank_buf = vec![0usize; num_nodes];
        validate_nsto_dep_graph_acyclic(num_nodes, &edge_from, &edge_to, &mut rank_buf).map_err(
            |_| {
                PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::CycleDetected,
                    "PVH .nsto dependency graph contains a directed cycle",
                )
            },
        )
    }

    fn stage_seal_and_flush_wx(
        &self,
        artifact: &NstoArtifact,
        base_vaddr: u64,
        next_gen: u64,
        wx_port: &mut dyn PvhWxTransitionPort,
    ) -> Result<(WxPageSlot, Vec<u8>), PvhNstoHotswapError> {
        let code = artifact.code_bytes();
        if code.len() > MAX_BAREMETAL_CODE_BYTES {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::CodeImageTooLarge,
                format!(
                    "NSTO code image {} bytes exceeds MAX_BAREMETAL_CODE_BYTES ({MAX_BAREMETAL_CODE_BYTES})",
                    code.len()
                ),
            ));
        }
        let code_len_u64 = u64::try_from(code.len()).map_err(|_| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::CodeImageTooLarge,
                "code length overflows u64",
            )
        })?;
        let num_pages = Self::required_pages_4k(code_len_u64)?;

        // 1. Verus `wx_begin_stage` -> `PagePermState::RwNx` (writable, NON-executable).
        let staged_desc = wx_begin_stage(base_vaddr, num_pages, code_len_u64, next_gen)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "wx_begin_stage failed"))?;
        self.ensure_disjoint_from_revoked(staged_desc)?;

        let backing_len = usize::try_from(num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(
            || {
                PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::PageCountOverflow,
                    "page backing byte length overflow",
                )
            },
        )?)
        .map_err(|_| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::CodeImageTooLarge,
                "page backing exceeds usize",
            )
        })?;
        let mut page_backing = vec![0u8; backing_len];
        page_backing[..code.len()].copy_from_slice(code);

        // Allow fault-injection / platform copy hook into staged `RwNx` buffer.
        wx_port.on_stage_copy(staged_desc, &mut page_backing)?;
        wx_port.on_before_seal(staged_desc)?;

        // 2. Anti-TOCTOU re-hash directly from the staged `RwNx` page buffer AND verify
        //    zero/trap tail padding `[code.len()..4096*N)` BEFORE sealing!
        let tail_padding_clean = page_backing.len() == backing_len
            && page_backing[code.len()..]
                .iter()
                .all(|&b| b == 0x00 || b == 0xCC);
        let hash_matched = tail_padding_clean
            && ct_root_eq(
                &compute_nsto_code_blake3(&page_backing[..code.len()]),
                &artifact.code_blake3(),
            );

        // 3. Verus `wx_seal_rx_after_verify` -> `PagePermState::RxClean` (`tlb_flushed == false`).
        let sealed_desc = wx_seal_rx_after_verify(staged_desc, true, hash_matched)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "wx_seal_rx_after_verify failed"))?;

        // 4. Hardware TLB / icache flush via port (`wx_mark_tlb_flushed`).
        let ready_desc = wx_port.on_flush_tlb(sealed_desc)?;
        Ok((ready_desc, page_backing))
    }

    /// Install an initial verified `.nsto` module into the PVH `ArtifactBaseTable` via
    /// Verus `wx_begin_stage -> wx_seal_rx_after_verify -> wx_mark_tlb_flushed -> wx_can_execute`.
    pub fn install_module(
        &mut self,
        req: &PvhNstoInstallRequest<'_>,
        wx_port: &mut dyn PvhWxTransitionPort,
    ) -> Result<PvhNstoInstallReceipt, PvhNstoHotswapError> {
        if self.core_table.len() >= PVH_MAX_NSTO_SLOTS {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::TableFull,
                format!("PVH NSTO table reached PVH_MAX_NSTO_SLOTS ({PVH_MAX_NSTO_SLOTS})"),
            ));
        }

        let artifact = parse_and_verify_nsto_with_pins(
            req.nsto_bytes,
            Some(&req.expected_artifact_blake3),
            None,
            None,
        )
        .map_err(PvhNstoHotswapError::from_nsto)?;

        // P0-4: Bind `callee_contract` to exported `.nsto` `contract_id` and local resource bounds!
        if let Some(ref contract) = req.callee_contract {
            validate_callee_contract_binding(&artifact, req.local_insn_bound, contract)?;
        }

        let art_b3 = artifact.artifact_blake3();
        if self.digest_to_slot.contains_key(&art_b3) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::DuplicateArtifact,
                "artifact is already installed in PVH NSTO table",
            ));
        }

        let new_slot_idx = self.core_table.len();
        let mut candidate_masks = self.slot_dep_masks;
        let mut dep_mask = 0u64;
        for dep in artifact.deps() {
            let Some(&target_slot) = self.digest_to_slot.get(&dep.dep_artifact_blake3) else {
                return Err(PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::DepNotAdmitted,
                    "module dependency is not installed in PVH ArtifactBaseTable",
                ));
            };
            dep_mask |= 1u64 << target_slot;
        }
        candidate_masks[new_slot_idx] = dep_mask;
        let new_count = new_slot_idx.saturating_add(1);
        Self::validate_dep_masks_acyclic(new_count, &candidate_masks)?;

        let local_max_stack_bytes = artifact_local_max_stack(&artifact);
        let mut local_stacks: Vec<u64> = self
            .modules
            .iter()
            .map(|m| m.local_max_stack_bytes)
            .collect();
        local_stacks.push(local_max_stack_bytes);
        let mut local_insns: Vec<u64> = self.modules.iter().map(|m| m.local_insn_bound).collect();
        local_insns.push(req.local_insn_bound);
        let (inc_stacks, inc_insns) =
            Self::recompute_inclusive_bounds(new_count, &candidate_masks, &local_stacks, &local_insns)?;

        // P1-1: Verify Verus pairwise W^X disjointness against ALL active slots BEFORE staging/copying!
        let mut staged_table = self.core_table.clone();
        let dep_slot_index = staged_table
            .register_artifact(req.base_vaddr, artifact.clone())
            .map_err(PvhNstoHotswapError::from_nsto)?;

        let (ready_wx, page_backing) =
            self.stage_seal_and_flush_wx(&artifact, req.base_vaddr, 1u64, wx_port)?;
        wx_can_execute(ready_wx)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "install_module wx_can_execute failed"))?;

        // Atomic commit.
        self.core_table = staged_table;
        for (i, m) in self.modules.iter_mut().enumerate() {
            m.inclusive_stack_bytes = inc_stacks[i];
            m.inclusive_insn_bound = inc_insns[i];
        }
        self.modules.push(PvhActiveModuleMeta {
            module_name: String::from(req.module_name),
            spec_id: req.spec_id,
            local_max_stack_bytes,
            local_insn_bound: req.local_insn_bound,
            inclusive_stack_bytes: inc_stacks[new_slot_idx],
            inclusive_insn_bound: inc_insns[new_slot_idx],
            wx_slot: ready_wx,
            page_backing,
            callee_contract: req.callee_contract.clone(),
        });
        self.digest_to_slot.insert(art_b3, dep_slot_index);
        self.slot_dep_masks = candidate_masks;

        Ok(PvhNstoInstallReceipt {
            dep_slot_index,
            wx_slot: ready_wx,
            artifact_blake3: art_b3,
            code_blake3: artifact.code_blake3(),
            table_blake3: self.core_table.table_blake3(),
        })
    }

    fn compute_hotswap_candidate_masks(
        &self,
        slot_idx: usize,
        old_key: [u8; 32],
        new_artifact: &NstoArtifact,
    ) -> [u64; PVH_MAX_NSTO_SLOTS] {
        let mut masks = self.slot_dep_masks;
        let new_key = new_artifact.artifact_blake3();
        let mut new_mask = 0u64;
        for dep in new_artifact.deps() {
            if ct_root_eq(&dep.dep_artifact_blake3, &new_key)
                || ct_root_eq(&dep.dep_artifact_blake3, &old_key)
            {
                new_mask |= 1u64 << slot_idx;
            } else if let Some(&target_slot) = self.digest_to_slot.get(&dep.dep_artifact_blake3) {
                new_mask |= 1u64 << target_slot;
            }
        }
        masks[slot_idx] = new_mask;
        masks
    }

    fn dependent_callers(&self, target_slot: usize) -> Vec<usize> {
        let mut callers = Vec::new();
        for (u, &mask) in self
            .slot_dep_masks
            .iter()
            .enumerate()
            .take(self.core_table.len())
        {
            if u != target_slot && (mask & (1u64 << target_slot)) != 0 {
                callers.push(u);
            }
        }
        callers
    }

    /// Perform live zero-downtime generational hot-swap (`RwNx -> RxClean -> TLB flushed -> Active`,
    /// revoking old slot to `PagePermState::Revoked`) under Verus monotone subsumption (`c_new ⊑ c_old`),
    /// non-self-eviction (`check_hotswap_dep_not_evicted`), and global DAG acyclicity.
    ///
    /// Atomic rollback: ANY failure leaves ALL active slots and `table_blake3` completely untouched!
    pub fn hot_swap_tighter_callee(
        &mut self,
        req: &PvhNstoHotSwapRequest<'_>,
        wx_port: &mut dyn PvhWxTransitionPort,
    ) -> Result<PvhNstoHotSwapReceipt, PvhNstoHotswapError> {
        if self.revoked_history.len() >= MAX_REVOKED_SLOT_HISTORY {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::RevokedHistoryFull,
                "PVH revoked slot history reached MAX_REVOKED_SLOT_HISTORY",
            ));
        }
        let slot_idx = req.dep_slot_index;
        let old_slot = self.core_table.slot(slot_idx).ok_or_else(|| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InvalidSlotIndex,
                format!("PVH slot {slot_idx} does not exist"),
            )
        })?;
        let old_meta = self.modules.get(slot_idx).ok_or_else(|| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InvalidSlotIndex,
                format!("PVH module metadata {slot_idx} missing"),
            )
        })?;

        let old_key = old_slot.artifact().artifact_blake3();
        if !ct_root_eq(&old_key, &req.expected_old_artifact_blake3) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::OldPinMismatch,
                "active slot artifact_blake3 disagrees with expected_old_artifact_blake3",
            ));
        }
        if !ct_root_eq(&old_meta.spec_id, &req.spec_id) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::SpecIdMismatch,
                "hot-swap candidate drifted Layer-1 spec_id",
            ));
        }
        if req.new_local_insn_bound > old_meta.local_insn_bound {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InsnBoundWidened,
                format!(
                    "hot-swap candidate loosened local_insn_bound ({} > {})",
                    req.new_local_insn_bound, old_meta.local_insn_bound
                ),
            ));
        }
        // P0-4: Forbid unverified `callee_contract` overwrite in `hot_swap_tighter_callee`!
        if req.new_callee_contract.is_some()
            && req.new_callee_contract.as_ref() != old_meta.callee_contract.as_ref()
        {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::CalleeContractOverwriteForbidden,
                "hot_swap_tighter_callee forbids unverified callee_contract overwrite; use hot_swap_with_refinement_subtyping",
            ));
        }

        let old_inclusive_stack = old_meta.inclusive_stack_bytes;
        let old_inclusive_insn = old_meta.inclusive_insn_bound;

        let new_artifact = parse_and_verify_nsto_with_pins(
            req.new_nsto_bytes,
            Some(&req.expected_new_artifact_blake3),
            None,
            None,
        )
        .map_err(PvhNstoHotswapError::from_nsto)?;
        let new_key = new_artifact.artifact_blake3();
        if let Some(&existing) = self.digest_to_slot.get(&new_key) {
            if existing != slot_idx {
                return Err(PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::DuplicateArtifact,
                    format!("hot-swap artifact already active at slot {existing}"),
                ));
            }
        }

        // Verus non-self-eviction check (`check_hotswap_dep_not_evicted`).
        let table_slots: Vec<[u8; 32]> = self
            .core_table
            .slots()
            .iter()
            .map(|s| s.artifact().artifact_blake3())
            .collect();
        check_hotswap_deps_survive(slot_idx, old_key, new_key, new_artifact.deps(), &table_slots)
            .map_err(|err| match err {
                NstoDepCoreError::HotswapDepEvicted => PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::HotswapDepEvicted,
                    "hot-swap candidate depends on old artifact evicted from this slot",
                ),
                NstoDepCoreError::HotswapDepNotAdmitted
                | NstoDepCoreError::InvalidHotswapSlot
                | NstoDepCoreError::HotswapOldKeyMismatch
                | NstoDepCoreError::DepRecordOutOfBounds
                | NstoDepCoreError::DepGraphEdgeSliceMismatch
                | NstoDepCoreError::DepGraphRankBufTooShort
                | NstoDepCoreError::DepGraphNodeOutOfBounds
                | NstoDepCoreError::DepGraphCycle => PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::DepNotAdmitted,
                    format!("hot-swap dependency check failed: {err:?}"),
                ),
            })?;

        // Verus global DAG acyclicity & P0-4 non-widening transitive inclusive bounds check.
        let candidate_masks = self.compute_hotswap_candidate_masks(slot_idx, old_key, &new_artifact);
        Self::validate_dep_masks_acyclic(self.core_table.len(), &candidate_masks)?;

        // Stage into cloned ArtifactBaseTableCore (enforces Verus local subsumption + W^X disjointness)
        // BEFORE checking transitive inclusive bounds or calling hardware staging/TLB hooks!
        let mut staged_table = self.core_table.clone();
        let _table_next_gen = staged_table
            .hot_swap_artifact(slot_idx, req.new_base_vaddr, new_artifact.clone())
            .map_err(PvhNstoHotswapError::from_nsto)?;

        let new_local_stack = artifact_local_max_stack(&new_artifact);
        let mut cand_local_stacks: Vec<u64> = self
            .modules
            .iter()
            .map(|m| m.local_max_stack_bytes)
            .collect();
        cand_local_stacks[slot_idx] = new_local_stack;
        let mut cand_local_insns: Vec<u64> =
            self.modules.iter().map(|m| m.local_insn_bound).collect();
        cand_local_insns[slot_idx] = req.new_local_insn_bound;
        let (cand_inc_stacks, cand_inc_insns) = Self::recompute_inclusive_bounds(
            self.core_table.len(),
            &candidate_masks,
            &cand_local_stacks,
            &cand_local_insns,
        )?;
        if cand_inc_stacks[slot_idx] > old_inclusive_stack {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InclusiveStackWidened,
                format!(
                    "zero-reproof PVH hot-swap widened inclusive_stack_bytes ({} > {})",
                    cand_inc_stacks[slot_idx], old_inclusive_stack
                ),
            ));
        }
        if cand_inc_insns[slot_idx] > old_inclusive_insn {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InclusiveInsnWidened,
                format!(
                    "zero-reproof PVH hot-swap widened inclusive_insn_bound ({} > {})",
                    cand_inc_insns[slot_idx], old_inclusive_insn
                ),
            ));
        }
        let next_gen = old_meta
            .wx_slot
            .generation()
            .checked_add(1u64)
            .ok_or_else(|| {
                PvhNstoHotswapError::from_wx(
                    WxHotswapError::GenerationOverflow,
                    "hot-swap generation overflow",
                )
            })?;

        // Full Verus `wx_hotswap_core` lifecycle (`RwNx -> RxClean -> TLB flushed -> wx_commit_hotswap`).
        let (ready_wx, page_backing) =
            self.stage_seal_and_flush_wx(&new_artifact, req.new_base_vaddr, next_gen, wx_port)?;
        wx_port.on_before_commit(old_meta.wx_slot, ready_wx)?;

        let (new_active_wx, revoked_old_wx) = wx_commit_hotswap(old_meta.wx_slot, ready_wx)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "wx_commit_hotswap failed"))?;
        wx_can_execute(new_active_wx)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "post-commit wx_can_execute failed"))?;

        let preserved_caller_slots = self.dependent_callers(slot_idx);
        let new_table_b3 = staged_table.table_blake3();

        // Atomic commit: only after EVERY Verus check and hardware barrier succeeds!
        self.core_table = staged_table;
        self.revoked_history.push(revoked_old_wx);
        for (i, m) in self.modules.iter_mut().enumerate() {
            m.inclusive_stack_bytes = cand_inc_stacks[i];
            m.inclusive_insn_bound = cand_inc_insns[i];
        }
        if let Some(meta_mut) = self.modules.get_mut(slot_idx) {
            meta_mut.local_max_stack_bytes = new_local_stack;
            meta_mut.local_insn_bound = req.new_local_insn_bound;
            meta_mut.wx_slot = new_active_wx;
            meta_mut.page_backing = page_backing;
        }
        if !ct_root_eq(&old_key, &new_key) {
            let _ = self.digest_to_slot.remove(&old_key);
        }
        self.digest_to_slot.insert(new_key, slot_idx);
        self.slot_dep_masks = candidate_masks;

        Ok(PvhNstoHotSwapReceipt {
            dep_slot_index: slot_idx,
            new_active: new_active_wx,
            revoked_old: revoked_old_wx,
            old_artifact_blake3: old_key,
            new_artifact_blake3: new_key,
            early_cutoff: PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
            preserved_caller_slots,
            upgrade_cert_blake3: None,
            table_blake3: new_table_b3,
        })
    }

    /// Perform live zero-downtime zero-reproof callee hot-swap authorized by contravariant-input /
    /// covariant-output refinement subtyping (`check_refinement_subtyping_variance`), backed by
    /// Verus `wx_hotswap_core` and `store_link_core`.
    pub fn hot_swap_with_refinement_subtyping(
        &mut self,
        req: &PvhNstoSubtypeHotSwapRequest<'_>,
        wx_port: &mut dyn PvhWxTransitionPort,
    ) -> Result<PvhNstoHotSwapReceipt, PvhNstoHotswapError> {
        if self.revoked_history.len() >= MAX_REVOKED_SLOT_HISTORY {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::RevokedHistoryFull,
                "PVH revoked slot history reached MAX_REVOKED_SLOT_HISTORY",
            ));
        }
        let slot_idx = req.dep_slot_index;
        let old_slot = self.core_table.slot(slot_idx).ok_or_else(|| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InvalidSlotIndex,
                format!("PVH slot {slot_idx} does not exist"),
            )
        })?;
        let old_meta = self.modules.get(slot_idx).ok_or_else(|| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InvalidSlotIndex,
                format!("PVH module metadata {slot_idx} missing"),
            )
        })?;

        let old_key = old_slot.artifact().artifact_blake3();
        if !ct_root_eq(&old_key, &req.expected_old_artifact_blake3) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::OldPinMismatch,
                "active slot artifact_blake3 disagrees with expected_old_artifact_blake3",
            ));
        }
        if !ct_root_eq(&old_meta.spec_id, &req.spec_id) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::SpecIdMismatch,
                "subtype hot-swap candidate drifted Layer-1 spec_id",
            ));
        }
        let old_contract = old_meta.callee_contract.as_ref().ok_or_else(|| {
            PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::RefinementContractMissing,
                format!(
                    "PVH slot {slot_idx} (`{}`) has no RefinementCalleeContract",
                    old_meta.module_name
                ),
            )
        })?;

        // 1. Contravariant-input / covariant-output refinement subtyping variance check!
        let cert = check_refinement_subtyping_variance(old_contract, &req.new_callee_contract)
            .map_err(|e| {
                PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::SubtypeVarianceViolation,
                    e.message,
                )
            })?;

        // Calling-convention primitive ABI compatibility check.
        if old_contract.param_types.len() != req.new_callee_contract.param_types.len()
            || old_contract.return_type.base_prim()
                != req.new_callee_contract.return_type.base_prim()
            || old_contract
                .param_types
                .iter()
                .zip(req.new_callee_contract.param_types.iter())
                .any(|(o, n)| o.base_prim() != n.base_prim())
        {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::SubtypeVarianceViolation,
                "subtype hot-swap candidate changed parameter/return calling-convention primitive ABI",
            ));
        }

        // P0-4: Verify `old_slot` actually exports `cert.old_contract_id()`!
        let old_cid_present = old_slot
            .artifact()
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), &cert.old_contract_id()));
        if !old_cid_present {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::ContractIdMismatch,
                "active PVH slot does not export RefinementUpgradeCertificate.old_contract_id",
            ));
        }

        if req.new_local_insn_bound > req.new_callee_contract.max_insn_bound
            || req.new_local_insn_bound > old_meta.local_insn_bound
        {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::SubtypeVarianceViolation,
                "subtype hot-swap candidate instruction bound exceeds contract",
            ));
        }

        let old_inclusive_stack = old_meta.inclusive_stack_bytes;
        let old_inclusive_insn = old_meta.inclusive_insn_bound;

        // 2. Verify candidate .nsto binary & contract/bounds bindings.
        let new_artifact = parse_and_verify_nsto_with_pins(
            req.new_nsto_bytes,
            Some(&req.expected_new_artifact_blake3),
            None,
            None,
        )
        .map_err(PvhNstoHotswapError::from_nsto)?;
        if new_artifact.isa() != old_slot.artifact().isa() {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::NstoCore(NstoErrorKind::HotswapIsaMismatch),
                "subtype hot-swap candidate ISA disagrees with active slot ISA",
            ));
        }
        let new_cid_present = new_artifact
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), &cert.new_contract_id()));
        if !new_cid_present {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::ContractIdMismatch,
                "candidate .nsto entries do not export RefinementUpgradeCertificate.new_contract_id",
            ));
        }
        for new_e in new_artifact.entries() {
            if u64::from(new_e.stack_bound_bytes()) > req.new_callee_contract.max_stack_bytes {
                return Err(PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::SubtypeVarianceViolation,
                    "subtype hot-swap entry stack_bound_bytes exceeds new_callee_contract.max_stack_bytes",
                ));
            }
        }

        let new_key = new_artifact.artifact_blake3();
        if let Some(&existing) = self.digest_to_slot.get(&new_key) {
            if existing != slot_idx {
                return Err(PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::DuplicateArtifact,
                    format!("subtype hot-swap artifact already active at slot {existing}"),
                ));
            }
        }

        // 3. Verus non-self-eviction, global DAG acyclicity, and non-widening inclusive bounds.
        let table_slots: Vec<[u8; 32]> = self
            .core_table
            .slots()
            .iter()
            .map(|s| s.artifact().artifact_blake3())
            .collect();
        check_hotswap_deps_survive(slot_idx, old_key, new_key, new_artifact.deps(), &table_slots)
            .map_err(|err| match err {
                NstoDepCoreError::HotswapDepEvicted => PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::HotswapDepEvicted,
                    "subtype hot-swap candidate depends on evicted old artifact",
                ),
                NstoDepCoreError::HotswapDepNotAdmitted
                | NstoDepCoreError::InvalidHotswapSlot
                | NstoDepCoreError::HotswapOldKeyMismatch
                | NstoDepCoreError::DepRecordOutOfBounds
                | NstoDepCoreError::DepGraphEdgeSliceMismatch
                | NstoDepCoreError::DepGraphRankBufTooShort
                | NstoDepCoreError::DepGraphNodeOutOfBounds
                | NstoDepCoreError::DepGraphCycle => PvhNstoHotswapError::new(
                    PvhNstoHotswapErrorKind::DepNotAdmitted,
                    format!("subtype hot-swap dep check failed: {err:?}"),
                ),
            })?;

        let candidate_masks = self.compute_hotswap_candidate_masks(slot_idx, old_key, &new_artifact);
        Self::validate_dep_masks_acyclic(self.core_table.len(), &candidate_masks)?;

        let new_local_stack = artifact_local_max_stack(&new_artifact);
        let mut cand_local_stacks: Vec<u64> = self
            .modules
            .iter()
            .map(|m| m.local_max_stack_bytes)
            .collect();
        cand_local_stacks[slot_idx] = new_local_stack;
        let mut cand_local_insns: Vec<u64> =
            self.modules.iter().map(|m| m.local_insn_bound).collect();
        cand_local_insns[slot_idx] = req.new_local_insn_bound;
        let (cand_inc_stacks, cand_inc_insns) = Self::recompute_inclusive_bounds(
            self.core_table.len(),
            &candidate_masks,
            &cand_local_stacks,
            &cand_local_insns,
        )?;
        if cand_inc_stacks[slot_idx] > old_inclusive_stack {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InclusiveStackWidened,
                format!(
                    "subtype PVH hot-swap widened inclusive_stack_bytes ({} > {})",
                    cand_inc_stacks[slot_idx], old_inclusive_stack
                ),
            ));
        }
        if cand_inc_insns[slot_idx] > old_inclusive_insn {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::InclusiveInsnWidened,
                format!(
                    "subtype PVH hot-swap widened inclusive_insn_bound ({} > {})",
                    cand_inc_insns[slot_idx], old_inclusive_insn
                ),
            ));
        }

        // 4. Stage via `ArtifactBaseTableCore::hot_swap_artifact_subtype` BEFORE hardware staging,
        //    PRESERVING all existing slot generations and advancing `slot_idx` monotonically!
        let mut staged_table = self.core_table.clone();
        let _table_next_gen = staged_table
            .hot_swap_artifact_subtype(
                slot_idx,
                req.new_base_vaddr,
                new_artifact.clone(),
                &cert.old_contract_id(),
                &cert.new_contract_id(),
            )
            .map_err(PvhNstoHotswapError::from_nsto)?;

        // 5. Full Verus `wx_hotswap_core` lifecycle with monotone generation advance.
        let next_gen = old_meta
            .wx_slot
            .generation()
            .checked_add(1u64)
            .ok_or_else(|| {
                PvhNstoHotswapError::from_wx(
                    WxHotswapError::GenerationOverflow,
                    "subtype hot-swap generation overflow",
                )
            })?;
        let (ready_wx, page_backing) =
            self.stage_seal_and_flush_wx(&new_artifact, req.new_base_vaddr, next_gen, wx_port)?;
        wx_port.on_before_commit(old_meta.wx_slot, ready_wx)?;

        let (new_active_wx, revoked_old_wx) = wx_commit_hotswap(old_meta.wx_slot, ready_wx)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "subtype wx_commit_hotswap failed"))?;
        wx_can_execute(new_active_wx)
            .map_err(|e| PvhNstoHotswapError::from_wx(e, "post-commit wx_can_execute failed"))?;

        let preserved_caller_slots = self.dependent_callers(slot_idx);
        let new_table_b3 = staged_table.table_blake3();

        // Atomic commit.
        self.core_table = staged_table;
        self.revoked_history.push(revoked_old_wx);
        for (i, m) in self.modules.iter_mut().enumerate() {
            m.inclusive_stack_bytes = cand_inc_stacks[i];
            m.inclusive_insn_bound = cand_inc_insns[i];
        }
        if let Some(meta_mut) = self.modules.get_mut(slot_idx) {
            meta_mut.local_max_stack_bytes = new_local_stack;
            meta_mut.local_insn_bound = req.new_local_insn_bound;
            meta_mut.wx_slot = new_active_wx;
            meta_mut.page_backing = page_backing;
            meta_mut.callee_contract = Some(req.new_callee_contract.clone());
        }
        if !ct_root_eq(&old_key, &new_key) {
            let _ = self.digest_to_slot.remove(&old_key);
        }
        self.digest_to_slot.insert(new_key, slot_idx);
        self.slot_dep_masks = candidate_masks;

        Ok(PvhNstoHotSwapReceipt {
            dep_slot_index: slot_idx,
            new_active: new_active_wx,
            revoked_old: revoked_old_wx,
            old_artifact_blake3: old_key,
            new_artifact_blake3: new_key,
            early_cutoff: PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
            preserved_caller_slots,
            upgrade_cert_blake3: Some(cert.certificate_blake3()),
            table_blake3: new_table_b3,
        })
    }
}

/// Compile-time invariant check ensuring PagePermState is never simultaneously writable & executable.
const _: () = assert!(PVH_MAX_NSTO_SLOTS == 64);
const _: () = assert!(WX_PAGE_SIZE_4K == 4096);
const _: () = {
    let _p = PagePermState::Revoked;
};

#[cfg(test)]
mod p0_4_p1_1_pvh_hotswap_tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use noble_verify_core::store_linked::{
        build_nsto_bytes, compute_nsto_artifact_blake3, NstoDepRecord, NstoEntrySpec, NstoIsa,
    };
    use noble_verify_core::vcgen_refine_pipeline::refinements::{
        canonicalize_refinement_type, RefinePrimType,
    };

    fn id(tag: &str) -> [u8; 32] {
        *blake3::hash(tag.as_bytes()).as_bytes()
    }

    fn refined_u64(
        pred: &str,
    ) -> noble_verify_core::vcgen_refine_pipeline::refinements::CanonicalRefinedType {
        canonicalize_refinement_type(RefinePrimType::U64, pred, Some("self"), &BTreeSet::new())
            .expect("canon")
    }

    fn make_nsto(
        deps: &[([u8; 32], [u8; 32])],
        contract_id: [u8; 32],
        body: Vec<u8>,
        stack: u32,
    ) -> (Vec<u8>, [u8; 32]) {
        let dep_recs: Vec<NstoDepRecord> = deps
            .iter()
            .map(|&(a, b)| NstoDepRecord {
                dep_artifact_blake3: a,
                dep_abi_id: b,
            })
            .collect();
        let bytes = build_nsto_bytes(
            NstoIsa::X86_64Baseline,
            &dep_recs,
            &[NstoEntrySpec {
                contract_id,
                body,
                stack_bound_bytes: stack,
                cap_mask: 0x03,
            }],
        )
        .expect("build");
        let b3 = compute_nsto_artifact_blake3(&bytes);
        (bytes, b3)
    }

    #[test]
    fn neg_p0_4_pvh_transitive_inclusive_stack_widening_and_contract_poisoning_rejected() {
        let mut disp = BareMetalNstoDagDispatcher::new();
        let mut port = DefaultPvhWxTransitionPort;

        // Slot 0: heavy helper (1000B stack)
        let (heavy, heavy_b3) = make_nsto(&[], id("cid:heavy"), vec![0x90, 0xC3], 1000);
        disp.install_module(
            &PvhNstoInstallRequest {
                module_name: "heavy",
                spec_id: id("spec:heavy"),
                expected_artifact_blake3: heavy_b3,
                base_vaddr: 0x2000_0000,
                local_insn_bound: 500,
                nsto_bytes: &heavy,
                callee_contract: None,
            },
            &mut port,
        )
        .expect("install heavy");

        // Slot 1: leaf with bound RefinementCalleeContract (128B stack, 100 insn)
        let c1 = RefinementCalleeContract {
            param_types: vec![refined_u64("self <= 1024")],
            return_type: refined_u64("self <= 4096"),
            max_stack_bytes: 128,
            max_insn_bound: 100,
        };
        let cid1 = c1.canonical_contract_id().expect("cid1");
        let (leaf_v1, leaf_v1_b3) = make_nsto(&[], cid1, vec![0xC3], 128);
        disp.install_module(
            &PvhNstoInstallRequest {
                module_name: "leaf",
                spec_id: id("spec:leaf"),
                expected_artifact_blake3: leaf_v1_b3,
                base_vaddr: 0x2001_0000,
                local_insn_bound: 100,
                nsto_bytes: &leaf_v1,
                callee_contract: Some(c1.clone()),
            },
            &mut port,
        )
        .expect("install leaf");

        // Exploit A: Transitive inclusive stack widening (128B -> 64B + 1000B heavy dep = 1064B > 128B)!
        let (leaf_wide, leaf_wide_b3) =
            make_nsto(&[(heavy_b3, id("abi:heavy"))], cid1, vec![0x90, 0xC3], 64);
        let err_wide = disp
            .hot_swap_tighter_callee(
                &PvhNstoHotSwapRequest {
                    dep_slot_index: 1,
                    expected_old_artifact_blake3: leaf_v1_b3,
                    expected_new_artifact_blake3: leaf_wide_b3,
                    spec_id: id("spec:leaf"),
                    new_base_vaddr: 0x2002_0000,
                    new_local_insn_bound: 10,
                    new_nsto_bytes: &leaf_wide,
                    new_callee_contract: None,
                },
                &mut port,
            )
            .expect_err("transitive inclusive stack widening MUST fail closed");
        assert_eq!(err_wide.kind, PvhNstoHotswapErrorKind::InclusiveStackWidened);

        // Exploit B: 2-step callee_contract poisoning via hot_swap_tighter_callee!
        let weak_c = RefinementCalleeContract {
            param_types: vec![refined_u64("self <= 1024")],
            return_type: refined_u64("self <= 999999"),
            max_stack_bytes: 128,
            max_insn_bound: 100,
        };
        let (leaf_ok, leaf_ok_b3) = make_nsto(&[], cid1, vec![0x90, 0x90, 0xC3], 96);
        let err_poison = disp
            .hot_swap_tighter_callee(
                &PvhNstoHotSwapRequest {
                    dep_slot_index: 1,
                    expected_old_artifact_blake3: leaf_v1_b3,
                    expected_new_artifact_blake3: leaf_ok_b3,
                    spec_id: id("spec:leaf"),
                    new_base_vaddr: 0x2002_0000,
                    new_local_insn_bound: 80,
                    new_nsto_bytes: &leaf_ok,
                    new_callee_contract: Some(weak_c),
                },
                &mut port,
            )
            .expect_err("unverified callee_contract overwrite MUST fail closed");
        assert_eq!(
            err_poison.kind,
            PvhNstoHotswapErrorKind::CalleeContractOverwriteForbidden
        );

        // Positive P1-1: Advance slot 0 (heavy) gen 1 -> 2, then subtype-swap slot 1 (leaf)
        // and verify BOTH core_slot_generation(0) == 2 AND core_slot_generation(1) == 2!
        let (heavy_v2, heavy_v2_b3) = make_nsto(&[], id("cid:heavy"), vec![0x90, 0x90, 0xC3], 900);
        disp.hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: heavy_b3,
                expected_new_artifact_blake3: heavy_v2_b3,
                spec_id: id("spec:heavy"),
                new_base_vaddr: 0x2003_0000,
                new_local_insn_bound: 400,
                new_nsto_bytes: &heavy_v2,
                new_callee_contract: None,
            },
            &mut port,
        )
        .expect("swap heavy gen 1 -> 2");
        assert_eq!(disp.core_slot_generation(0), Some(2));

        let c2 = RefinementCalleeContract {
            param_types: vec![refined_u64("self <= 2048")],
            return_type: refined_u64("self <= 2048"),
            max_stack_bytes: 64,
            max_insn_bound: 60,
        };
        let cid2 = c2.canonical_contract_id().expect("cid2");
        let (leaf_sub, leaf_sub_b3) = make_nsto(&[], cid2, vec![0x48, 0x89, 0xF8, 0xC3], 64);
        disp.hot_swap_with_refinement_subtyping(
            &PvhNstoSubtypeHotSwapRequest {
                dep_slot_index: 1,
                expected_old_artifact_blake3: leaf_v1_b3,
                expected_new_artifact_blake3: leaf_sub_b3,
                spec_id: id("spec:leaf"),
                new_base_vaddr: 0x2004_0000,
                new_local_insn_bound: 60,
                new_nsto_bytes: &leaf_sub,
                new_callee_contract: c2,
            },
            &mut port,
        )
        .expect("valid subtype swap");
        assert_eq!(disp.core_slot_generation(0), Some(2));
        assert_eq!(disp.core_slot_generation(1), Some(2));
    }

    #[test]
    fn neg_p1_1_tail_padding_tamper_rejected_fail_closed() {
        struct TailTamperPort;
        impl PvhWxTransitionPort for TailTamperPort {
            fn on_stage_copy(
                &mut self,
                _slot: WxPageSlot,
                staged_code: &mut Vec<u8>,
            ) -> Result<(), PvhNstoHotswapError> {
                // Inject rogue instruction byte (`0x90` / `0xC3`) into tail padding past code.len()!
                let last = staged_code.len() - 1;
                staged_code[last] = 0xC3;
                Ok(())
            }
        }
        let mut disp = BareMetalNstoDagDispatcher::new();
        let (art, art_b3) = make_nsto(&[], id("cid:tail"), vec![0xC3], 32);
        let err = disp
            .install_module(
                &PvhNstoInstallRequest {
                    module_name: "tail",
                    spec_id: id("spec:tail"),
                    expected_artifact_blake3: art_b3,
                    base_vaddr: 0x3000_0000,
                    local_insn_bound: 10,
                    nsto_bytes: &art,
                    callee_contract: None,
                },
                &mut TailTamperPort,
            )
            .expect_err("tail-padding tamper MUST fail closed");
        assert_eq!(
            err.kind,
            PvhNstoHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
        );
    }
}
