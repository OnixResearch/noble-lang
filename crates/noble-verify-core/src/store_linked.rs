#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Store-Native `.npkg` v3 CAS DAG Node, `NDEP` Codec, and `ArtifactBaseTableCore`.
//!
//! Sealed constructor — cannot forge a `StoreCasNode` outside verified `.npkg` v3 admission (`E0451`):
//! ```compile_fail,E0451
//! # use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
//! # use noble_verify_core::store_linked::StoreCasNode;
//! fn forge() -> StoreCasNode {
//!     StoreCasNode {
//!         isa: NpkgCoreIsaProfile::X86_64Baseline, artifact_blake3: [0u8; 32], code_blake3: [0u8; 32],
//!         code_len: 16, proof_admitted: true, deps: Vec::new(), entries: Vec::new(),
//!     }
//! }
//! ```

use alloc::{format, vec::Vec};
use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_dep_table_header, validate_single_executable_container_magic, NpkgV3CoreError,
    NPKG_DEP_RECORD_BYTES, NPKG_DEP_TABLE_HEADER_BYTES, NPKG_DEP_TABLE_MAGIC, NPKG_MAX_DEPS,
};
use noble_pcc_elf_core::store_link_core::{
    check_hotswap_dep_not_evicted, check_store_hotswap_subsumption, parse_store_dep_record,
    resolve_base_table_slot_addr, validate_base_table_disjoint_wx, validate_store_contract_ids_unique,
    ContractId256, StoreBaseRegion, StoreCasEntryRecord, StoreDagCoreError,
    STORE_MAX_BASE_SLOTS, STORE_TRAMPOLINE_STRIDE, STORE_WX_PAGE_SIZE_4K,
};
pub use noble_pcc_elf_core::store_link_core::{
    validate_store_dep_graph_acyclic, StoreDepCoreError, STORE_DEP_RECORD_BYTES, STORE_MAX_DEPS, STORE_MAX_ENTRIES,
};

use crate::npkg_core::NpkgCoreIsaProfile;
use crate::npkg_v3_core::{verify_npkg_v3_structural_bytes, NpkgV3Admitted, NpkgV3IntegrityAdmitted, NpkgV3StructuralView};
use crate::pqc_lms::ct_root_eq;
use crate::recipe::{define_kind_enum, define_kind_error, ensure, impl_getters};

pub const STORE_CAS_CODE_DIGEST_DOMAIN: &[u8] = b"noble-store-cas-code/v1\0";
pub const STORE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-store-base-table/v1\0";
pub const E_SECONDARY_CONTAINER_FORBIDDEN: &str = "E_SECONDARY_CONTAINER_FORBIDDEN";

const _: () = assert!(
    STORE_DEP_RECORD_BYTES == NPKG_DEP_RECORD_BYTES as usize && STORE_TRAMPOLINE_STRIDE == 8
        && STORE_MAX_ENTRIES == 4096 && STORE_MAX_DEPS == NPKG_MAX_DEPS
        && STORE_MAX_BASE_SLOTS == 64 && STORE_WX_PAGE_SIZE_4K == 4096
);

define_kind_enum!(StoreDagErrorKind {
    SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN, NpkgV3StructuralInvalid => "E_STORE_DAG_NPKG_V3_INVALID",
    UnadmittedNodeForbidden => "E_STORE_DAG_UNADMITTED_NODE_FORBIDDEN", DepTableInvalid => "E_STORE_DAG_NDEP_INVALID",
    DepCountExceedsMax => "E_STORE_DAG_DEP_COUNT_EXCEEDS_MAX", ZeroEntries => "E_STORE_DAG_ZERO_ENTRIES",
    EntryCountExceedsMax => "E_STORE_DAG_ENTRY_COUNT_EXCEEDS_MAX", CodeTooShortForTrampolines => "E_STORE_DAG_CODE_TOO_SHORT",
    BodyBeforeTrampolines => "E_STORE_DAG_BODY_BEFORE_TRAMPOLINES", BadBodyAlignment => "E_STORE_DAG_BAD_BODY_ALIGNMENT",
    DuplicateContractId => "E_STORE_DAG_DUPLICATE_CONTRACT_ID", TrampolineOutOfBounds => "E_STORE_DAG_TRAMPOLINE_OOB",
    BadTrampolineOpcode => "E_STORE_DAG_BAD_TRAMPOLINE_OPCODE", TrampolineTargetMismatch => "E_STORE_DAG_TRAMPOLINE_TARGET_MISMATCH",
    BadTrampolinePadding => "E_STORE_DAG_BAD_TRAMPOLINE_PADDING", TrampolineDisplacementOverflow => "E_STORE_DAG_TRAMPOLINE_DISP_OVERFLOW",
    BaseTableExceedsMax => "E_STORE_DAG_BASE_TABLE_FULL", NullOrEmptyBaseRegion => "E_STORE_DAG_NULL_OR_EMPTY_BASE",
    UnalignedBaseAddress => "E_STORE_DAG_UNALIGNED_BASE", BaseRegionOverflow => "E_STORE_DAG_BASE_OVERFLOW",
    BaseRegionsOverlap => "E_STORE_DAG_BASE_OVERLAP", InvalidBaseSlotIndex => "E_STORE_DAG_INVALID_BASE_SLOT",
    InvalidEntrySlotIndex => "E_STORE_DAG_INVALID_ENTRY_SLOT", SlotAddressOverflow => "E_STORE_DAG_SLOT_ADDR_OVERFLOW",
    HotswapEntryCountShrank => "E_STORE_DAG_HOTSWAP_ENTRY_COUNT_SHRANK", HotswapContractMismatch => "E_STORE_DAG_HOTSWAP_CONTRACT_MISMATCH",
    HotswapCapEscalation => "E_STORE_DAG_HOTSWAP_CAP_ESCALATION", HotswapStackWidened => "E_STORE_DAG_HOTSWAP_STACK_WIDENED",
    HotswapIsaMismatch => "E_STORE_DAG_HOTSWAP_ISA_MISMATCH", ArtifactPinMismatch => "E_STORE_DAG_ARTIFACT_PIN_MISMATCH",
    CodePinMismatch => "E_STORE_DAG_CODE_PIN_MISMATCH", IsaPinMismatch => "E_STORE_DAG_ISA_PIN_MISMATCH", LayoutOverflow => "E_STORE_DAG_LAYOUT_OVERFLOW",
});

impl StoreDagErrorKind {
    pub const fn from_core(err: StoreDagCoreError) -> Self {
        use StoreDagCoreError as E;
        match err {
            E::ZeroEntries => Self::ZeroEntries, E::EntryCountExceedsMax => Self::EntryCountExceedsMax, E::CodeTooShortForTrampolines => Self::CodeTooShortForTrampolines,
            E::BodyBeforeTrampolines => Self::BodyBeforeTrampolines, E::BadBodyAlignment => Self::BadBodyAlignment, E::DuplicateContractId => Self::DuplicateContractId,
            E::TrampolineOutOfBounds => Self::TrampolineOutOfBounds, E::BadTrampolineOpcode => Self::BadTrampolineOpcode, E::TrampolineTargetMismatch => Self::TrampolineTargetMismatch,
            E::BadTrampolinePadding => Self::BadTrampolinePadding, E::TrampolineDisplacementOverflow => Self::TrampolineDisplacementOverflow, E::BaseTableExceedsMax => Self::BaseTableExceedsMax,
            E::NullOrEmptyBaseRegion => Self::NullOrEmptyBaseRegion, E::UnalignedBaseAddress => Self::UnalignedBaseAddress, E::BaseRegionOverflow => Self::BaseRegionOverflow,
            E::BaseRegionsOverlap => Self::BaseRegionsOverlap, E::InvalidBaseSlotIndex => Self::InvalidBaseSlotIndex, E::InvalidEntrySlotIndex => Self::InvalidEntrySlotIndex,
            E::SlotAddressOverflow => Self::SlotAddressOverflow, E::HotswapEntryCountShrank => Self::HotswapEntryCountShrank, E::HotswapContractMismatch => Self::HotswapContractMismatch,
            E::HotswapCapEscalation => Self::HotswapCapEscalation, E::HotswapStackWidened => Self::HotswapStackWidened,
        }
    }
}
define_kind_error!(StoreDagError, StoreDagErrorKind);
impl StoreDagError { pub fn from_core(err: StoreDagCoreError, ctx: &str) -> Self { Self::new(StoreDagErrorKind::from_core(err), format!("{ctx}: {err:?}")) } }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreDepRecord { pub dep_artifact_blake3: [u8; 32], pub dep_abi_id: [u8; 32] }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryView { contract_id: [u8; 32], core_record: StoreCasEntryRecord }
impl_getters!(StoreCasEntryView { copy contract_id: [u8; 32], copy core_record: StoreCasEntryRecord });
impl StoreCasEntryView {
    pub const fn slot_index(&self) -> u32 { self.core_record.slot_index }
    pub const fn body_offset(&self) -> u32 { self.core_record.body_offset }
    pub const fn body_len(&self) -> u32 { self.core_record.body_len }
    pub const fn stack_bound_bytes(&self) -> u32 { self.core_record.stack_bound_bytes }
    pub const fn cap_mask(&self) -> u64 { self.core_record.cap_mask }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreCasNode {
    isa: NpkgCoreIsaProfile, artifact_blake3: [u8; 32], code_blake3: [u8; 32], code_len: u64,
    proof_admitted: bool, deps: Vec<StoreDepRecord>, entries: Vec<StoreCasEntryView>,
}
impl_getters!(StoreCasNode {
    copy isa: NpkgCoreIsaProfile, copy artifact_blake3: [u8; 32], copy code_blake3: [u8; 32],
    copy code_len: u64, ref deps: [StoreDepRecord], ref entries: [StoreCasEntryView],
});
impl StoreCasNode {
    pub const fn is_proof_admitted(&self) -> bool { self.proof_admitted }
    pub fn entry_count(&self) -> u32 { self.entries.len() as u32 }
    pub fn dep_count(&self) -> u32 { self.deps.len() as u32 }
    pub fn from_npkg_v3_admitted(admitted: &NpkgV3Admitted<'_>, deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> { Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks) }
    pub fn from_npkg_v3_integrity_admitted(admitted: &NpkgV3IntegrityAdmitted<'_>, deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> { Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks) }
    pub fn from_npkg_v3_structural_unadmitted(npkg_bytes: &[u8], deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> {
        enforce_single_executable_container_magic(npkg_bytes)?;
        let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| StoreDagError::new(StoreDagErrorKind::NpkgV3StructuralInvalid, format!("structural .npkg v3 verification failed: {e}")))?;
        Self::from_structural_inner(&view, false, deps, cap_masks)
    }

    fn from_structural_inner(view: &NpkgV3StructuralView<'_>, proof_admitted: bool, deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> {
        ensure!(deps.len() <= STORE_MAX_DEPS as usize, StoreDagError::new(StoreDagErrorKind::DepCountExceedsMax, format!("dep count {} exceeds max {STORE_MAX_DEPS}", deps.len())));
        let proof_entries = view.proof_entries();
        ensure!(!proof_entries.is_empty(), StoreDagError::new(StoreDagErrorKind::ZeroEntries, ".npkg v3 contains zero exported proof entries"));
        ensure!(proof_entries.len() <= STORE_MAX_ENTRIES as usize, StoreDagError::new(StoreDagErrorKind::EntryCountExceedsMax, format!("entry count {} exceeds max {STORE_MAX_ENTRIES}", proof_entries.len())));
        let exec_img = view.native_exec_image().map_err(|e| StoreDagError::new(StoreDagErrorKind::NpkgV3StructuralInvalid, format!("extract host-native exec image from .npkg v3: {e}")))?;
        let code_len = (exec_img.len() as u64).max((proof_entries.len() as u64).saturating_mul(STORE_TRAMPOLINE_STRIDE as u64));
        let (mut entries, mut core_entries) = (Vec::with_capacity(proof_entries.len()), Vec::with_capacity(proof_entries.len()));
        for (idx, pe) in proof_entries.iter().enumerate() {
            let cid = *pe.contract_id();
            let body_len = u32::try_from(pe.rx_bytes().len()).map_err(|_| StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "entry rx_bytes len overflow"))?;
            let rec = StoreCasEntryRecord { contract_id: contract_id_from_bytes(&cid), slot_index: idx as u32, body_offset: 0, body_len, stack_bound_bytes: pe.stack_bound_bytes(), cap_mask: cap_masks.get(idx).copied().unwrap_or(0) };
            core_entries.push(rec); entries.push(StoreCasEntryView { contract_id: cid, core_record: rec });
        }
        validate_store_contract_ids_unique(&core_entries).map_err(|e| StoreDagError::from_core(e, "Store-Native CAS entry contract_id uniqueness failed"))?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-store-cas-node/v1\0"); h.update(view.header_blake3()); h.update(view.proof_table_blake3()); h.update(&encode_ndep_table(&deps)?);
        Ok(Self { isa: proof_entries[0].isa_profile(), artifact_blake3: *h.finalize().as_bytes(), code_blake3: compute_store_cas_code_blake3(exec_img.as_ref()), code_len, proof_admitted, deps, entries })
    }

    pub fn verify_pins(&self, expected_artifact: Option<&[u8; 32]>, expected_code: Option<&[u8; 32]>, expected_isa: Option<NpkgCoreIsaProfile>) -> Result<(), StoreDagError> {
        ensure!(expected_artifact.is_none_or(|e| ct_root_eq(&self.artifact_blake3, e)), StoreDagError::new(StoreDagErrorKind::ArtifactPinMismatch, "CAS node artifact BLAKE3 does not match consumer pin"));
        ensure!(expected_code.is_none_or(|e| ct_root_eq(&self.code_blake3, e)), StoreDagError::new(StoreDagErrorKind::CodePinMismatch, "CAS node code BLAKE3 does not match consumer pin"));
        ensure!(expected_isa.is_none_or(|e| self.isa == e), StoreDagError::new(StoreDagErrorKind::IsaPinMismatch, format!("CAS node ISA {} does not match pinned ISA", self.isa.as_str())));
        Ok(())
    }
}

pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), StoreDagError> {
    validate_single_executable_container_magic(bytes).map_err(|e| match e {
        NpkgV3CoreError::SecondaryContainerForbidden => StoreDagError::new(StoreDagErrorKind::SecondaryContainerForbidden, "secondary executable container format is forbidden; supply .npkg v3 only"),
        other => StoreDagError::new(StoreDagErrorKind::NpkgV3StructuralInvalid, format!("single-container magic check failed: {other:?}")),
    })
}
pub fn compute_store_cas_code_blake3(code_bytes: &[u8]) -> [u8; 32] { let mut h = blake3::Hasher::new(); h.update(STORE_CAS_CODE_DIGEST_DOMAIN); h.update(code_bytes); *h.finalize().as_bytes() }
pub fn encode_ndep_table(deps: &[StoreDepRecord]) -> Result<Vec<u8>, StoreDagError> {
    ensure!(deps.len() <= STORE_MAX_DEPS as usize, StoreDagError::new(StoreDagErrorKind::DepCountExceedsMax, format!("NDEP dep count {} exceeds max {STORE_MAX_DEPS}", deps.len())));
    let total = (NPKG_DEP_TABLE_HEADER_BYTES as usize).checked_add(deps.len().saturating_mul(STORE_DEP_RECORD_BYTES)).ok_or_else(|| StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "NDEP table size overflow"))?;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&NPKG_DEP_TABLE_MAGIC); out.extend_from_slice(&(deps.len() as u32).to_le_bytes()); out.extend_from_slice(&0u32.to_le_bytes());
    for d in deps { out.extend_from_slice(&d.dep_artifact_blake3); out.extend_from_slice(&d.dep_abi_id); }
    Ok(out)
}
pub fn decode_ndep_table(bytes: &[u8]) -> Result<Vec<StoreDepRecord>, StoreDagError> {
    let hdr = parse_npkg_v3_dep_table_header(bytes).map_err(|e| StoreDagError::new(StoreDagErrorKind::DepTableInvalid, format!("NDEP header validation failed: {e:?}")))?;
    (0..hdr.dep_count as usize).map(|i| {
        let rec = parse_store_dep_record(bytes, (NPKG_DEP_TABLE_HEADER_BYTES as usize) + i * STORE_DEP_RECORD_BYTES).map_err(|e| StoreDagError::new(StoreDagErrorKind::DepTableInvalid, format!("NDEP record {i} parse failed: {e:?}")))?;
        Ok(StoreDepRecord { dep_artifact_blake3: contract_id_to_bytes(rec.dep_artifact_blake3), dep_abi_id: contract_id_to_bytes(rec.dep_abi_id) })
    }).collect()
}
fn contract_id_from_bytes(b: &[u8; 32]) -> ContractId256 { let w = |i: usize| u64::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3], b[i + 4], b[i + 5], b[i + 6], b[i + 7]]); ContractId256 { w0: w(0), w1: w(8), w2: w(16), w3: w(24) } }
fn contract_id_to_bytes(cid: ContractId256) -> [u8; 32] { let mut out = [0u8; 32]; for (i, w) in [cid.w0, cid.w1, cid.w2, cid.w3].into_iter().enumerate() { out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes()); } out }
pub fn check_hotswap_deps_survive(slot_idx: usize, old_b3: &[u8; 32], new_b3: &[u8; 32], new_deps: &[StoreDepRecord], table_b3s: &[[u8; 32]]) -> Result<(), StoreDepCoreError> {
    let deps: Vec<_> = new_deps.iter().map(|d| contract_id_from_bytes(&d.dep_artifact_blake3)).collect();
    let slots: Vec<_> = table_b3s.iter().map(contract_id_from_bytes).collect();
    check_hotswap_dep_not_evicted(slot_idx, contract_id_from_bytes(old_b3), contract_id_from_bytes(new_b3), &deps, &slots)
}
pub fn check_cas_node_hotswap_subsumption(new_node: &StoreCasNode, old_node: &StoreCasNode) -> Result<(), StoreDagError> {
    ensure!(new_node.isa() == old_node.isa(), StoreDagError::new(StoreDagErrorKind::HotswapIsaMismatch, format!("cannot hot-swap {} CAS node into {} slot", new_node.isa().as_str(), old_node.isa().as_str())));
    let (old_c, new_c): (Vec<_>, Vec<_>) = (old_node.entries().iter().map(StoreCasEntryView::core_record).collect(), new_node.entries().iter().map(StoreCasEntryView::core_record).collect());
    check_store_hotswap_subsumption(&new_c, &old_c).map_err(|e| StoreDagError::from_core(e, "CAS hot-swap subsumption c_new <= c_old failed"))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseTableSlot { dep_idx: usize, base_addr: u64, generation: u64, node: StoreCasNode, region: StoreBaseRegion }
impl_getters!(BaseTableSlot { copy dep_idx: usize, copy base_addr: u64, copy generation: u64, cref node: StoreCasNode, copy region: StoreBaseRegion });

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactBaseTableCore { slots: Vec<BaseTableSlot> }
impl Default for ArtifactBaseTableCore { fn default() -> Self { Self::new() } }

impl ArtifactBaseTableCore {
    pub fn new() -> Self { Self { slots: Vec::new() } }
    pub fn len(&self) -> usize { self.slots.len() }
    pub fn is_empty(&self) -> bool { self.slots.is_empty() }
    pub fn slot(&self, dep_idx: usize) -> Option<&BaseTableSlot> { self.slots.get(dep_idx) }
    pub fn slots(&self) -> &[BaseTableSlot] { &self.slots }

    pub fn register_node(&mut self, base_addr: u64, node: StoreCasNode) -> Result<usize, StoreDagError> {
        let candidate = StoreBaseRegion { base_addr, code_len: node.code_len(), entry_count: node.entry_count() };
        let mut regions: Vec<_> = self.slots.iter().map(|s| s.region).collect();
        regions.push(candidate);
        validate_base_table_disjoint_wx(&regions).map_err(|e| StoreDagError::from_core(e, "base table W^X disjointness failed"))?;
        let dep_idx = self.slots.len();
        self.slots.push(BaseTableSlot { dep_idx, base_addr, generation: 1, node, region: candidate });
        Ok(dep_idx)
    }
    pub fn resolve_slot_address(&self, dep_idx: usize, slot_idx: u32) -> Result<u64, StoreDagError> {
        let regions: Vec<_> = self.slots.iter().map(|s| s.region).collect();
        resolve_base_table_slot_addr(&regions, dep_idx, slot_idx).map_err(|e| StoreDagError::from_core(e, "base table slot address resolution failed"))
    }
    pub(super) fn commit_hot_swap(&mut self, dep_idx: usize, new_base_addr: u64, new_node: StoreCasNode, label: &str) -> Result<u64, StoreDagError> {
        let old = self.slots.get(dep_idx).ok_or_else(|| StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, format!("dep_idx {dep_idx} OOB ({})", self.slots.len())))?;
        let next_gen = old.generation.checked_add(1).ok_or_else(|| StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "slot generation overflow"))?;
        let new_region = StoreBaseRegion { base_addr: new_base_addr, code_len: new_node.code_len(), entry_count: new_node.entry_count() };
        let mut regs: Vec<_> = self.slots.iter().enumerate().filter(|&(i, _)| i != dep_idx).map(|(_, s)| s.region).collect();
        regs.push(new_region);
        validate_base_table_disjoint_wx(&regs).map_err(|e| StoreDagError::from_core(e, &format!("{label} post-state W^X disjointness failed")))?;
        validate_base_table_disjoint_wx(&[old.region, new_region]).map_err(|e| StoreDagError::from_core(e, &format!("{label} retiring/staged W^X non-aliasing failed")))?;
        *self.slots.get_mut(dep_idx).ok_or_else(|| StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, "dep_idx vanished"))? =
            BaseTableSlot { dep_idx, base_addr: new_base_addr, generation: next_gen, node: new_node, region: new_region };
        Ok(next_gen)
    }
    pub fn hot_swap_node(&mut self, dep_idx: usize, new_base_addr: u64, new_node: StoreCasNode) -> Result<u64, StoreDagError> {
        let old = self.slots.get(dep_idx).ok_or_else(|| StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, format!("dep_idx {dep_idx} OOB ({})", self.slots.len())))?;
        check_cas_node_hotswap_subsumption(&new_node, &old.node)?;
        self.commit_hot_swap(dep_idx, new_base_addr, new_node, "hot-swap")
    }
    pub fn table_blake3(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(STORE_TABLE_DIGEST_DOMAIN); h.update(&(self.slots.len() as u32).to_le_bytes());
        for BaseTableSlot { dep_idx, base_addr, generation, node, region } in &self.slots {
            h.update(&(*dep_idx as u32).to_le_bytes()); h.update(&base_addr.to_le_bytes()); h.update(&region.code_len.to_le_bytes()); h.update(&region.entry_count.to_le_bytes());
            h.update(&node.isa().wire_id().to_le_bytes()); h.update(&generation.to_le_bytes()); h.update(&node.artifact_blake3()); h.update(&node.code_blake3());
        }
        *h.finalize().as_bytes()
    }
}
mod subtype_hotswap;
