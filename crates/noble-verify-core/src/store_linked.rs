#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Store-Native `.npkg` v3 CAS DAG Node, `NDEP` Dependency-Table Codec,
//! and `O(artifacts)` `ArtifactBaseTableCore` State Machine.
//!
//! Sealed constructor — cannot forge a `StoreCasNode` outside verified `.npkg` v3 admission (`E0451`):
//! ```compile_fail,E0451
//! # use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
//! # use noble_verify_core::store_linked::StoreCasNode;
//! fn forge() -> StoreCasNode {
//!     StoreCasNode {
//!         isa: NpkgCoreIsaProfile::X86_64Baseline,
//!         artifact_blake3: [0u8; 32],
//!         code_blake3: [0u8; 32],
//!         code_len: 16,
//!         proof_admitted: true,
//!         deps: Vec::new(),
//!         entries: Vec::new(),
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
    resolve_base_table_slot_addr, validate_base_table_disjoint_wx,
    validate_store_contract_ids_unique, ContractId256, StoreBaseRegion, StoreCasEntryRecord,
    StoreDagCoreError, STORE_MAX_BASE_SLOTS, STORE_TRAMPOLINE_STRIDE, STORE_WX_PAGE_SIZE_4K,
};
pub use noble_pcc_elf_core::store_link_core::{
    validate_store_dep_graph_acyclic, StoreDepCoreError, STORE_DEP_RECORD_BYTES, STORE_MAX_DEPS,
    STORE_MAX_ENTRIES,
};

use crate::npkg_core::NpkgCoreIsaProfile;
use crate::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3Admitted, NpkgV3IntegrityAdmitted,
    NpkgV3StructuralView,
};
use crate::pqc_lms::ct_root_eq;
use crate::recipe::{define_kind_error, impl_getters};

pub const STORE_CAS_CODE_DIGEST_DOMAIN: &[u8] = b"noble-store-cas-code/v1\0";
pub const STORE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-store-base-table/v1\0";
pub const E_SECONDARY_CONTAINER_FORBIDDEN: &str = "E_SECONDARY_CONTAINER_FORBIDDEN";

const _: () = assert!(STORE_DEP_RECORD_BYTES == NPKG_DEP_RECORD_BYTES as usize);
const _: () = assert!(STORE_TRAMPOLINE_STRIDE == 8);
const _: () = assert!(STORE_MAX_ENTRIES == 4096);
const _: () = assert!(STORE_MAX_DEPS == NPKG_MAX_DEPS);
const _: () = assert!(STORE_MAX_BASE_SLOTS == 64);
const _: () = assert!(STORE_WX_PAGE_SIZE_4K == 4096);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreDagErrorKind {
    SecondaryContainerForbidden, NpkgV3StructuralInvalid, UnadmittedNodeForbidden, DepTableInvalid,
    DepCountExceedsMax, ZeroEntries, EntryCountExceedsMax, CodeTooShortForTrampolines,
    BodyBeforeTrampolines, BadBodyAlignment, DuplicateContractId, TrampolineOutOfBounds,
    BadTrampolineOpcode, TrampolineTargetMismatch, BadTrampolinePadding,
    TrampolineDisplacementOverflow, BaseTableExceedsMax, NullOrEmptyBaseRegion,
    UnalignedBaseAddress, BaseRegionOverflow, BaseRegionsOverlap, InvalidBaseSlotIndex,
    InvalidEntrySlotIndex, SlotAddressOverflow, HotswapEntryCountShrank, HotswapContractMismatch,
    HotswapCapEscalation, HotswapStackWidened, HotswapIsaMismatch, ArtifactPinMismatch,
    CodePinMismatch, IsaPinMismatch, LayoutOverflow,
}

impl StoreDagErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
            Self::NpkgV3StructuralInvalid => "E_STORE_DAG_NPKG_V3_INVALID",
            Self::UnadmittedNodeForbidden => "E_STORE_DAG_UNADMITTED_NODE_FORBIDDEN",
            Self::DepTableInvalid => "E_STORE_DAG_NDEP_INVALID",
            Self::DepCountExceedsMax => "E_STORE_DAG_DEP_COUNT_EXCEEDS_MAX",
            Self::ZeroEntries => "E_STORE_DAG_ZERO_ENTRIES",
            Self::EntryCountExceedsMax => "E_STORE_DAG_ENTRY_COUNT_EXCEEDS_MAX",
            Self::CodeTooShortForTrampolines => "E_STORE_DAG_CODE_TOO_SHORT",
            Self::BodyBeforeTrampolines => "E_STORE_DAG_BODY_BEFORE_TRAMPOLINES",
            Self::BadBodyAlignment => "E_STORE_DAG_BAD_BODY_ALIGNMENT",
            Self::DuplicateContractId => "E_STORE_DAG_DUPLICATE_CONTRACT_ID",
            Self::TrampolineOutOfBounds => "E_STORE_DAG_TRAMPOLINE_OOB",
            Self::BadTrampolineOpcode => "E_STORE_DAG_BAD_TRAMPOLINE_OPCODE",
            Self::TrampolineTargetMismatch => "E_STORE_DAG_TRAMPOLINE_TARGET_MISMATCH",
            Self::BadTrampolinePadding => "E_STORE_DAG_BAD_TRAMPOLINE_PADDING",
            Self::TrampolineDisplacementOverflow => "E_STORE_DAG_TRAMPOLINE_DISP_OVERFLOW",
            Self::BaseTableExceedsMax => "E_STORE_DAG_BASE_TABLE_FULL",
            Self::NullOrEmptyBaseRegion => "E_STORE_DAG_NULL_OR_EMPTY_BASE",
            Self::UnalignedBaseAddress => "E_STORE_DAG_UNALIGNED_BASE",
            Self::BaseRegionOverflow => "E_STORE_DAG_BASE_OVERFLOW",
            Self::BaseRegionsOverlap => "E_STORE_DAG_BASE_OVERLAP",
            Self::InvalidBaseSlotIndex => "E_STORE_DAG_INVALID_BASE_SLOT",
            Self::InvalidEntrySlotIndex => "E_STORE_DAG_INVALID_ENTRY_SLOT",
            Self::SlotAddressOverflow => "E_STORE_DAG_SLOT_ADDR_OVERFLOW",
            Self::HotswapEntryCountShrank => "E_STORE_DAG_HOTSWAP_ENTRY_COUNT_SHRANK",
            Self::HotswapContractMismatch => "E_STORE_DAG_HOTSWAP_CONTRACT_MISMATCH",
            Self::HotswapCapEscalation => "E_STORE_DAG_HOTSWAP_CAP_ESCALATION",
            Self::HotswapStackWidened => "E_STORE_DAG_HOTSWAP_STACK_WIDENED",
            Self::HotswapIsaMismatch => "E_STORE_DAG_HOTSWAP_ISA_MISMATCH",
            Self::ArtifactPinMismatch => "E_STORE_DAG_ARTIFACT_PIN_MISMATCH",
            Self::CodePinMismatch => "E_STORE_DAG_CODE_PIN_MISMATCH",
            Self::IsaPinMismatch => "E_STORE_DAG_ISA_PIN_MISMATCH",
            Self::LayoutOverflow => "E_STORE_DAG_LAYOUT_OVERFLOW",
        }
    }

    pub const fn from_core(err: StoreDagCoreError) -> Self {
        match err {
            StoreDagCoreError::ZeroEntries => Self::ZeroEntries,
            StoreDagCoreError::EntryCountExceedsMax => Self::EntryCountExceedsMax,
            StoreDagCoreError::CodeTooShortForTrampolines => Self::CodeTooShortForTrampolines,
            StoreDagCoreError::BodyBeforeTrampolines => Self::BodyBeforeTrampolines,
            StoreDagCoreError::BadBodyAlignment => Self::BadBodyAlignment,
            StoreDagCoreError::DuplicateContractId => Self::DuplicateContractId,
            StoreDagCoreError::TrampolineOutOfBounds => Self::TrampolineOutOfBounds,
            StoreDagCoreError::BadTrampolineOpcode => Self::BadTrampolineOpcode,
            StoreDagCoreError::TrampolineTargetMismatch => Self::TrampolineTargetMismatch,
            StoreDagCoreError::BadTrampolinePadding => Self::BadTrampolinePadding,
            StoreDagCoreError::TrampolineDisplacementOverflow => Self::TrampolineDisplacementOverflow,
            StoreDagCoreError::BaseTableExceedsMax => Self::BaseTableExceedsMax,
            StoreDagCoreError::NullOrEmptyBaseRegion => Self::NullOrEmptyBaseRegion,
            StoreDagCoreError::UnalignedBaseAddress => Self::UnalignedBaseAddress,
            StoreDagCoreError::BaseRegionOverflow => Self::BaseRegionOverflow,
            StoreDagCoreError::BaseRegionsOverlap => Self::BaseRegionsOverlap,
            StoreDagCoreError::InvalidBaseSlotIndex => Self::InvalidBaseSlotIndex,
            StoreDagCoreError::InvalidEntrySlotIndex => Self::InvalidEntrySlotIndex,
            StoreDagCoreError::SlotAddressOverflow => Self::SlotAddressOverflow,
            StoreDagCoreError::HotswapEntryCountShrank => Self::HotswapEntryCountShrank,
            StoreDagCoreError::HotswapContractMismatch => Self::HotswapContractMismatch,
            StoreDagCoreError::HotswapCapEscalation => Self::HotswapCapEscalation,
            StoreDagCoreError::HotswapStackWidened => Self::HotswapStackWidened,
        }
    }
}

define_kind_error!(StoreDagError, StoreDagErrorKind);
impl StoreDagError {
    pub fn from_core(err: StoreDagCoreError, context: &str) -> Self {
        Self::new(StoreDagErrorKind::from_core(err), format!("{context}: {err:?}"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreDepRecord { pub dep_artifact_blake3: [u8; 32], pub dep_abi_id: [u8; 32] }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryView {
    contract_id: [u8; 32],
    core_record: StoreCasEntryRecord,
}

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
    isa: NpkgCoreIsaProfile,
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
    code_len: u64,
    proof_admitted: bool,
    deps: Vec<StoreDepRecord>,
    entries: Vec<StoreCasEntryView>,
}

impl_getters!(StoreCasNode {
    copy isa: NpkgCoreIsaProfile,
    copy artifact_blake3: [u8; 32],
    copy code_blake3: [u8; 32],
    copy code_len: u64,
    ref deps: [StoreDepRecord],
    ref entries: [StoreCasEntryView],
});

impl StoreCasNode {
    pub const fn is_proof_admitted(&self) -> bool { self.proof_admitted }
    pub fn entry_count(&self) -> u32 { self.entries.len() as u32 }
    pub fn dep_count(&self) -> u32 { self.deps.len() as u32 }

    pub fn from_npkg_v3_admitted(admitted: &NpkgV3Admitted<'_>, deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> {
        Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks)
    }

    pub fn from_npkg_v3_integrity_admitted(admitted: &NpkgV3IntegrityAdmitted<'_>, deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> {
        Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks)
    }

    pub fn from_npkg_v3_structural_unadmitted(npkg_bytes: &[u8], deps: Vec<StoreDepRecord>, cap_masks: &[u64]) -> Result<Self, StoreDagError> {
        enforce_single_executable_container_magic(npkg_bytes)?;
        let view = verify_npkg_v3_structural_bytes(npkg_bytes)
            .map_err(|e| StoreDagError::new(StoreDagErrorKind::NpkgV3StructuralInvalid, format!("structural .npkg v3 verification failed: {e}")))?;
        Self::from_structural_inner(&view, false, deps, cap_masks)
    }

    fn from_structural_inner(
        view: &NpkgV3StructuralView<'_>, proof_admitted: bool, deps: Vec<StoreDepRecord>, cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        if deps.len() > STORE_MAX_DEPS as usize {
            return Err(StoreDagError::new(StoreDagErrorKind::DepCountExceedsMax, format!("dep count {} exceeds max {STORE_MAX_DEPS}", deps.len())));
        }
        let proof_entries = view.proof_entries();
        if proof_entries.is_empty() {
            return Err(StoreDagError::new(StoreDagErrorKind::ZeroEntries, ".npkg v3 contains zero exported proof entries"));
        }
        if proof_entries.len() > STORE_MAX_ENTRIES as usize {
            return Err(StoreDagError::new(StoreDagErrorKind::EntryCountExceedsMax, format!("entry count {} exceeds max {STORE_MAX_ENTRIES}", proof_entries.len())));
        }
        let exec_img = view.native_exec_image()
            .map_err(|e| StoreDagError::new(StoreDagErrorKind::NpkgV3StructuralInvalid, format!("extract host-native exec image from .npkg v3: {e}")))?;
        let effective_code_len = (exec_img.len() as u64).max((proof_entries.len() as u64).saturating_mul(STORE_TRAMPOLINE_STRIDE as u64));
        let isa = proof_entries[0].isa_profile();

        let (mut entries, mut core_entries) = (Vec::with_capacity(proof_entries.len()), Vec::with_capacity(proof_entries.len()));
        for (idx, pe) in proof_entries.iter().enumerate() {
            let cid = *pe.contract_id();
            let rx_len = u32::try_from(pe.rx_bytes().len())
                .map_err(|_| StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "entry rx_bytes len overflow"))?;
            let rec = StoreCasEntryRecord {
                contract_id: contract_id_from_bytes(&cid),
                slot_index: idx as u32,
                body_offset: 0u32,
                body_len: rx_len,
                stack_bound_bytes: pe.stack_bound_bytes(),
                cap_mask: cap_masks.get(idx).copied().unwrap_or(0u64),
            };
            core_entries.push(rec);
            entries.push(StoreCasEntryView { contract_id: cid, core_record: rec });
        }
        validate_store_contract_ids_unique(&core_entries)
            .map_err(|e| StoreDagError::from_core(e, "Store-Native CAS entry contract_id uniqueness failed"))?;

        let ndep_wire = encode_ndep_table(&deps)?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-store-cas-node/v1\0");
        h.update(view.header_blake3());
        h.update(view.proof_table_blake3());
        h.update(&ndep_wire);
        Ok(Self {
            isa,
            artifact_blake3: *h.finalize().as_bytes(),
            code_blake3: compute_store_cas_code_blake3(exec_img.as_ref()),
            code_len: effective_code_len,
            proof_admitted,
            deps,
            entries,
        })
    }

    pub fn verify_pins(
        &self, expected_artifact: Option<&[u8; 32]>, expected_code: Option<&[u8; 32]>, expected_isa: Option<NpkgCoreIsaProfile>,
    ) -> Result<(), StoreDagError> {
        if let Some(exp) = expected_artifact {
            if !ct_root_eq(&self.artifact_blake3, exp) {
                return Err(StoreDagError::new(StoreDagErrorKind::ArtifactPinMismatch, "CAS node artifact BLAKE3 does not match consumer pin"));
            }
        }
        if let Some(exp) = expected_code {
            if !ct_root_eq(&self.code_blake3, exp) {
                return Err(StoreDagError::new(StoreDagErrorKind::CodePinMismatch, "CAS node code BLAKE3 does not match consumer pin"));
            }
        }
        if let Some(exp) = expected_isa {
            if self.isa != exp {
                return Err(StoreDagError::new(StoreDagErrorKind::IsaPinMismatch, format!("CAS node ISA {} does not match pinned ISA {}", self.isa.as_str(), exp.as_str())));
            }
        }
        Ok(())
    }
}

pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), StoreDagError> {
    validate_single_executable_container_magic(bytes).map_err(|e| match e {
        NpkgV3CoreError::SecondaryContainerForbidden => StoreDagError::new(
            StoreDagErrorKind::SecondaryContainerForbidden,
            "secondary executable container format (e.g. retired .nsto / .unpkg / legacy v1/v2) is forbidden; supply .npkg v3 only",
        ),
        other => StoreDagError::new(StoreDagErrorKind::NpkgV3StructuralInvalid, format!("single-container magic check failed: {other:?}")),
    })
}

pub fn compute_store_cas_code_blake3(code_bytes: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(STORE_CAS_CODE_DIGEST_DOMAIN);
    h.update(code_bytes);
    *h.finalize().as_bytes()
}

pub fn encode_ndep_table(deps: &[StoreDepRecord]) -> Result<Vec<u8>, StoreDagError> {
    if deps.len() > STORE_MAX_DEPS as usize {
        return Err(StoreDagError::new(StoreDagErrorKind::DepCountExceedsMax, format!("NDEP dep count {} exceeds max {STORE_MAX_DEPS}", deps.len())));
    }
    let total = (NPKG_DEP_TABLE_HEADER_BYTES as usize)
        .checked_add(deps.len().saturating_mul(STORE_DEP_RECORD_BYTES))
        .ok_or_else(|| StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "NDEP table size overflow"))?;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&NPKG_DEP_TABLE_MAGIC);
    out.extend_from_slice(&(deps.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    for d in deps {
        out.extend_from_slice(&d.dep_artifact_blake3);
        out.extend_from_slice(&d.dep_abi_id);
    }
    Ok(out)
}

pub fn decode_ndep_table(bytes: &[u8]) -> Result<Vec<StoreDepRecord>, StoreDagError> {
    let hdr = parse_npkg_v3_dep_table_header(bytes)
        .map_err(|e| StoreDagError::new(StoreDagErrorKind::DepTableInvalid, format!("NDEP header validation failed: {e:?}")))?;
    (0..hdr.dep_count as usize).map(|i| {
        let off = (NPKG_DEP_TABLE_HEADER_BYTES as usize) + i * STORE_DEP_RECORD_BYTES;
        let rec = parse_store_dep_record(bytes, off)
            .map_err(|e| StoreDagError::new(StoreDagErrorKind::DepTableInvalid, format!("NDEP record {i} parse failed: {e:?}")))?;
        Ok(StoreDepRecord {
            dep_artifact_blake3: contract_id_to_bytes(rec.dep_artifact_blake3),
            dep_abi_id: contract_id_to_bytes(rec.dep_abi_id),
        })
    }).collect()
}

fn contract_id_from_bytes(b: &[u8; 32]) -> ContractId256 {
    let word = |i: usize| u64::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3], b[i + 4], b[i + 5], b[i + 6], b[i + 7]]);
    ContractId256 { w0: word(0), w1: word(8), w2: word(16), w3: word(24) }
}

fn contract_id_to_bytes(cid: ContractId256) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, w) in [cid.w0, cid.w1, cid.w2, cid.w3].into_iter().enumerate() {
        out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

pub fn check_hotswap_deps_survive(
    slot_idx: usize, old_artifact_blake3: &[u8; 32], new_artifact_blake3: &[u8; 32],
    new_deps: &[StoreDepRecord], table_artifact_blake3s: &[[u8; 32]],
) -> Result<(), StoreDepCoreError> {
    let dep_keys: Vec<_> = new_deps.iter().map(|d| contract_id_from_bytes(&d.dep_artifact_blake3)).collect();
    let slot_keys: Vec<_> = table_artifact_blake3s.iter().map(contract_id_from_bytes).collect();
    check_hotswap_dep_not_evicted(slot_idx, contract_id_from_bytes(old_artifact_blake3), contract_id_from_bytes(new_artifact_blake3), &dep_keys, &slot_keys)
}

pub fn check_cas_node_hotswap_subsumption(new_node: &StoreCasNode, old_node: &StoreCasNode) -> Result<(), StoreDagError> {
    if new_node.isa() != old_node.isa() {
        return Err(StoreDagError::new(StoreDagErrorKind::HotswapIsaMismatch, format!("cannot hot-swap {} CAS node into {} slot", new_node.isa().as_str(), old_node.isa().as_str())));
    }
    let old_core: Vec<_> = old_node.entries().iter().map(StoreCasEntryView::core_record).collect();
    let new_core: Vec<_> = new_node.entries().iter().map(StoreCasEntryView::core_record).collect();
    check_store_hotswap_subsumption(&new_core, &old_core)
        .map_err(|e| StoreDagError::from_core(e, "CAS hot-swap subsumption c_new <= c_old failed"))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseTableSlot {
    dep_idx: usize,
    base_addr: u64,
    generation: u64,
    node: StoreCasNode,
    region: StoreBaseRegion,
}

impl_getters!(BaseTableSlot {
    copy dep_idx: usize, copy base_addr: u64, copy generation: u64,
    cref node: StoreCasNode, copy region: StoreBaseRegion,
});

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
        self.slots.push(BaseTableSlot { dep_idx, base_addr, generation: 1u64, node, region: candidate });
        Ok(dep_idx)
    }

    pub fn resolve_slot_address(&self, dep_idx: usize, slot_idx: u32) -> Result<u64, StoreDagError> {
        let regions: Vec<_> = self.slots.iter().map(|s| s.region).collect();
        resolve_base_table_slot_addr(&regions, dep_idx, slot_idx)
            .map_err(|e| StoreDagError::from_core(e, "base table slot address resolution failed"))
    }

    pub(super) fn commit_hot_swap(&mut self, dep_idx: usize, new_base_addr: u64, new_node: StoreCasNode, label: &str) -> Result<u64, StoreDagError> {
        let old_slot = self.slots.get(dep_idx)
            .ok_or_else(|| StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, format!("dep_idx {dep_idx} out of bounds for {} slots", self.slots.len())))?;
        let next_gen = old_slot.generation.checked_add(1u64)
            .ok_or_else(|| StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "slot generation overflow"))?;
        let new_region = StoreBaseRegion { base_addr: new_base_addr, code_len: new_node.code_len(), entry_count: new_node.entry_count() };
        let mut transition_regions: Vec<_> = self.slots.iter().enumerate().filter(|&(i, _)| i != dep_idx).map(|(_, s)| s.region).collect();
        transition_regions.push(new_region);
        validate_base_table_disjoint_wx(&transition_regions)
            .map_err(|e| StoreDagError::from_core(e, &format!("{label} post-state W^X disjointness failed")))?;
        validate_base_table_disjoint_wx(&[old_slot.region, new_region])
            .map_err(|e| StoreDagError::from_core(e, &format!("{label} retiring/staged W^X non-aliasing failed")))?;
        let slot_mut = self.slots.get_mut(dep_idx)
            .ok_or_else(|| StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, "dep_idx vanished"))?;
        *slot_mut = BaseTableSlot { dep_idx, base_addr: new_base_addr, generation: next_gen, node: new_node, region: new_region };
        Ok(next_gen)
    }

    pub fn hot_swap_node(&mut self, dep_idx: usize, new_base_addr: u64, new_node: StoreCasNode) -> Result<u64, StoreDagError> {
        let old_slot = self.slots.get(dep_idx)
            .ok_or_else(|| StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, format!("dep_idx {dep_idx} out of bounds for {} slots", self.slots.len())))?;
        check_cas_node_hotswap_subsumption(&new_node, &old_slot.node)?;
        self.commit_hot_swap(dep_idx, new_base_addr, new_node, "hot-swap")
    }

    pub fn table_blake3(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(STORE_TABLE_DIGEST_DOMAIN);
        h.update(&(self.slots.len() as u32).to_le_bytes());
        for BaseTableSlot { dep_idx, base_addr, generation, node, region } in &self.slots {
            h.update(&(*dep_idx as u32).to_le_bytes());
            h.update(&base_addr.to_le_bytes());
            h.update(&region.code_len.to_le_bytes());
            h.update(&region.entry_count.to_le_bytes());
            h.update(&node.isa().wire_id().to_le_bytes());
            h.update(&generation.to_le_bytes());
            h.update(&node.artifact_blake3());
            h.update(&node.code_blake3());
        }
        *h.finalize().as_bytes()
    }
}

mod subtype_hotswap;
