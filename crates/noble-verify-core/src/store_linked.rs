#![forbid(unsafe_code)]
use crate::{
    npkg_core::NpkgCoreIsaProfile,
    npkg_v3_core::{
        verify_npkg_v3_structural_bytes, NpkgV3Admitted, NpkgV3IntegrityAdmitted,
        NpkgV3StructuralView,
    },
    pqc_lms::ct_root_eq,
    recipe::*,
};
use alloc::{format, vec::Vec};
pub use noble_pcc_elf_core::store_link_core::{
    validate_store_dep_graph_acyclic, StoreDepCoreError, STORE_DEP_RECORD_BYTES, STORE_MAX_DEPS,
    STORE_MAX_ENTRIES,
};
use noble_pcc_elf_core::{elf64_loader::read_u64_le, npkg_header_core::*, store_link_core::*};
pub const STORE_CAS_CODE_DIGEST_DOMAIN: &[u8] = b"noble-store-cas-code/v1\0";
pub const STORE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-store-base-table/v1\0";
pub const E_SECONDARY_CONTAINER_FORBIDDEN: &str = "E_SECONDARY_CONTAINER_FORBIDDEN";
const _: () = assert!(
    STORE_DEP_RECORD_BYTES == NPKG_DEP_RECORD_BYTES as usize
        && STORE_TRAMPOLINE_STRIDE == 8
        && STORE_MAX_ENTRIES == 4096
        && STORE_MAX_DEPS == NPKG_MAX_DEPS
        && STORE_MAX_BASE_SLOTS == 64
        && STORE_WX_PAGE_SIZE_4K == 4096
);
define_kind_enum!(StoreDagErrorKind {
    SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
    NpkgV3StructuralInvalid => "E_STORE_DAG_NPKG_V3_INVALID",
    UnadmittedNodeForbidden => "E_STORE_DAG_UNADMITTED_NODE_FORBIDDEN",
    DepTableInvalid => "E_STORE_DAG_NDEP_INVALID",
    DepCountExceedsMax => "E_STORE_DAG_DEP_COUNT_EXCEEDS_MAX",
    ZeroEntries => "E_STORE_DAG_ZERO_ENTRIES",
    EntryCountExceedsMax => "E_STORE_DAG_ENTRY_COUNT_EXCEEDS_MAX",
    CodeTooShortForTrampolines => "E_STORE_DAG_CODE_TOO_SHORT",
    BodyBeforeTrampolines => "E_STORE_DAG_BODY_BEFORE_TRAMPOLINES",
    BadBodyAlignment => "E_STORE_DAG_BAD_BODY_ALIGNMENT",
    DuplicateContractId => "E_STORE_DAG_DUPLICATE_CONTRACT_ID",
    TrampolineOutOfBounds => "E_STORE_DAG_TRAMPOLINE_OOB",
    BadTrampolineOpcode => "E_STORE_DAG_BAD_TRAMPOLINE_OPCODE",
    TrampolineTargetMismatch => "E_STORE_DAG_TRAMPOLINE_TARGET_MISMATCH",
    BadTrampolinePadding => "E_STORE_DAG_BAD_TRAMPOLINE_PADDING",
    TrampolineDisplacementOverflow => "E_STORE_DAG_TRAMPOLINE_DISP_OVERFLOW",
    BaseTableExceedsMax => "E_STORE_DAG_BASE_TABLE_FULL",
    NullOrEmptyBaseRegion => "E_STORE_DAG_NULL_OR_EMPTY_BASE",
    UnalignedBaseAddress => "E_STORE_DAG_UNALIGNED_BASE",
    BaseRegionOverflow => "E_STORE_DAG_BASE_OVERFLOW",
    BaseRegionsOverlap => "E_STORE_DAG_BASE_OVERLAP",
    InvalidBaseSlotIndex => "E_STORE_DAG_INVALID_BASE_SLOT",
    InvalidEntrySlotIndex => "E_STORE_DAG_INVALID_ENTRY_SLOT",
    SlotAddressOverflow => "E_STORE_DAG_SLOT_ADDR_OVERFLOW",
    HotswapEntryCountShrank => "E_STORE_DAG_HOTSWAP_ENTRY_COUNT_SHRANK",
    HotswapContractMismatch => "E_STORE_DAG_HOTSWAP_CONTRACT_MISMATCH",
    HotswapCapEscalation => "E_STORE_DAG_HOTSWAP_CAP_ESCALATION",
    HotswapStackWidened => "E_STORE_DAG_HOTSWAP_STACK_WIDENED",
    HotswapIsaMismatch => "E_STORE_DAG_HOTSWAP_ISA_MISMATCH",
    ArtifactPinMismatch => "E_STORE_DAG_ARTIFACT_PIN_MISMATCH",
    CodePinMismatch => "E_STORE_DAG_CODE_PIN_MISMATCH",
    IsaPinMismatch => "E_STORE_DAG_ISA_PIN_MISMATCH",
    LayoutOverflow => "E_STORE_DAG_LAYOUT_OVERFLOW",
});
macro_rules! map_core_kind {
    ($e:expr; $($v:ident),+ $(,)?) => {
        match $e {
            $(StoreDagCoreError::$v => Self::$v,)+
        }
    };
}
impl StoreDagErrorKind {
    pub const fn from_core(err: StoreDagCoreError) -> Self {
        map_core_kind!(
            err;
            ZeroEntries,
            EntryCountExceedsMax,
            CodeTooShortForTrampolines,
            BodyBeforeTrampolines,
            BadBodyAlignment,
            DuplicateContractId,
            TrampolineOutOfBounds,
            BadTrampolineOpcode,
            TrampolineTargetMismatch,
            BadTrampolinePadding,
            TrampolineDisplacementOverflow,
            BaseTableExceedsMax,
            NullOrEmptyBaseRegion,
            UnalignedBaseAddress,
            BaseRegionOverflow,
            BaseRegionsOverlap,
            InvalidBaseSlotIndex,
            InvalidEntrySlotIndex,
            SlotAddressOverflow,
            HotswapEntryCountShrank,
            HotswapContractMismatch,
            HotswapCapEscalation,
            HotswapStackWidened,
        )
    }
}
define_kind_error!(StoreDagError, StoreDagErrorKind);
impl StoreDagError {
    pub fn from_core(err: StoreDagCoreError, ctx: &str) -> Self {
        Self::new(StoreDagErrorKind::from_core(err), format!("{ctx}: {err:?}"))
    }
}
#[inline]
fn serr(k: StoreDagErrorKind, m: impl Into<alloc::string::String>) -> StoreDagError {
    StoreDagError::new(k, m)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreDepRecord {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryView {
    contract_id: [u8; 32],
    core_record: StoreCasEntryRecord,
}
impl_getters!(StoreCasEntryView {
    copy contract_id: [u8; 32],
    copy core_record: StoreCasEntryRecord,
});
delegate_getters!(StoreCasEntryView => core_record {
    copy slot_index: u32,
    copy body_offset: u32,
    copy body_len: u32,
    copy stack_bound_bytes: u32,
    copy cap_mask: u64,
});
#[doc = "```compile_fail,E0451\nuse noble_verify_core::{npkg_core::NpkgCoreIsaProfile, store_linked::StoreCasNode}; fn forge() -> StoreCasNode { StoreCasNode { isa: NpkgCoreIsaProfile::X86_64Baseline, artifact_blake3: [0u8; 32], code_blake3: [0u8; 32], code_len: 16, proof_admitted: true, deps: Vec::new(), entries: Vec::new() } }\n```"]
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
    pub const fn is_proof_admitted(&self) -> bool {
        self.proof_admitted
    }
    pub fn entry_count(&self) -> u32 {
        self.entries.len() as u32
    }
    pub fn dep_count(&self) -> u32 {
        self.deps.len() as u32
    }
    pub fn from_npkg_v3_admitted(
        admitted: &NpkgV3Admitted<'_>,
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks)
    }
    pub fn from_npkg_v3_integrity_admitted(
        admitted: &NpkgV3IntegrityAdmitted<'_>,
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks)
    }
    pub fn from_npkg_v3_structural_unadmitted(
        npkg_bytes: &[u8],
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        enforce_single_executable_container_magic(npkg_bytes)?;
        Self::from_structural_inner(
            &verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
                serr(
                    StoreDagErrorKind::NpkgV3StructuralInvalid,
                    format!("structural .npkg v3: {e}"),
                )
            })?,
            false,
            deps,
            cap_masks,
        )
    }
    fn from_structural_inner(
        view: &NpkgV3StructuralView<'_>,
        proof_admitted: bool,
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        use StoreDagErrorKind as K;
        let pes = view.proof_entries();
        ensure!(
            deps.len() <= STORE_MAX_DEPS as usize,
            serr(K::DepCountExceedsMax, "deps > max")
        );
        ensure!(!pes.is_empty(), serr(K::ZeroEntries, "zero entries"));
        ensure!(
            pes.len() <= STORE_MAX_ENTRIES as usize,
            serr(K::EntryCountExceedsMax, "entries > max")
        );
        let exec_img = view
            .native_exec_image()
            .map_err(|e| serr(K::NpkgV3StructuralInvalid, format!("native exec: {e}")))?;
        let (code_len, mut entries, mut core_entries) = (
            (exec_img.len() as u64)
                .max((pes.len() as u64).saturating_mul(STORE_TRAMPOLINE_STRIDE as u64)),
            Vec::with_capacity(pes.len()),
            Vec::with_capacity(pes.len()),
        );
        for (idx, pe) in pes.iter().enumerate() {
            let (cid, body_len) = (
                *pe.contract_id(),
                u32::try_from(pe.rx_bytes().len())
                    .map_err(|_| serr(K::LayoutOverflow, "rx_bytes overflow"))?,
            );
            let rec = StoreCasEntryRecord {
                contract_id: contract_id_from_bytes(&cid),
                slot_index: idx as u32,
                body_offset: 0,
                body_len,
                stack_bound_bytes: pe.stack_bound_bytes(),
                cap_mask: cap_masks.get(idx).copied().unwrap_or(0),
            };
            core_entries.push(rec);
            entries.push(StoreCasEntryView {
                contract_id: cid,
                core_record: rec,
            });
        }
        validate_store_contract_ids_unique(&core_entries)
            .map_err(|e| StoreDagError::from_core(e, "contract_id unique"))?;
        let ndep = encode_ndep_table(&deps)?;
        Ok(Self {
            isa: pes[0].isa_profile(),
            artifact_blake3: blake3_slices(&[
                &b"noble-store-cas-node/v1\0"[..],
                view.header_blake3(),
                view.proof_table_blake3(),
                &ndep,
            ]),
            code_blake3: compute_store_cas_code_blake3(exec_img.as_ref()),
            code_len,
            proof_admitted,
            deps,
            entries,
        })
    }
    pub fn verify_pins(
        &self,
        expected_artifact: Option<&[u8; 32]>,
        expected_code: Option<&[u8; 32]>,
        expected_isa: Option<NpkgCoreIsaProfile>,
    ) -> Result<(), StoreDagError> {
        ensure!(
            expected_artifact.is_none_or(|e| ct_root_eq(&self.artifact_blake3, e)),
            serr(
                StoreDagErrorKind::ArtifactPinMismatch,
                "artifact pin mismatch"
            )
        );
        ensure!(
            expected_code.is_none_or(|e| ct_root_eq(&self.code_blake3, e)),
            serr(StoreDagErrorKind::CodePinMismatch, "code pin mismatch")
        );
        ensure!(
            expected_isa.is_none_or(|e| self.isa == e),
            serr(StoreDagErrorKind::IsaPinMismatch, "ISA pin mismatch")
        );
        Ok(())
    }
}
pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), StoreDagError> {
    validate_single_executable_container_magic(bytes).map_err(|e| {
        serr(
            if matches!(e, NpkgV3CoreError::SecondaryContainerForbidden) {
                StoreDagErrorKind::SecondaryContainerForbidden
            } else {
                StoreDagErrorKind::NpkgV3StructuralInvalid
            },
            format!("single-container: {e:?}"),
        )
    })
}
pub fn compute_store_cas_code_blake3(code_bytes: &[u8]) -> [u8; 32] {
    blake3_slices(&[STORE_CAS_CODE_DIGEST_DOMAIN, code_bytes])
}
pub fn encode_ndep_table(deps: &[StoreDepRecord]) -> Result<Vec<u8>, StoreDagError> {
    ensure!(
        deps.len() <= STORE_MAX_DEPS as usize,
        serr(StoreDagErrorKind::DepCountExceedsMax, "NDEP > max")
    );
    let total = (NPKG_DEP_TABLE_HEADER_BYTES as usize)
        .checked_add(deps.len().saturating_mul(STORE_DEP_RECORD_BYTES))
        .ok_or_else(|| serr(StoreDagErrorKind::LayoutOverflow, "NDEP overflow"))?;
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
    let hdr = parse_npkg_v3_dep_table_header(bytes).map_err(|e| {
        serr(
            StoreDagErrorKind::DepTableInvalid,
            format!("NDEP hdr: {e:?}"),
        )
    })?;
    (0..hdr.dep_count as usize)
        .map(|i| {
            let rec = parse_store_dep_record(
                bytes,
                (NPKG_DEP_TABLE_HEADER_BYTES as usize) + i * STORE_DEP_RECORD_BYTES,
            )
            .map_err(|e| {
                serr(
                    StoreDagErrorKind::DepTableInvalid,
                    format!("NDEP {i}: {e:?}"),
                )
            })?;
            Ok(StoreDepRecord {
                dep_artifact_blake3: contract_id_to_bytes(rec.dep_artifact_blake3),
                dep_abi_id: contract_id_to_bytes(rec.dep_abi_id),
            })
        })
        .collect()
}
fn contract_id_from_bytes(b: &[u8; 32]) -> ContractId256 {
    let w = |i: usize| read_u64_le(b, i).unwrap_or(0);
    ContractId256 {
        w0: w(0),
        w1: w(8),
        w2: w(16),
        w3: w(24),
    }
}
fn contract_id_to_bytes(cid: ContractId256) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, w) in [cid.w0, cid.w1, cid.w2, cid.w3].into_iter().enumerate() {
        out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}
pub fn check_hotswap_deps_survive(
    slot_idx: usize,
    old_b3: &[u8; 32],
    new_b3: &[u8; 32],
    new_deps: &[StoreDepRecord],
    table_b3s: &[[u8; 32]],
) -> Result<(), StoreDepCoreError> {
    check_hotswap_dep_not_evicted(
        slot_idx,
        contract_id_from_bytes(old_b3),
        contract_id_from_bytes(new_b3),
        &new_deps
            .iter()
            .map(|d| contract_id_from_bytes(&d.dep_artifact_blake3))
            .collect::<Vec<_>>(),
        &table_b3s
            .iter()
            .map(contract_id_from_bytes)
            .collect::<Vec<_>>(),
    )
}
pub fn check_cas_node_hotswap_subsumption(
    new_node: &StoreCasNode,
    old_node: &StoreCasNode,
) -> Result<(), StoreDagError> {
    ensure!(
        new_node.isa() == old_node.isa(),
        serr(StoreDagErrorKind::HotswapIsaMismatch, "ISA mismatch")
    );
    check_store_hotswap_subsumption(
        &new_node
            .entries()
            .iter()
            .map(StoreCasEntryView::core_record)
            .collect::<Vec<_>>(),
        &old_node
            .entries()
            .iter()
            .map(StoreCasEntryView::core_record)
            .collect::<Vec<_>>(),
    )
    .map_err(|e| StoreDagError::from_core(e, "CAS hot-swap"))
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
    copy dep_idx: usize,
    copy base_addr: u64,
    copy generation: u64,
    cref node: StoreCasNode,
    copy region: StoreBaseRegion,
});
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArtifactBaseTableCore {
    slots: Vec<BaseTableSlot>,
}
impl ArtifactBaseTableCore {
    pub fn new() -> Self {
        Self { slots: Vec::new() }
    }
    pub fn len(&self) -> usize {
        self.slots.len()
    }
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }
    pub fn slot(&self, dep_idx: usize) -> Option<&BaseTableSlot> {
        self.slots.get(dep_idx)
    }
    pub fn slots(&self) -> &[BaseTableSlot] {
        &self.slots
    }
    fn get_slot(&self, dep_idx: usize) -> Result<&BaseTableSlot, StoreDagError> {
        self.slots.get(dep_idx).ok_or_else(|| {
            serr(
                StoreDagErrorKind::InvalidBaseSlotIndex,
                format!("dep_idx {dep_idx} OOB"),
            )
        })
    }
    fn check_disjoint(
        &self,
        skip: Option<usize>,
        base_addr: u64,
        node: &StoreCasNode,
        label: &str,
    ) -> Result<StoreBaseRegion, StoreDagError> {
        let reg = StoreBaseRegion {
            base_addr,
            code_len: node.code_len(),
            entry_count: node.entry_count(),
        };
        let mut regs: Vec<_> = self
            .slots
            .iter()
            .enumerate()
            .filter(|&(i, _)| skip != Some(i))
            .map(|(_, s)| s.region)
            .collect();
        regs.push(reg);
        validate_base_table_disjoint_wx(&regs).map_err(|e| StoreDagError::from_core(e, label))?;
        Ok(reg)
    }
    pub fn register_node(
        &mut self,
        base_addr: u64,
        node: StoreCasNode,
    ) -> Result<usize, StoreDagError> {
        let region = self.check_disjoint(None, base_addr, &node, "base W^X")?;
        let dep_idx = self.slots.len();
        self.slots.push(BaseTableSlot {
            dep_idx,
            base_addr,
            generation: 1,
            node,
            region,
        });
        Ok(dep_idx)
    }
    pub fn resolve_slot_address(
        &self,
        dep_idx: usize,
        slot_idx: u32,
    ) -> Result<u64, StoreDagError> {
        resolve_base_table_slot_addr(
            &self.slots.iter().map(|s| s.region).collect::<Vec<_>>(),
            dep_idx,
            slot_idx,
        )
        .map_err(|e| StoreDagError::from_core(e, "slot addr"))
    }
    fn commit_hot_swap(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_node: StoreCasNode,
        label: &str,
    ) -> Result<u64, StoreDagError> {
        let old = self.get_slot(dep_idx)?;
        let next_gen = old
            .generation
            .checked_add(1)
            .ok_or_else(|| serr(StoreDagErrorKind::LayoutOverflow, "gen overflow"))?;
        let region = self.check_disjoint(Some(dep_idx), new_base_addr, &new_node, label)?;
        validate_base_table_disjoint_wx(&[old.region, region])
            .map_err(|e| StoreDagError::from_core(e, label))?;
        self.slots[dep_idx] = BaseTableSlot {
            dep_idx,
            base_addr: new_base_addr,
            generation: next_gen,
            node: new_node,
            region,
        };
        Ok(next_gen)
    }
    pub fn hot_swap_node(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_node: StoreCasNode,
    ) -> Result<u64, StoreDagError> {
        check_cas_node_hotswap_subsumption(&new_node, &self.get_slot(dep_idx)?.node)?;
        self.commit_hot_swap(dep_idx, new_base_addr, new_node, "hot-swap")
    }
    pub fn hot_swap_node_subtype(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_node: StoreCasNode,
        old_cid: &[u8; 32],
        new_cid: &[u8; 32],
    ) -> Result<u64, StoreDagError> {
        use StoreDagErrorKind as K;
        let old = self.get_slot(dep_idx)?;
        ensure!(
            new_node.isa() == old.node.isa(),
            serr(K::HotswapIsaMismatch, "subtype ISA mismatch")
        );
        ensure!(
            old.node
                .entries()
                .iter()
                .any(|e| ct_root_eq(&e.contract_id(), old_cid))
                && new_node
                    .entries()
                    .iter()
                    .any(|e| ct_root_eq(&e.contract_id(), new_cid)),
            serr(K::HotswapContractMismatch, "missing subtype contract_id")
        );
        ensure!(
            new_node.entry_count() >= old.node.entry_count(),
            serr(K::HotswapEntryCountShrank, "entry count shrank")
        );
        for (oe, ne) in old.node.entries().iter().zip(new_node.entries()) {
            let exp = if ct_root_eq(&oe.contract_id(), old_cid) {
                new_cid
            } else {
                &oe.contract_id()
            };
            ensure!(
                ct_root_eq(&ne.contract_id(), exp),
                serr(K::HotswapContractMismatch, "subtype contract_id mismatch")
            );
            ensure!(
                (ne.cap_mask() & !oe.cap_mask()) == 0,
                serr(K::HotswapCapEscalation, "subtype cap escalation")
            );
            ensure!(
                ne.stack_bound_bytes() <= oe.stack_bound_bytes(),
                serr(K::HotswapStackWidened, "subtype stack widened")
            );
        }
        self.commit_hot_swap(dep_idx, new_base_addr, new_node, "subtype hot-swap")
    }
    pub fn table_blake3(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(STORE_TABLE_DIGEST_DOMAIN);
        hash_u32(&mut h, self.slots.len() as u32);
        for BaseTableSlot {
            dep_idx,
            base_addr,
            generation,
            node,
            region,
        } in &self.slots
        {
            hash_u32(&mut h, *dep_idx as u32);
            hash_u64(&mut h, *base_addr);
            hash_u64(&mut h, region.code_len);
            hash_u32(&mut h, region.entry_count);
            hash_u32(&mut h, node.isa().wire_id());
            hash_u64(&mut h, *generation);
            h.update(&node.artifact_blake3());
            h.update(&node.code_blake3());
        }
        *h.finalize().as_bytes()
    }
}
