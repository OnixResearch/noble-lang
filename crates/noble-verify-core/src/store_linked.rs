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
macro_rules! store_dag_kinds {
    (core { $($cv:ident => $cc:literal),+ $(,)? } extra { $($ev:ident => $ec:literal),+ $(,)? }) => {
        define_kind_enum!(StoreDagErrorKind {
            SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
            $($ev => concat!("E_STORE_DAG_", $ec),)+
            $($cv => concat!("E_STORE_DAG_", $cc),)+
        });
        impl StoreDagErrorKind {
            pub const fn from_core(err: StoreDagCoreError) -> Self {
                match err { $(StoreDagCoreError::$cv => Self::$cv,)+ }
            }
        }
    };
}
store_dag_kinds! {
    core {
        ZeroEntries => "ZERO_ENTRIES",
        EntryCountExceedsMax => "ENTRY_COUNT_EXCEEDS_MAX",
        CodeTooShortForTrampolines => "CODE_TOO_SHORT",
        BodyBeforeTrampolines => "BODY_BEFORE_TRAMPOLINES",
        BadBodyAlignment => "BAD_BODY_ALIGNMENT",
        DuplicateContractId => "DUPLICATE_CONTRACT_ID",
        TrampolineOutOfBounds => "TRAMPOLINE_OOB",
        BadTrampolineOpcode => "BAD_TRAMPOLINE_OPCODE",
        TrampolineTargetMismatch => "TRAMPOLINE_TARGET_MISMATCH",
        BadTrampolinePadding => "BAD_TRAMPOLINE_PADDING",
        TrampolineDisplacementOverflow => "TRAMPOLINE_DISP_OVERFLOW",
        BaseTableExceedsMax => "BASE_TABLE_FULL",
        NullOrEmptyBaseRegion => "NULL_OR_EMPTY_BASE",
        UnalignedBaseAddress => "UNALIGNED_BASE",
        BaseRegionOverflow => "BASE_OVERFLOW",
        BaseRegionsOverlap => "BASE_OVERLAP",
        InvalidBaseSlotIndex => "INVALID_BASE_SLOT",
        InvalidEntrySlotIndex => "INVALID_ENTRY_SLOT",
        SlotAddressOverflow => "SLOT_ADDR_OVERFLOW",
        HotswapEntryCountShrank => "HOTSWAP_ENTRY_COUNT_SHRANK",
        HotswapContractMismatch => "HOTSWAP_CONTRACT_MISMATCH",
        HotswapCapEscalation => "HOTSWAP_CAP_ESCALATION",
        HotswapStackWidened => "HOTSWAP_STACK_WIDENED",
    }
    extra {
        NpkgV3StructuralInvalid => "NPKG_V3_INVALID",
        UnadmittedNodeForbidden => "UNADMITTED_NODE_FORBIDDEN",
        DepTableInvalid => "NDEP_INVALID",
        DepCountExceedsMax => "DEP_COUNT_EXCEEDS_MAX",
        HotswapIsaMismatch => "HOTSWAP_ISA_MISMATCH",
        ArtifactPinMismatch => "ARTIFACT_PIN_MISMATCH",
        CodePinMismatch => "CODE_PIN_MISMATCH",
        IsaPinMismatch => "ISA_PIN_MISMATCH",
        LayoutOverflow => "LAYOUT_OVERFLOW",
    }
}
use StoreDagError as SE;
use StoreDagErrorKind as K;
define_kind_error!(StoreDagError, StoreDagErrorKind);
impl StoreDagError {
    pub fn from_core(err: StoreDagCoreError, ctx: &str) -> Self {
        Self::new(K::from_core(err), format!("{ctx}: {err:?}"))
    }
}
#[inline]
fn serr(k: K, m: impl Into<alloc::string::String>) -> SE {
    SE::new(k, m)
}
macro_rules! schk {
    ($cond:expr, $k:expr, $m:expr) => {
        ensure!($cond, serr($k, $m))
    };
}
pub_structs! {
    #[derive(Copy)]
    pub struct StoreDepRecord {
        dep_artifact_blake3: [u8; 32],
        dep_abi_id: [u8; 32],
    }
}
sealed_record! {
    #[derive(Copy)]
    pub struct StoreCasEntryView {
        copy contract_id: [u8; 32],
        copy core_record: StoreCasEntryRecord,
    }
}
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
macro_rules! admitted_ctors {
    ($($fn_name:ident : $ty:ty),+ $(,)?) => {
        $(pub fn $fn_name(a: &$ty, deps: Vec<StoreDepRecord>, caps: &[u64]) -> Result<Self, SE> {
            Self::from_view(a.view().structure(), true, deps, caps)
        })+
    };
}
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
    admitted_ctors!(
        from_npkg_v3_admitted: NpkgV3Admitted<'_>,
        from_npkg_v3_integrity_admitted: NpkgV3IntegrityAdmitted<'_>,
    );
    pub fn from_npkg_v3_structural_unadmitted(
        bytes: &[u8],
        deps: Vec<StoreDepRecord>,
        caps: &[u64],
    ) -> Result<Self, SE> {
        enforce_single_executable_container_magic(bytes)?;
        let v = verify_npkg_v3_structural_bytes(bytes)
            .map_err(|e| serr(K::NpkgV3StructuralInvalid, format!("v3: {e}")))?;
        Self::from_view(&v, false, deps, caps)
    }
    fn from_view(
        view: &NpkgV3StructuralView<'_>,
        proof_admitted: bool,
        deps: Vec<StoreDepRecord>,
        caps: &[u64],
    ) -> Result<Self, SE> {
        let pes = view.proof_entries();
        schk!(
            deps.len() <= STORE_MAX_DEPS as usize,
            K::DepCountExceedsMax,
            "deps"
        );
        schk!(!pes.is_empty(), K::ZeroEntries, "zero");
        schk!(
            pes.len() <= STORE_MAX_ENTRIES as usize,
            K::EntryCountExceedsMax,
            "entries"
        );
        let img = view
            .native_exec_image()
            .map_err(|e| serr(K::NpkgV3StructuralInvalid, format!("exec: {e}")))?;
        let code_len = (img.len() as u64)
            .max((pes.len() as u64).saturating_mul(STORE_TRAMPOLINE_STRIDE as u64));
        let (mut entries, mut core_entries) =
            (Vec::with_capacity(pes.len()), Vec::with_capacity(pes.len()));
        for (i, pe) in pes.iter().enumerate() {
            let cid = *pe.contract_id();
            let rec = StoreCasEntryRecord {
                contract_id: cid_from(&cid),
                slot_index: i as u32,
                body_offset: 0,
                body_len: u32::try_from(pe.rx_bytes().len())
                    .map_err(|_| serr(K::LayoutOverflow, "rx"))?,
                stack_bound_bytes: pe.stack_bound_bytes(),
                cap_mask: caps.get(i).copied().unwrap_or(0),
            };
            core_entries.push(rec);
            entries.push(StoreCasEntryView {
                contract_id: cid,
                core_record: rec,
            });
        }
        validate_store_contract_ids_unique(&core_entries).map_err(|e| SE::from_core(e, "cid"))?;
        let ndep = encode_ndep_table(&deps)?;
        Ok(Self {
            isa: pes[0].isa_profile(),
            artifact_blake3: blake3_slices(&[
                &b"noble-store-cas-node/v1\0"[..],
                view.header_blake3(),
                view.proof_table_blake3(),
                &ndep,
            ]),
            code_blake3: compute_store_cas_code_blake3(img.as_ref()),
            code_len,
            proof_admitted,
            deps,
            entries,
        })
    }
    pub fn verify_pins(
        &self,
        art: Option<&[u8; 32]>,
        code: Option<&[u8; 32]>,
        isa: Option<NpkgCoreIsaProfile>,
    ) -> Result<(), SE> {
        schk!(
            art.is_none_or(|e| ct_root_eq(&self.artifact_blake3, e)),
            K::ArtifactPinMismatch,
            "art"
        );
        schk!(
            code.is_none_or(|e| ct_root_eq(&self.code_blake3, e)),
            K::CodePinMismatch,
            "code"
        );
        schk!(isa.is_none_or(|e| self.isa == e), K::IsaPinMismatch, "ISA");
        Ok(())
    }
}
fn magic_err(e: NpkgV3CoreError) -> K {
    match e {
        NpkgV3CoreError::SecondaryContainerForbidden => K::SecondaryContainerForbidden,
        _ => K::NpkgV3StructuralInvalid,
    }
}
pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), SE> {
    validate_single_executable_container_magic(bytes)
        .map_err(|e| serr(magic_err(e), format!("container: {e:?}")))
}
pub fn compute_store_cas_code_blake3(code_bytes: &[u8]) -> [u8; 32] {
    blake3_slices(&[STORE_CAS_CODE_DIGEST_DOMAIN, code_bytes])
}
pub fn encode_ndep_table(deps: &[StoreDepRecord]) -> Result<Vec<u8>, SE> {
    schk!(
        deps.len() <= STORE_MAX_DEPS as usize,
        K::DepCountExceedsMax,
        "NDEP"
    );
    let total = (NPKG_DEP_TABLE_HEADER_BYTES as usize)
        .checked_add(deps.len().saturating_mul(STORE_DEP_RECORD_BYTES))
        .ok_or_else(|| serr(K::LayoutOverflow, "NDEP"))?;
    let mut o = Vec::with_capacity(total);
    for s in [
        &NPKG_DEP_TABLE_MAGIC[..],
        &(deps.len() as u32).to_le_bytes(),
        &0u32.to_le_bytes(),
    ] {
        o.extend_from_slice(s);
    }
    for d in deps {
        o.extend_from_slice(&d.dep_artifact_blake3);
        o.extend_from_slice(&d.dep_abi_id);
    }
    Ok(o)
}
pub fn decode_ndep_table(bytes: &[u8]) -> Result<Vec<StoreDepRecord>, SE> {
    let derr = |m| serr(K::DepTableInvalid, m);
    let hdr = parse_npkg_v3_dep_table_header(bytes).map_err(|e| derr(format!("hdr: {e:?}")))?;
    (0..hdr.dep_count as usize)
        .map(|i| {
            let r = parse_store_dep_record(
                bytes,
                (NPKG_DEP_TABLE_HEADER_BYTES as usize) + i * STORE_DEP_RECORD_BYTES,
            )
            .map_err(|e| derr(format!("rec {i}: {e:?}")))?;
            Ok(StoreDepRecord {
                dep_artifact_blake3: cid_to(r.dep_artifact_blake3),
                dep_abi_id: cid_to(r.dep_abi_id),
            })
        })
        .collect()
}
fn cid_from(b: &[u8; 32]) -> ContractId256 {
    let w = |i| read_u64_le(b, i).unwrap_or(0);
    ContractId256 {
        w0: w(0),
        w1: w(8),
        w2: w(16),
        w3: w(24),
    }
}
fn cid_to(c: ContractId256) -> [u8; 32] {
    let mut o = [0u8; 32];
    for (i, w) in [c.w0, c.w1, c.w2, c.w3].into_iter().enumerate() {
        o[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    o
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
        cid_from(old_b3),
        cid_from(new_b3),
        &new_deps
            .iter()
            .map(|d| cid_from(&d.dep_artifact_blake3))
            .collect::<Vec<_>>(),
        &table_b3s.iter().map(cid_from).collect::<Vec<_>>(),
    )
}
pub fn check_cas_node_hotswap_subsumption(
    new_node: &StoreCasNode,
    old_node: &StoreCasNode,
) -> Result<(), SE> {
    schk!(
        new_node.isa() == old_node.isa(),
        K::HotswapIsaMismatch,
        "ISA"
    );
    let recs = |n: &StoreCasNode| {
        n.entries()
            .iter()
            .map(StoreCasEntryView::core_record)
            .collect::<Vec<_>>()
    };
    check_store_hotswap_subsumption(&recs(new_node), &recs(old_node))
        .map_err(|e| SE::from_core(e, "CAS hot-swap"))
}
sealed_record! {
    pub struct BaseTableSlot {
        copy dep_idx: usize,
        copy base_addr: u64,
        copy generation: u64,
        cref node: StoreCasNode,
        copy region: StoreBaseRegion,
    }
}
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
    pub fn slot(&self, i: usize) -> Option<&BaseTableSlot> {
        self.slots.get(i)
    }
    pub fn slots(&self) -> &[BaseTableSlot] {
        &self.slots
    }
    fn get_slot(&self, i: usize) -> Result<&BaseTableSlot, SE> {
        self.slots
            .get(i)
            .ok_or_else(|| serr(K::InvalidBaseSlotIndex, format!("dep_idx {i}")))
    }
    fn regions(&self, skip: Option<usize>) -> Vec<StoreBaseRegion> {
        self.slots
            .iter()
            .enumerate()
            .filter(|&(i, _)| skip != Some(i))
            .map(|(_, s)| s.region)
            .collect()
    }
    fn check_disjoint(
        &self,
        skip: Option<usize>,
        base_addr: u64,
        node: &StoreCasNode,
        lbl: &str,
    ) -> Result<StoreBaseRegion, SE> {
        let reg = StoreBaseRegion {
            base_addr,
            code_len: node.code_len(),
            entry_count: node.entry_count(),
        };
        let mut regs = self.regions(skip);
        regs.push(reg);
        validate_base_table_disjoint_wx(&regs).map_err(|e| SE::from_core(e, lbl))?;
        Ok(reg)
    }
    pub fn register_node(&mut self, base_addr: u64, node: StoreCasNode) -> Result<usize, SE> {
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
    pub fn resolve_slot_address(&self, dep_idx: usize, slot_idx: u32) -> Result<u64, SE> {
        resolve_base_table_slot_addr(&self.regions(None), dep_idx, slot_idx)
            .map_err(|e| SE::from_core(e, "slot"))
    }
    fn commit_swap(
        &mut self,
        dep_idx: usize,
        base_addr: u64,
        node: StoreCasNode,
        lbl: &str,
    ) -> Result<u64, SE> {
        let old = self.get_slot(dep_idx)?;
        let generation = old
            .generation
            .checked_add(1)
            .ok_or_else(|| serr(K::LayoutOverflow, "gen"))?;
        let region = self.check_disjoint(Some(dep_idx), base_addr, &node, lbl)?;
        validate_base_table_disjoint_wx(&[old.region, region])
            .map_err(|e| SE::from_core(e, lbl))?;
        self.slots[dep_idx] = BaseTableSlot {
            dep_idx,
            base_addr,
            generation,
            node,
            region,
        };
        Ok(generation)
    }
    pub fn hot_swap_node(&mut self, i: usize, addr: u64, node: StoreCasNode) -> Result<u64, SE> {
        check_cas_node_hotswap_subsumption(&node, &self.get_slot(i)?.node)?;
        self.commit_swap(i, addr, node, "hot-swap")
    }
    pub fn hot_swap_node_subtype(
        &mut self,
        i: usize,
        addr: u64,
        node: StoreCasNode,
        old_cid: &[u8; 32],
        new_cid: &[u8; 32],
    ) -> Result<u64, SE> {
        let old = &self.get_slot(i)?.node;
        schk!(node.isa() == old.isa(), K::HotswapIsaMismatch, "ISA");
        let has = |n: &StoreCasNode, c| n.entries().iter().any(|e| ct_root_eq(&e.contract_id(), c));
        schk!(
            has(old, old_cid) && has(&node, new_cid),
            K::HotswapContractMismatch,
            "cid"
        );
        schk!(
            node.entry_count() >= old.entry_count(),
            K::HotswapEntryCountShrank,
            "shrank"
        );
        for (oe, ne) in old.entries().iter().zip(node.entries()) {
            let exp = if ct_root_eq(&oe.contract_id(), old_cid) {
                new_cid
            } else {
                &oe.contract_id()
            };
            schk!(
                ct_root_eq(&ne.contract_id(), exp),
                K::HotswapContractMismatch,
                "cid"
            );
            schk!(
                (ne.cap_mask() & !oe.cap_mask()) == 0,
                K::HotswapCapEscalation,
                "cap"
            );
            schk!(
                ne.stack_bound_bytes() <= oe.stack_bound_bytes(),
                K::HotswapStackWidened,
                "stack"
            );
        }
        self.commit_swap(i, addr, node, "subtype")
    }
    pub fn table_blake3(&self) -> [u8; 32] {
        let mut h = H::raw(STORE_TABLE_DIGEST_DOMAIN);
        h.u32(self.slots.len() as u32);
        for BaseTableSlot {
            dep_idx,
            base_addr,
            generation,
            node,
            region,
        } in &self.slots
        {
            h.u32(*dep_idx as u32)
                .u64s(&[*base_addr, region.code_len])
                .u32(region.entry_count)
                .u32(node.isa().wire_id())
                .u64(*generation)
                .bs(&[&node.artifact_blake3(), &node.code_blake3()]);
        }
        h.fin()
    }
}
