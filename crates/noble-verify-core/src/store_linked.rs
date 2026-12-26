#![forbid(unsafe_code)]
use crate::{
    npkg_core::NpkgCoreIsaProfile as Isa, npkg_v3_core::*, option_b_dag::t::*,
    pqc_lms::ct_root_eq as ceq, recipe::*,
};
use alloc::format;
pub use noble_pcc_elf_core::store_link_core::{
    validate_store_dep_graph_acyclic, StoreDepCoreError, STORE_DEP_RECORD_BYTES, STORE_MAX_DEPS,
    STORE_MAX_ENTRIES,
};
use noble_pcc_elf_core::{
    elf64_loader::read_u64_le, npkg_header_core::*, store_link_core::*,
    tcb_parsers::linked_admission_core::verify_store_hotswap_subsumption_policy,
};
pub const STORE_CAS_CODE_DIGEST_DOMAIN: &[u8] = b"noble-store-cas-code/v1\0";
pub const STORE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-store-base-table/v1\0";
pub_err_codes!(E_SECONDARY_CONTAINER_FORBIDDEN);
const HDR: U = NPKG_DEP_TABLE_HEADER_BYTES as U;
const DR: U = STORE_DEP_RECORD_BYTES;
const _: () = assert!(
    STORE_DEP_RECORD_BYTES == NPKG_DEP_RECORD_BYTES as U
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
define_kind_error!(StoreDagError, StoreDagErrorKind);
use {
    BaseTableSlot as Bs, StoreCasEntryView as E, StoreCasNode as N, StoreDagError as SE,
    StoreDagErrorKind as K, StoreDepRecord as D,
};
type R<T = ()> = Result<T, SE>;
impl SE {
    pub fn from_core(err: StoreDagCoreError, ctx: &str) -> Self {
        Self::new(K::from_core(err), format!("{ctx}: {err:?}"))
    }
}
fn fc(l: &str) -> impl FnOnce(StoreDagCoreError) -> SE + '_ {
    move |e| SE::from_core(e, l)
}
pub_structs! {
    #[derive(Copy)]
    pub struct StoreDepRecord {
        dep_artifact_blake3: B3,
        dep_abi_id: B3,
    }
}
sealed_record! {
    #[derive(Copy)]
    pub struct StoreCasEntryView(
        0 copy contract_id: B3,
        1 copy core_record: StoreCasEntryRecord,
    )
}
delegate_getters!(StoreCasEntryView => 1 {
    copy slot_index: u32,
    copy body_offset: u32,
    copy body_len: u32,
    copy stack_bound_bytes: u32,
    copy cap_mask: u64,
});
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = StoreCasNode { isa: todo!(), artifact_blake3: [0; 32], code_blake3: [0; 32], code_len: 1, proof_admitted: true, deps: vec![], entries: vec![] };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreCasNode {
    isa: Isa,
    artifact_blake3: [u8; 32],
    code_blake3: B3,
    code_len: u64,
    proof_admitted: bool,
    deps: V<D>,
    entries: V<E>,
}
impl_getters!(StoreCasNode {
    copy isa: Isa,
    copy artifact_blake3: B3,
    copy code_blake3: B3,
    copy code_len: u64,
    ref deps: [D],
    ref entries: [E],
});
macro_rules! adm_ctors {
    ($($f:ident : $t:ty),+) => {
        $(pub fn $f(a: &$t, deps: V<D>, caps: &[u64]) -> R<Self> {
            Self::from_view(a.view().structure(), true, deps, caps)
        })+
    };
}
impl N {
    cim!(s; pub is_proof_admitted() -> B => s.proof_admitted);
    im! {
        s;
        pub entry_count() -> u32 => s.entries.len() as u32;
        pub dep_count() -> u32 => s.deps.len() as u32;
        pub verify_pins(art: O<&B3>, code: O<&B3>, isa: O<Isa>) -> R => {
            use K::*;
            ck!(art.is_none_or(|e| ceq(&s.artifact_blake3, e)), ArtifactPinMismatch);
            ck!(code.is_none_or(|e| ceq(&s.code_blake3, e)), CodePinMismatch);
            ck!(isa.is_none_or(|e| s.isa == e), IsaPinMismatch);
            Ok(())
        };
    }
    adm_ctors!(
        from_npkg_v3_admitted: NpkgV3Admitted<'_>,
        from_npkg_v3_integrity_admitted: NpkgV3IntegrityAdmitted<'_>
    );
    pub fn from_npkg_v3_structural_unadmitted(b: &[u8], deps: V<D>, caps: &[u64]) -> R<Self> {
        enforce_single_executable_container_magic(b)?;
        Self::from_view(
            &verify_npkg_v3_structural_bytes(b).ek(K::NpkgV3StructuralInvalid)?,
            false,
            deps,
            caps,
        )
    }
    fn from_view(v: &NpkgV3StructuralView<'_>, adm: B, deps: V<D>, caps: &[u64]) -> R<Self> {
        use K::*;
        let pes = v.proof_entries();
        ck!(deps.len() <= STORE_MAX_DEPS as U, DepCountExceedsMax);
        ck!(!pes.is_empty(), ZeroEntries);
        ck!(pes.len() <= STORE_MAX_ENTRIES as U, EntryCountExceedsMax);
        let img = v.native_exec_image().ek(NpkgV3StructuralInvalid)?;
        let code_len = (img.len() as u64).max((pes.len() as u64).saturating_mul(8));
        let ce: V<_> = pes
            .iter()
            .enumerate()
            .map(|(i, p)| {
                Ok(StoreCasEntryRecord {
                    contract_id: cid_from(p.contract_id()),
                    slot_index: i as u32,
                    body_offset: 0,
                    body_len: u32::try_from(p.rx_bytes().len()).ek(LayoutOverflow)?,
                    stack_bound_bytes: p.stack_bound_bytes(),
                    cap_mask: caps.get(i).copied().unwrap_or(0),
                })
            })
            .collect::<R<_>>()?;
        validate_store_contract_ids_unique(&ce).map_err(fc("cid"))?;
        let ndep = encode_ndep_table(&deps)?;
        Ok(Self {
            isa: pes[0].isa_profile(),
            artifact_blake3: blake3_slices(&[
                b"noble-store-cas-node/v1\0",
                v.header_blake3(),
                v.proof_table_blake3(),
                &ndep,
            ]),
            code_blake3: compute_store_cas_code_blake3(img.as_ref()),
            code_len,
            proof_admitted: adm,
            deps,
            entries: pes
                .iter()
                .zip(ce)
                .map(|(p, r)| E(*p.contract_id(), r))
                .collect(),
        })
    }
}
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    validate_single_executable_container_magic(b).map_err(|e| {
        SE::ke(match e {
            NpkgV3CoreError::SecondaryContainerForbidden => K::SecondaryContainerForbidden,
            _ => K::NpkgV3StructuralInvalid,
        })
    })
}
pub fn compute_store_cas_code_blake3(code: &[u8]) -> B3 {
    blake3_slices(&[STORE_CAS_CODE_DIGEST_DOMAIN, code])
}
pub fn encode_ndep_table(deps: &[D]) -> R<V<u8>> {
    use K::*;
    ck!(deps.len() <= STORE_MAX_DEPS as U, DepCountExceedsMax);
    let tot = HDR
        .checked_add(deps.len().saturating_mul(DR))
        .ek(LayoutOverflow)?;
    let mut o = V::with_capacity(tot);
    for s in [
        &NPKG_DEP_TABLE_MAGIC[..],
        &(deps.len() as u32).to_le_bytes(),
        &[0; 4],
    ] {
        o.extend_from_slice(s);
    }
    for d in deps {
        o.extend_from_slice(&d.dep_artifact_blake3);
        o.extend_from_slice(&d.dep_abi_id);
    }
    Ok(o)
}
pub fn decode_ndep_table(b: &[u8]) -> R<V<D>> {
    use K::DepTableInvalid as E_;
    let hdr = parse_npkg_v3_dep_table_header(b).ek(E_)?;
    (0..hdr.dep_count as U)
        .map(|i| {
            let r = parse_store_dep_record(b, HDR + i * DR).ek(E_)?;
            Ok(D {
                dep_artifact_blake3: cid_to(r.dep_artifact_blake3),
                dep_abi_id: cid_to(r.dep_abi_id),
            })
        })
        .collect()
}
fn cid_from(b: &B3) -> ContractId256 {
    let w = |i| read_u64_le(b, i).unwrap_or(0);
    ContractId256 {
        w0: w(0),
        w1: w(8),
        w2: w(16),
        w3: w(24),
    }
}
fn cid_to(c: ContractId256) -> B3 {
    let mut o = [0u8; 32];
    for (i, w) in [c.w0, c.w1, c.w2, c.w3].into_iter().enumerate() {
        o[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    o
}
pub fn check_hotswap_deps_survive(
    i: U,
    old: &B3,
    new: &B3,
    deps: &[D],
    tbl: &[B3],
) -> Result<(), StoreDepCoreError> {
    check_hotswap_dep_not_evicted(
        i,
        cid_from(old),
        cid_from(new),
        &deps
            .iter()
            .map(|d| cid_from(&d.dep_artifact_blake3))
            .collect::<V<_>>(),
        &tbl.iter().map(cid_from).collect::<V<_>>(),
    )
}
pub fn check_cas_node_hotswap_subsumption(new: &N, old: &N) -> R {
    ck!(new.isa == old.isa, K::HotswapIsaMismatch);
    let recs = |n: &N| n.entries.iter().map(|e| e.1).collect::<V<_>>();
    check_store_hotswap_subsumption(&recs(new), &recs(old)).map_err(fc("swap"))?;
    let max_st = |n: &N| {
        n.entries
            .iter()
            .map(|e| e.1.stack_bound_bytes)
            .max()
            .unwrap_or(0)
    };
    let _w = verify_store_hotswap_subsumption_policy(
        new.isa == old.isa,
        0,
        1,
        max_st(old).into(),
        max_st(new).into(),
        0,
        0,
        new.proof_admitted || !old.proof_admitted,
    )
    .map_err(|_| SE::new(K::HotswapStackWidened, "verus hotswap subsumption"))?;
    Ok(())
}
sealed_record! {
    pub struct BaseTableSlot(
        0 copy dep_idx: U,
        1 copy base_addr: u64,
        2 copy generation: u64,
        3 cref node: N,
        4 copy region: StoreBaseRegion,
    )
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArtifactBaseTableCore(V<Bs>);
impl ArtifactBaseTableCore {
    pub fn new() -> Self {
        Self(V::new())
    }
    im! {
        s;
        pub len() -> U => s.0.len();
        pub is_empty() -> B => s.0.is_empty();
        pub slot(i: U) -> O<&Bs> => s.0.get(i);
        pub slots() -> &[Bs] => &s.0;
        get_slot(i: U) -> R<&Bs> => s.0.get(i).ek(K::InvalidBaseSlotIndex);
        regions(skip: O<U>) -> V<StoreBaseRegion> => s.0.iter().enumerate().filter_map(|(i, x)| (skip != Some(i)).then_some(x.4)).collect();
        pub table_blake3() -> B3 => {
            let mut h = H::raw(STORE_TABLE_DIGEST_DOMAIN);
            h.u32(s.0.len() as u32);
            for Bs(di, ba, gn, n, rg) in &s.0 {
                h.u32(*di as u32).u64s(&[*ba, rg.code_len]).u32(rg.entry_count)
                    .u32(n.isa.wire_id()).u64(*gn).bs(&[&n.artifact_blake3, &n.code_blake3]);
            }
            h.fin()
        };
        check_disjoint(skip: O<U>, addr: u64, n: &N, l: &str) -> R<StoreBaseRegion> => {
            let reg = StoreBaseRegion { base_addr: addr, code_len: n.code_len, entry_count: n.entry_count() };
            let mut rs = s.regions(skip);
            rs.push(reg);
            validate_base_table_disjoint_wx(&rs).map_err(fc(l))?;
            Ok(reg)
        };
        pub resolve_slot_address(i: U, slot: u32) -> R<u64> => {
            resolve_base_table_slot_addr(&s.regions(None), i, slot).map_err(fc("slot"))
        };
    }
    im! {
        mut s;
        commit_swap(i: U, addr: u64, n: N, l: &str) -> R<u64> => {
            let old = s.get_slot(i)?;
            let gen = old.2.checked_add(1).ek(K::LayoutOverflow)?;
            let reg = s.check_disjoint(Some(i), addr, &n, l)?;
            validate_base_table_disjoint_wx(&[old.4, reg]).map_err(fc(l))?;
            s.0[i] = Bs(i, addr, gen, n, reg);
            Ok(gen)
        };
        pub register_node(addr: u64, n: N) -> R<U> => {
            let rg = s.check_disjoint(None, addr, &n, "wx")?;
            let i = s.0.len();
            s.0.push(Bs(i, addr, 1, n, rg));
            Ok(i)
        };
        pub hot_swap_node(i: U, addr: u64, n: N) -> R<u64> => {
            check_cas_node_hotswap_subsumption(&n, &s.get_slot(i)?.3)?;
            s.commit_swap(i, addr, n, "swap")
        };
        pub hot_swap_node_subtype(i: U, addr: u64, n: N, old_c: &B3, new_c: &B3) -> R<u64> => {
            use K::*;
            let old = &s.get_slot(i)?.3;
            let (oe, ne) = (&old.entries, &n.entries);
            ck!(n.isa == old.isa, HotswapIsaMismatch);
            let has = |es: &[E], c| es.iter().any(|e| ceq(&e.0, c));
            ck!(has(oe, old_c) && has(ne, new_c), HotswapContractMismatch);
            ck!(ne.len() >= oe.len(), HotswapEntryCountShrank);
            for (o, e) in oe.iter().zip(ne) {
                let exp = if ceq(&o.0, old_c) { new_c } else { &o.0 };
                ck!(ceq(&e.0, exp), HotswapContractMismatch);
                ck!((e.1.cap_mask & !o.1.cap_mask) == 0, HotswapCapEscalation);
                ck!(e.1.stack_bound_bytes <= o.1.stack_bound_bytes, HotswapStackWidened);
            }
            s.commit_swap(i, addr, n, "sub")
        };
    }
}
