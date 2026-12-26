#![forbid(unsafe_code)]
use crate::{npkg_core::NpkgCoreIsaProfile as Isa, npkg_v3_core::*, recipe::*};
use alloc::format;
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::store_pub::*;
use noble_pcc_elf_core::{
    store_link_core::resolve_base_table_slot_addr,
    tcb_parsers::store_lms_delta_core::store_api as sc,
};
define_kind_error!(StoreDagError, StoreDagErrorKind);
use {
    BaseTableSlot as Bs, StoreCasEntryView as E, StoreCasNode as N, StoreDagError as SE,
    StoreDagErrorKind as K, StoreDepRecord as D,
};
type R<T = ()> = Result<T, SE>;
impl SE {
    pub fn from_core(err: sc::CoreErr, ctx: &str) -> Self {
        Self::new(K::from_core(err), format!("{ctx}: {err:?}"))
    }
}
impl From<sc::CoreErr> for SE {
    fn from(e: sc::CoreErr) -> Self {
        Self::ke(K::from_core(e))
    }
}
impl From<K> for SE {
    fn from(k: K) -> Self {
        Self::ke(k)
    }
}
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
    copy isa: Isa, copy artifact_blake3: B3, copy code_blake3: B3,
    copy code_len: u64, ref deps: [D], ref entries: [E],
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
            Ok(sc::pins(&s.artifact_blake3, &s.code_blake3, s.isa.wire_id(), art, code, isa.map(Isa::wire_id))?)
        };
    }
    adm_ctors!(
        from_npkg_v3_admitted: NpkgV3Admitted<'_>,
        from_npkg_v3_integrity_admitted: NpkgV3IntegrityAdmitted<'_>
    );
    pub fn from_npkg_v3_structural_unadmitted(b: &[u8], deps: V<D>, caps: &[u64]) -> R<Self> {
        enforce_single_executable_container_magic(b)?;
        Self::from_view(
            &verify_npkg_v3_structural_bytes(b).k(K::NpkgV3StructuralInvalid)?,
            false,
            deps,
            caps,
        )
    }
    fn from_view(v: &NpkgV3StructuralView<'_>, adm: B, deps: V<D>, caps: &[u64]) -> R<Self> {
        let pes = v.proof_entries();
        let isa = pes.first().k(K::ZeroEntries)?.isa_profile();
        let img = v.native_exec_image().k(K::NpkgV3StructuralInvalid)?;
        let inp: V<_> = pes
            .iter()
            .map(|p| sc::EntryInp::of(*p.contract_id(), p.rx_bytes().len(), p.stack_bound_bytes()))
            .collect();
        let n = pes.len();
        let (mut recs, mut entries) = (vec![sc::ZREC; n], vec![sc::ZVIEW; n]);
        let b = sc::build_node(
            v.header_blake3(),
            v.proof_table_blake3(),
            img.as_ref(),
            &deps,
            &inp,
            caps,
            isa.wire_id(),
            adm,
            &mut recs,
            &mut entries,
        )?;
        Ok(Self {
            isa,
            artifact_blake3: b.artifact_blake3,
            code_blake3: b.code_blake3,
            code_len: b.witness.code_len(),
            proof_admitted: b.witness.proof_admitted(),
            deps,
            entries,
        })
    }
}
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    Ok(sc::magic_ok(b)?)
}
pub fn compute_store_cas_code_blake3(code: &[u8]) -> B3 {
    sc::code_b3(code)
}
pub fn encode_ndep_table(deps: &[D]) -> R<V<u8>> {
    let mut o = vec![0; sc::ndep_len(deps.len())?];
    let n = sc::ndep_enc(deps, &mut o)?;
    o.truncate(n);
    Ok(o)
}
pub fn decode_ndep_table(b: &[u8]) -> R<V<D>> {
    let mut buf = [sc::ZDEP; STORE_MAX_DEPS as U];
    let n = sc::ndep_dec(b, &mut buf)?;
    Ok(buf[..n].to_vec())
}
pub fn check_hotswap_deps_survive(
    i: U,
    old: &B3,
    new: &B3,
    deps: &[D],
    tbl: &[B3],
) -> Result<(), StoreDepCoreError> {
    sc::deps_survive(i, old, new, deps, tbl)
}
fn hotswap_w(new: &N, old: &N) -> R<sc::StoreWit> {
    let rs = |n: &N| n.entries.iter().map(E::core_record).collect::<V<_>>();
    Ok(sc::hotswap(
        &rs(new),
        &rs(old),
        new.isa.wire_id(),
        old.isa.wire_id(),
        new.code_len,
        new.dep_count(),
        new.proof_admitted,
        old.proof_admitted,
    )?)
}
pub fn check_cas_node_hotswap_subsumption(new: &N, old: &N) -> R {
    hotswap_w(new, old).map(|_| ())
}
sealed_record! {
    pub struct BaseTableSlot(0 copy dep_idx: U, 1 copy base_addr: u64, 2 copy generation: u64, 3 cref node: N, 4 copy region: sc::Reg)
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
        at(i: U) -> R<&Bs> => s.0.get(i).k(K::InvalidBaseSlotIndex);
        regs() -> V<sc::Reg> => s.0.iter().map(|x| x.4).collect();
        pub table_blake3() -> B3 => {
            let inp: V<_> = s.0.iter().map(|Bs(d, b, g, n, r)| {
                sc::SlotInp::of(*d as u32, *b, r.code_len, r.entry_count, n.isa.wire_id(), *g, n.artifact_blake3, n.code_blake3)
            }).collect();
            sc::tbl_b3(&inp)
        };
    }
    pub fn resolve_slot_address(&self, i: U, slot: u32) -> R<u64> {
        Ok(resolve_base_table_slot_addr(&self.regs(), i, slot)?)
    }
    im! {
        mut s;
        commit(i: U, addr: u64, n: N, w: sc::StoreWit) -> R<u64> => {
            let old = s.at(i)?;
            let (gen, reg) = sc::swap_slot(&s.regs(), i, old.2, addr, w.code_len(), w.entry_count())?;
            s.0[i] = Bs(i, addr, gen, n, reg);
            Ok(gen)
        };
        pub register_node(addr: u64, n: N) -> R<U> => {
            let reg = sc::reg_slot(&s.regs(), addr, n.code_len, n.entry_count())?;
            let i = s.0.len();
            s.0.push(Bs(i, addr, 1, n, reg));
            Ok(i)
        };
        pub hot_swap_node(i: U, addr: u64, n: N) -> R<u64> => {
            let w = hotswap_w(&n, &s.at(i)?.3)?;
            s.commit(i, addr, n, w)
        };
        pub hot_swap_node_subtype(i: U, addr: u64, n: N, old_c: &B3, new_c: &B3) -> R<u64> => {
            let old = &s.at(i)?.3;
            let w = sc::subtype_swap(&n.entries, &old.entries, n.isa.wire_id(), old.isa.wire_id(), old_c, new_c, n.code_len, n.dep_count(), n.proof_admitted)?;
            s.commit(i, addr, n, w)
        };
    }
}
