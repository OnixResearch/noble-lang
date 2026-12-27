#![forbid(unsafe_code)]
use crate::{npkg_core::NpkgCoreIsaProfile as Isa, npkg_v3_core::*, recipe::*};
use alloc::borrow::Cow;
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::store_pub::*;
use noble_pcc_elf_core::{
    store_link_core::{resolve_base_table_slot_addr, ContractId256, StoreCasEntryRecord as Rec},
    tcb_parsers::store_lms_delta_core::store_api as sc,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
define_kind_error!(@v StoreDagError, StoreDagErrorKind);
use {
    BaseTableSlot as Bs, StoreCasEntryView as E, StoreCasNode as N, StoreDagError as SE,
    StoreDagErrorKind as K, StoreDepRecord as D,
};
type R<T = ()> = Result<T, SE>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_core(err: sc::CoreErr, ctx: &str) -> Self {
        Self::new(K::from_core(err), ctx)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<sc::CoreErr> for SE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: sc::CoreErr) -> Self {
        Self::ke(K::from_core(e))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<K> for SE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(k: K) -> Self {
        Self::ke(k)
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<sc::CoreErr> for SE {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(v: sc::CoreErr) -> Self {
        arbitrary()
    }
}
impl vstd::std_specs::convert::FromSpecImpl<K> for SE {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(v: K) -> Self {
        arbitrary()
    }
}
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = StoreCasNode { isa: todo!(), artifact_blake3: [0; 32], code_blake3: [0; 32], code_len: 1, proof_admitted: true, deps: vec![], entries: vec![] };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
impl_getters!(@v StoreCasNode {
    copy isa: Isa, copy artifact_blake3: B3, copy code_blake3: B3,
    copy code_len: u64, ref deps: [D], ref entries: [E],
});
macro_rules! adm_ctors {
    ($($f:ident : $t:ty),+) => {
        $(#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
        pub fn $f(a: &$t, deps: V<D>, caps: &[u64]) -> R<Self> {
            Self::from_view(a.view().structure(), true, deps, caps)
        })+
    };
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl N {
    cim!(@v s; pub is_proof_admitted() -> B => s.proof_admitted);
    im! {
        @v s;
        pub entry_count() -> u32 => s.entries.len() as u32;
        pub dep_count() -> u32 => s.deps.len() as u32;
        pub verify_pins(art: O<&B3>, code: O<&B3>, isa: O<Isa>) -> R => {
            let exp = match isa { Some(i) => Some(i.wire_id()), None => None };
            Ok(sc::pins(&s.artifact_blake3, &s.code_blake3, s.isa.wire_id(), art, code, exp)?)
        };
    }
    adm_ctors!(
        from_npkg_v3_admitted: NpkgV3Admitted<'_>,
        from_npkg_v3_integrity_admitted: NpkgV3IntegrityAdmitted<'_>
    );
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_npkg_v3_structural_unadmitted(b: &[u8], deps: V<D>, caps: &[u64]) -> R<Self> {
        enforce_single_executable_container_magic(b)?;
        Self::from_view(
            &verify_npkg_v3_structural_bytes(b).k(K::NpkgV3StructuralInvalid)?,
            false,
            deps,
            caps,
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_view(v: &NpkgV3StructuralView<'_>, adm: B, deps: V<D>, caps: &[u64]) -> R<Self> {
        let pes = v.proof_entries();
        if pes.is_empty() {
            return Err(SE::ke(K::ZeroEntries));
        }
        let isa = pes[0].isa_profile();
        let img = v.native_exec_image().k(K::NpkgV3StructuralInvalid)?;
        let img_sl: &[u8] = match &img {
            Cow::Borrowed(sl) => sl,
            Cow::Owned(v) => v.as_slice(),
        };
        let (mut inp, mut i) = (V::new(), 0);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= pes@.len(), decreases pes@.len() - i))]
        while i < pes.len() {
            let p = &pes[i];
            inp.push(sc::EntryInp::of(
                *p.contract_id(),
                p.rx_bytes().len(),
                p.stack_bound_bytes(),
            ));
            i = i + 1;
        }
        let (hb3, pb3) = (v.header_blake3(), v.proof_table_blake3());
        Self::from_parts(isa, [hb3, pb3], img_sl, adm, deps, &inp, caps)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_parts(
        isa: Isa,
        h: [&B3; 2],
        img: &[u8],
        adm: B,
        deps: V<D>,
        inp: &[sc::EntryInp],
        caps: &[u64],
    ) -> R<Self> {
        let n = inp.len();
        let (mut recs, mut entries) = (
            vec![zrec(); n],
            vec![E::from_verified_parts([0; 32], zrec()); n],
        );
        let b = sc::build_node(
            h[0],
            h[1],
            img,
            &deps,
            inp,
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn zrec() -> Rec {
    let contract_id = ContractId256 {
        w0: 0,
        w1: 0,
        w2: 0,
        w3: 0,
    };
    Rec {
        contract_id,
        slot_index: 0,
        body_offset: 0,
        body_len: 0,
        stack_bound_bytes: 0,
        cap_mask: 0,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    Ok(sc::magic_ok(b)?)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_store_cas_code_blake3(code: &[u8]) -> B3 {
    sc::code_b3(code)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_ndep_table(deps: &[D]) -> R<V<u8>> {
    let mut o = vec![0; sc::ndep_len(deps.len())?];
    let n = sc::ndep_enc(deps, &mut o)?;
    o.truncate(n);
    Ok(o)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_ndep_table(b: &[u8]) -> R<V<D>> {
    let z = D {
        dep_artifact_blake3: [0; 32],
        dep_abi_id: [0; 32],
    };
    let mut buf = [z; STORE_MAX_DEPS as U];
    let n = sc::ndep_dec(b, &mut buf)?;
    let (mut out, mut i) = (V::new(), 0);
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, n <= buf@.len(), decreases n - i))]
    while i < n {
        out.push(buf[i]);
        i = i + 1;
    }
    Ok(out)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_hotswap_deps_survive(
    i: U,
    old: &B3,
    new: &B3,
    deps: &[D],
    tbl: &[B3],
) -> Result<(), StoreDepCoreError> {
    sc::deps_survive(i, old, new, deps, tbl)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn core_records(es: &[E]) -> V<Rec> {
    let (mut out, mut i) = (V::new(), 0);
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= es@.len(), decreases es@.len() - i))]
    while i < es.len() {
        out.push(es[i].core_record());
        i = i + 1;
    }
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hotswap_w(new: &N, old: &N) -> R<sc::StoreWit> {
    let (nr, or) = (core_records(&new.entries), core_records(&old.entries));
    Ok(sc::hotswap(
        &nr,
        &or,
        new.isa.wire_id(),
        old.isa.wire_id(),
        new.code_len,
        new.dep_count(),
        new.proof_admitted,
        old.proof_admitted,
    )?)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_cas_node_hotswap_subsumption(new: &N, old: &N) -> R {
    hotswap_w(new, old)?;
    Ok(())
}
sealed_record! {
    @v pub struct BaseTableSlot(0 copy dep_idx: U, 1 copy base_addr: u64, 2 copy generation: u64, 3 cref node: N, 4 copy region: sc::Reg)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArtifactBaseTableCore(V<Bs>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ArtifactBaseTableCore {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        Self(V::new())
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@.len() == self.0@.len()))]
    fn regs(&self) -> V<sc::Reg> {
        let (mut out, mut i) = (V::new(), 0);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.0@.len(), out@.len() == i, decreases self.0@.len() - i))]
        while i < self.0.len() {
            out.push(self.0[i].4);
            i = i + 1;
        }
        out
    }
    im! {
        @v s;
        pub len() -> U => s.0.len();
        pub is_empty() -> B => s.0.is_empty();
        pub slot(i: U) -> O<&Bs> => if i < s.0.len() { Some(&s.0[i]) } else { None };
        pub slots() -> &[Bs] => &s.0;
        at(i: U) -> R<&Bs> => s.slot(i).k(K::InvalidBaseSlotIndex);
        pub table_blake3() -> B3 => {
            let (mut inp, mut i) = (V::new(), 0);
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= s.0@.len(), decreases s.0@.len() - i))]
            while i < s.0.len() {
                let Bs(d, b, g, n, r) = &s.0[i];
                inp.push(sc::SlotInp::of(*d as u32, *b, r.code_len, r.entry_count, n.isa.wire_id(), *g, n.artifact_blake3, n.code_blake3));
                i = i + 1;
            }
            sc::tbl_b3(&inp)
        };
        pub resolve_slot_address(i: U, slot: u32) -> R<u64> => Ok(resolve_base_table_slot_addr(&s.regs(), i, slot)?);
    }
    im! {
        @v mut s;
        commit(i: U, addr: u64, n: N, w: sc::StoreWit) -> R<u64> => {
            let old_gen = s.at(i)?.2;
            let (gen, reg) = sc::swap_slot(&s.regs(), i, old_gen, addr, w.code_len(), w.entry_count())?;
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
