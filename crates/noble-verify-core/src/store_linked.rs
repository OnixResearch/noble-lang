#![forbid(unsafe_code)]
use crate::{
    npkg_core::NpkgCoreIsaProfile as Isa,
    npkg_v3_core::{NpkgV3Admitted as Adm, NpkgV3IntegrityAdmitted as IAdm, *},
    recipe::*,
};
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::store_pub::*;
use noble_pcc_elf_core::{
    store_link_core::{resolve_base_table_slot_addr, ContractId256, StoreCasEntryRecord as Rec},
    tcb_parsers::store_lms_delta_core::store_api as sc,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::recipe::ErrorKindCode for StoreDagErrorKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn kind_code(self) -> &'static str {
        self.code()
    }
}
pub type StoreDagError = crate::recipe::KindError<StoreDagErrorKind>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: StoreDagErrorKind) -> Result<T, StoreDagError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreCasNode {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn isa(&self) -> Isa {
        self.isa
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> B3 {
        self.artifact_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_blake3(&self) -> B3 {
        self.code_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn deps(&self) -> &[D] {
        &self.deps
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn entries(&self) -> &[E] {
        &self.entries
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl N {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_proof_admitted(&self) -> B {
        self.proof_admitted
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn entry_count(&self) -> u32 {
        self.entries.len() as u32
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dep_count(&self) -> u32 {
        self.deps.len() as u32
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_pins(&self, art: O<&B3>, code: O<&B3>, isa: O<Isa>) -> R {
        {
            let exp = match isa {
                Some(i) => Some(i.wire_id()),
                None => None,
            };
            Ok(sc::pins(
                &self.artifact_blake3,
                &self.code_blake3,
                self.isa.wire_id(),
                art,
                code,
                exp,
            )?)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_npkg_v3_admitted(a: &Adm<'_>, deps: V<D>, caps: &[u64]) -> R<Self> {
        node_from_cb(a.code_bound(), deps, caps)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_npkg_v3_integrity_admitted(a: &IAdm<'_>, deps: V<D>, caps: &[u64]) -> R<Self> {
        Self::from_view(a.view().structure(), true, deps, caps)
    }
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
        let img_sl = crate::recipe::cow_bytes(&img);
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
fn node_from_cb(cb: &NpkgV3CodeBound<'_>, deps: V<D>, caps: &[u64]) -> R<N> {
    N::from_view(cb.view().structure(), true, deps, caps)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::recipe::MapElem<Rec> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_elem(&self) -> Rec {
        self.core_record()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn core_records(es: &[E]) -> V<Rec> {
    crate::recipe::map_slice(es)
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseTableSlot(U, u64, u64, N, sc::Reg);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseTableSlot {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dep_idx(&self) -> U {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_addr(&self) -> u64 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn generation(&self) -> u64 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn node(&self) -> &N {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn region(&self) -> sc::Reg {
        self.4
    }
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn len(&self) -> U {
        self.0.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn is_empty(&self) -> B {
        self.0.is_empty()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn slot(&self, i: U) -> O<&Bs> {
        if i < self.0.len() {
            Some(&self.0[i])
        } else {
            None
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn slots(&self) -> &[Bs] {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn at(&self, i: U) -> R<&Bs> {
        self.slot(i).k(K::InvalidBaseSlotIndex)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn table_blake3(&self) -> B3 {
        {
            let (mut inp, mut i) = (V::new(), 0);
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.0@.len(), decreases self.0@.len() - i))]
            while i < self.0.len() {
                let Bs(d, b, g, n, r) = &self.0[i];
                inp.push(sc::SlotInp::of(
                    *d as u32,
                    *b,
                    r.code_len,
                    r.entry_count,
                    n.isa.wire_id(),
                    *g,
                    n.artifact_blake3,
                    n.code_blake3,
                ));
                i = i + 1;
            }
            sc::tbl_b3(&inp)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn resolve_slot_address(&self, i: U, slot: u32) -> R<u64> {
        Ok(resolve_base_table_slot_addr(&self.regs(), i, slot)?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn commit(&mut self, i: U, addr: u64, n: N, w: sc::StoreWit) -> R<u64> {
        {
            let old_gen = self.at(i)?.2;
            let (gen, reg) = sc::swap_slot(
                &self.regs(),
                i,
                old_gen,
                addr,
                w.code_len(),
                w.entry_count(),
            )?;
            self.0[i] = Bs(i, addr, gen, n, reg);
            Ok(gen)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn register_node(&mut self, addr: u64, n: N) -> R<U> {
        {
            let reg = sc::reg_slot(&self.regs(), addr, n.code_len, n.entry_count())?;
            let i = self.0.len();
            self.0.push(Bs(i, addr, 1, n, reg));
            Ok(i)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn hot_swap_node(&mut self, i: U, addr: u64, n: N) -> R<u64> {
        {
            let w = hotswap_w(&n, &self.at(i)?.3)?;
            self.commit(i, addr, n, w)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn hot_swap_node_subtype(
        &mut self,
        i: U,
        addr: u64,
        n: N,
        old_c: &B3,
        new_c: &B3,
    ) -> R<u64> {
        {
            let old = &self.at(i)?.3;
            let w = sc::subtype_swap(
                &n.entries,
                &old.entries,
                n.isa.wire_id(),
                old.isa.wire_id(),
                old_c,
                new_c,
                n.code_len,
                n.dep_count(),
                n.proof_admitted,
            )?;
            self.commit(i, addr, n, w)
        }
    }
}
