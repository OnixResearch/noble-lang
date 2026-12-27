#![forbid(unsafe_code)]
use crate::{
    option_b_dag::{
        seg_fmt, Decl, DeclDetail, Dhm, Ops, RecRule, DH, OPTB_BASE_DECL_DIGEST_DOMAIN,
    },
    recipe::*,
};
use core::fmt::{Display, Formatter, Result as Fr};
pub use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::is_valid_delta_str_segment, tcb_parsers::v3_delta_ev_core::nld1_ops as dc,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub type BinaryDeltaError = crate::recipe::CodedError<2>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: &'static str) -> Result<T, BinaryDeltaError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
use {
    BinaryDeltaError as E, BinaryDeltaExport as Exp, DeltaDecl as Ddcl, PinnedBaseProfile as Prof,
    ProducerLeanVersion as Ver, SemProfileId as Spid,
};
type R<T = ()> = Result<T, E>;
pub type DeltaRecRule = RecRule<u32>;
pub type DeltaDecl = Decl<u32>;
pub type DeltaDeclDetail = DeclDetail<u32>;
pub type DeltaExpr = dc::CoreDeltaExpr<V3>;
#[derive(PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemProfileId(String);
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaExport(
    dc::Hdr,
    U,
    V<String>,
    V<dc::Dn>,
    V<dc::Dl>,
    V<DeltaExpr>,
    V<Ddcl>,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BinaryDeltaExport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn header(&self) -> &dc::Hdr {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn wire_bytes_len(&self) -> U {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn strings(&self) -> &[String] {
        &self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn names(&self) -> &[dc::Dn] {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn levels(&self) -> &[dc::Dl] {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn exprs(&self) -> &[DeltaExpr] {
        &self.5
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn decls(&self) -> &[Ddcl] {
        &self.6
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BinaryDeltaExport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_closure_blake3(&self) -> B3 {
        self.0.base_closure_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_decl_count(&self) -> u32 {
        self.0.base_decl_count
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_decl_count(&self) -> u32 {
        self.0.delta_decl_count
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_payload_blake3(&self) -> B3 {
        self.0.delta_payload_blake3
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<dc::CErr> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: dc::CErr) -> Self {
        vstd::prelude::arbitrary()
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<dc::CErr> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: dc::CErr) -> Self {
        Self::ke(e.error_code())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bytes_cmp_i8(a: &[u8], b: &[u8]) -> i8 {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= min_len,
            min_len <= a.len(),
            min_len <= b.len(),
        decreases min_len - i,
    ))]
    while i < min_len {
        if a[i] < b[i] {
            return -1;
        }
        if a[i] > b[i] {
            return 1;
        }
        i = i + 1;
    }
    if a.len() < b.len() {
        -1
    } else if a.len() > b.len() {
        1
    } else {
        0
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait KeyBytes {
    fn key_bytes(&self) -> &[u8];
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl KeyBytes for (String, u32) {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn key_bytes(&self) -> &[u8] {
        self.0.as_str().as_bytes()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl KeyBytes for Prof {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn key_bytes(&self) -> &[u8] {
        self.0.as_str().as_bytes()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sort_by_key_bytes<T: KeyBytes>(xs: &mut V<T>) {
    let len = xs.len();
    let mut i: U = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            xs.len() == len,
            i <= len || len == 0,
        decreases if i < len { len - i } else { 0 },
    ))]
    while i < len {
        let mut j: U = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                xs.len() == len,
                j <= i,
                i < len,
            decreases j,
        ))]
        while j > 0 {
            if bytes_cmp_i8(xs[j].key_bytes(), xs[j - 1].key_bytes()) < 0 {
                let cur = xs.remove(j);
                xs.insert(j - 1, cur);
                j = j - 1;
            } else {
                break;
            }
        }
        i = i + 1;
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn fmt_name(ss: &[String], ns: &[dc::Dn], idx: u32) -> String {
    let mut ch = alloc::vec::from_elem(0u32, dc::MAX_DEPTH + 1);
    let n = dc::name_chain(ns, idx, ch.as_mut_slice());
    let mut segs = V::<(u8, &str, u64)>::with_capacity(n);
    let mut k: U = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n <= ch.len(),
        decreases k,
    ))]
    while k > 0 {
        k = k - 1;
        let j = ch[k] as U;
        if j < ns.len() {
            match ns[j] {
                dc::Dn::Str { parent: _, str_idx } => {
                    let si = str_idx as U;
                    let s = if si < ss.len() { ss[si].as_str() } else { "" };
                    segs.push((1, s, 0));
                }
                dc::Dn::Num { parent: _, val } => segs.push((2, "", val)),
            }
        }
    }
    seg_fmt(segs.as_slice())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Nld1Host;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dc::CoreNld1NameHost<String, DeltaRecRule> for Nld1Host {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn nld1_fmt_name(&self, ss: &[String], ns: &[dc::Dn], idx: u32) -> String {
        fmt_name(ss, ns, idx)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn nld1_mk_rr(&self, ctor: u32, nfields: u64, rhs: u32) -> DeltaRecRule {
        RecRule { ctor, nfields, rhs }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Exp {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn display_name(&self, idx: u32) -> String {
        fmt_name(&self.2, &self.3, idx)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_base_closure_blake3(dag: &Dag, base_names: &S<String>) -> R<B3> {
    let mut lm = M::new();
    let mut em = M::new();
    let mut n2i = M::<String, u32>::new();
    let mut matched = V::<(String, u32)>::new();
    let order = dag.decl_order();
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= order.len(),
        decreases order.len() - i,
    ))]
    while i < order.len() {
        let nm = order[i];
        let d = dag.names().display(nm);
        if base_names.contains(&d) {
            if !n2i.contains_key(&d) {
                matched.push((d.clone(), nm));
            }
            n2i.insert(d, nm);
        }
        i = i + 1;
    }
    if matched.len() != base_names.len() {
        return Err(E::ke(dc::E_ENC));
    }
    sort_by_key_bytes(&mut matched);
    let mut dh = DH::new(dag, H::dom(dc::base_dom()), &mut lm, &mut em);
    dh.u64(base_names.len() as u64);
    let mut mi: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant mi <= matched.len(),
        decreases matched.len() - mi,
    ))]
    while mi < matched.len() {
        let key = match n2i.get(&matched[mi].0) {
            Some(v) => *v,
            None => return Err(E::ke(dc::E_ENC)),
        };
        let d = match dag.get_decl(key) {
            Some(decl) => decl,
            None => return Err(E::ke(dc::E_ENC)),
        };
        match dh.full(OPTB_BASE_DECL_DIGEST_DOMAIN, d.name, d, Dhm::Nld1Closure) {
            Ok(()) => {}
            Err(e) => return Err(E::new(dc::E_ENC, e.message)),
        }
        mi = mi + 1;
    }
    Ok(dh.finish())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_payload_blake3(hdr64: &[u8], pay: &[u8]) -> B3 {
    dc::pay_b3(hdr64, pay)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_valid_name_segment(s: &str) -> B {
    is_valid_delta_str_segment(s.as_bytes())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, dc::MAX_WIRE)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: U) -> R<Exp> {
    let mut sc = dc::CoreNld1Scratch {
        spans: V::new(),
        depths: V::new(),
        seen_names: S3::new(),
        seen_disp: S::<String>::new(),
    };
    let (hdr, wlen, ss, ns, ls, es, ds, _w) = dc::decode_full(&Ops, &Nld1Host, b, max_b, &mut sc)?;
    Ok(Exp(hdr, wlen, ss, ns, ls, es, ds))
}
#[derive(Copy, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProducerLeanVersion(u16, u16, u16);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ProducerLeanVersion {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn major(&self) -> u16 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn minor(&self) -> u16 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn patch(&self) -> u16 {
        self.2
    }
}
impl Ver {
    pub const LEAN_4_35_0: Self = Self(dc::MIN_MAJ, dc::MIN_MIN, dc::MIN_PAT);
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ver {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn of(w: dc::VerWit) -> Self {
        Self(w.major(), w.minor(), w.patch())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(a: u16, b: u16, c: u16) -> R<Self> {
        Ok(Self::of(dc::ver_ok(a, b, c)?))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_strict(raw: &str) -> R<Self> {
        Ok(Self::of(dc::ver_parse(raw.as_bytes())?))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn meets_minimum(self, m: Self) -> B {
        dc::ver_ge(self.0, self.1, self.2, m.0, m.1, m.2)
    }
}
impl Display for Ver {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Spid {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(raw: impl Into<String>) -> R<Self> {
        let s = raw.into();
        dc::spid_ok(s.as_str().as_bytes())?;
        Ok(Self(s))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}
impl Display for Spid {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        Display::fmt(&self.0, f)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedBaseProfile(Spid, Ver, B3, u32);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PinnedBaseProfile {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn profile_id(&self) -> &Spid {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn min_producer_version(&self) -> Ver {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_closure_blake3(&self) -> B3 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_decl_count(&self) -> u32 {
        self.3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Prof {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(id: Spid, v: Ver, bcb: B3, cnt: u32) -> R<Self> {
        Ok(Self(
            id,
            Ver::of(dc::prof_ok(v.0, v.1, v.2, &bcb, cnt)?),
            bcb,
            cnt,
        ))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dc::CoreNld1ProfileView for Prof {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn prof_id_bytes(&self) -> &[u8] {
        self.0.as_str().as_bytes()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn prof_ver_triple(&self) -> (u16, u16, u16) {
        (self.1 .0, self.1 .1, self.1 .2)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn prof_closure_b3(&self) -> B3 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn prof_decl_count(&self) -> u32 {
        self.3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseProfileAllowlist(V<Prof>, B3);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseProfileAllowlist {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn profiles(&self) -> &[Prof] {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn table_digest_blake3(&self) -> B3 {
        self.1
    }
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseProfileAllowlist {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(mut ps: V<Prof>) -> R<Self> {
        sort_by_key_bytes(&mut ps);
        let mut ents = V::new();
        let mut ids = V::new();
        let dig = dc::al_dig(&Ops, ps.as_slice(), &mut ents, &mut ids)?;
        Ok(Self(ps, dig))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_by_profile_id(&self, id: &Spid) -> O<&Prof> {
        {
            let mut lo: U = 0;
            let mut hi: U = self.0.len();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant lo <= hi && hi <= self.0.len(),
                decreases hi - lo,
            ))]
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let c = bytes_cmp_i8(self.0[mid].0.as_str().as_bytes(), id.as_str().as_bytes());
                if c == 0 {
                    return Some(&self.0[mid]);
                } else if c < 0 {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            None
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_delta(&self, d: &Exp, v: Ver) -> R<&Prof> {
        {
            let mut ents = V::new();
            let idx = dc::admit_slice(
                &Ops,
                self.0.as_slice(),
                &mut ents,
                &d.base_closure_blake3(),
                d.base_decl_count(),
                v.0,
                v.1,
                v.2,
            )?;
            if idx < self.0.len() {
                Ok(&self.0[idx])
            } else {
                Err(E::ke(dc::E_ENC))
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_wire_bytes(&self, w: &[u8], v: Ver) -> R<(Exp, &Prof)> {
        {
            let d = decode_binary_delta_export(w)?;
            let p = self.admit_delta(&d, v)?;
            Ok((d, p))
        }
    }
}
