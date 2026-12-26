#![forbid(unsafe_code)]
use crate::{option_b_dag::*, recipe::*};
use core::fmt::{Display, Formatter, Result as Fr};
pub use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::is_valid_delta_str_segment, tcb_parsers::v3_delta_ev_core::nld1_ops as dc,
};
define_coded_error!(BinaryDeltaError, k);
use {
    BinaryDeltaError as E, BinaryDeltaExport as Exp, DeltaDecl as Ddcl, PinnedBaseProfile as Prof,
    ProducerLeanVersion as Ver, SemProfileId as Spid,
};
type R<T = ()> = Result<T, E>;
pub type DeltaRecRule = RecRule<u32>;
pub type DeltaDecl = Decl<u32>;
pub type DeltaDeclDetail = DeclDetail<u32>;
pub type DeltaExpr = dc::CoreDeltaExpr<V3>;
der_eq! {
    #[derive(PartialOrd, Ord)]
    pub struct SemProfileId(String);
}
sealed_record! {
    pub struct BinaryDeltaExport(
        0 cref header: dc::Hdr, 1 copy wire_bytes_len: U, 2 ref strings: V<String> => [String],
        3 ref names: V<dc::Dn> => [dc::Dn], 4 ref levels: V<dc::Dl> => [dc::Dl],
        5 ref exprs: V<DeltaExpr> => [DeltaExpr], 6 ref decls: V<Ddcl> => [Ddcl],
    )
}
delegate_getters!(BinaryDeltaExport => 0 {
    copy base_closure_blake3: B3, copy base_decl_count: u32,
    copy delta_decl_count: u32, copy delta_payload_blake3: B3,
});
impl From<dc::CErr> for E {
    fn from(e: dc::CErr) -> Self {
        Self::ke(e.error_code())
    }
}
fn fmt_name(ss: &[String], ns: &[dc::Dn], idx: u32) -> String {
    let mut ch = vec![0; dc::MAX_DEPTH + 1];
    let n = dc::name_chain(ns, idx, &mut ch);
    seg_fmt(ch[..n].iter().rev().map(|&j| match ns[j as U] {
        dc::Dn::Str { parent: _, str_idx } => {
            (1, ss.get(str_idx as U).map_or("", String::as_str), 0)
        }
        dc::Dn::Num { parent: _, val } => (2, "", val),
    }))
}
struct Nld1Host;
impl dc::CoreNld1NameHost<String, DeltaRecRule> for Nld1Host {
    im! {
        _h;
        nld1_fmt_name(ss: &[String], ns: &[dc::Dn], idx: u32) -> String => fmt_name(ss, ns, idx);
        nld1_mk_rr(ctor: u32, nfields: u64, rhs: u32) -> DeltaRecRule => RecRule { ctor, nfields, rhs };
    }
}
impl Exp {
    im!(s; pub display_name(idx: u32) -> String => fmt_name(&s.2, &s.3, idx));
}
pub fn compute_base_closure_blake3(dag: &Dag, base_names: &S<String>) -> R<B3> {
    let (mut lm, mut em, mut n2i) = (M::new(), M::new(), M::new());
    for &nm in dag.decl_order() {
        let d = dag.names().display(nm);
        if base_names.contains(&d) {
            n2i.insert(d, nm);
        }
    }
    let mut dh = DH::new(dag, H::dom(dc::base_dom()), &mut lm, &mut em);
    dh.1.u64(base_names.len() as u64);
    for bn in base_names {
        let d = dag.get_decl(*n2i.get(bn).k(dc::E_ENC)?).k(dc::E_ENC)?;
        dh.full(OPTB_BASE_DECL_DIGEST_DOMAIN, d.name, d, Dhm::Nld1Closure)
            .map_err(|e| E::new(dc::E_ENC, e.message))?;
    }
    Ok(dh.finish())
}
pub fn compute_payload_blake3(hdr64: &[u8], pay: &[u8]) -> B3 {
    dc::pay_b3(hdr64, pay)
}
pub fn is_valid_name_segment(s: &str) -> B {
    is_valid_delta_str_segment(s.as_bytes())
}
pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, dc::MAX_WIRE)
}
pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: U) -> R<Exp> {
    let mut sc = dc::CoreNld1Scratch::<V<_>, V<_>, S3, S<String>>::default();
    let (hdr, wlen, ss, ns, ls, es, ds, _w) = dc::decode_full(&Ops, &Nld1Host, b, max_b, &mut sc)?;
    Ok(Exp(hdr, wlen, ss, ns, ls, es, ds))
}
sealed_record! {
    #[derive(Copy, PartialOrd, Ord)]
    pub struct ProducerLeanVersion(0 copy major: u16, 1 copy minor: u16, 2 copy patch: u16)
}
impl Ver {
    pub const LEAN_4_35_0: Self = Self(dc::MIN_MAJ, dc::MIN_MIN, dc::MIN_PAT);
    fn of(w: dc::VerWit) -> Self {
        Self(w.major(), w.minor(), w.patch())
    }
    pub fn new(a: u16, b: u16, c: u16) -> R<Self> {
        Ok(Self::of(dc::ver_ok(a, b, c)?))
    }
    pub fn parse_strict(raw: &str) -> R<Self> {
        Ok(Self::of(dc::ver_parse(raw.as_bytes())?))
    }
    im!(val s; pub meets_minimum(m: Self) -> B => dc::ver_ge(s.0, s.1, s.2, m.0, m.1, m.2));
}
impl Display for Ver {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}
impl Spid {
    pub fn new(raw: impl Into<String>) -> R<Self> {
        let s = raw.into();
        dc::spid_ok(s.as_bytes())?;
        Ok(Self(s))
    }
    im!(s; pub as_str() -> &str => &s.0);
}
impl Display for Spid {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        Display::fmt(&self.0, f)
    }
}
sealed_record! {
    pub struct PinnedBaseProfile(0 ref profile_id: Spid, 1 copy min_producer_version: Ver, 2 copy base_closure_blake3: B3, 3 copy base_decl_count: u32)
}
impl Prof {
    pub fn new(id: Spid, v: Ver, bcb: B3, cnt: u32) -> R<Self> {
        Ok(Self(
            id,
            Ver::of(dc::prof_ok(v.0, v.1, v.2, &bcb, cnt)?),
            bcb,
            cnt,
        ))
    }
}
impl dc::CoreNld1ProfileView for Prof {
    im! {
        p;
        prof_id_bytes() -> &[u8] => p.0.as_str().as_bytes();
        prof_ver_triple() -> (u16, u16, u16) => (p.1 .0, p.1 .1, p.1 .2);
        prof_closure_b3() -> B3 => p.2;
        prof_decl_count() -> u32 => p.3;
    }
}
sealed_record! {
    pub struct BaseProfileAllowlist(0 ref profiles: V<Prof> => [Prof], 1 copy table_digest_blake3: B3)
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl BaseProfileAllowlist {
    pub fn new(mut ps: V<Prof>) -> R<Self> {
        ps.sort_by(|a, b| a.0.cmp(&b.0));
        let dig = dc::al_dig(&Ops, &ps, &mut vec![], &mut vec![])?;
        Ok(Self(ps, dig))
    }
    im! {
        s;
        pub get_by_profile_id(id: &Spid) -> O<&Prof> => s.0.binary_search_by(|p| p.0.cmp(id)).ok().map(|i| &s.0[i]);
        pub admit_delta(d: &Exp, v: Ver) -> R<&Prof> => {
            Ok(&s.0[dc::admit_slice(&Ops, &s.0, &mut vec![], &d.base_closure_blake3(), d.base_decl_count(), v.0, v.1, v.2)?])
        };
        pub admit_wire_bytes(w: &[u8], v: Ver) -> R<(Exp, &Prof)> => {
            let d = decode_binary_delta_export(w)?;
            let p = s.admit_delta(&d, v)?;
            Ok((d, p))
        };
    }
}
