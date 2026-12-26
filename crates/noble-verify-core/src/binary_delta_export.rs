#![forbid(unsafe_code)]
use crate::{option_b_dag::*, recipe::*};
use core::fmt::{Display, Formatter, Result as Fr};
pub use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::is_valid_delta_str_segment, tcb_parsers::store_lms_delta_core::delta_api as dc,
};
define_coded_error!(BinaryDeltaError, k);
use {
    BinaryDeltaError as E, BinaryDeltaExport as Exp, DeltaDecl as Ddcl, DeltaDeclDetail as Dd,
    PinnedBaseProfile as Prof, ProducerLeanVersion as Ver, SemProfileId as Spid,
};
type R<T = ()> = Result<T, E>;
pub type DeltaRecRule = RecRule<u32>;
pub type DeltaDecl = Decl<u32>;
pub type DeltaDeclDetail = DeclDetail<u32>;
der_eq! {
    #[derive(PartialOrd, Ord)]
    pub enum DeltaExpr {
        BVar(u64), Sort(u32), Const { name: u32, us: V3 }, App { fn_expr: u32, arg_expr: u32 },
        Lam { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
        ForallE { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
        LetE { decl_name: u32, ty: u32, val: u32, body: u32, nondep: B },
        NatLit(u32), StrLit(u32), Proj { type_name: u32, idx: u64, struct_expr: u32 },
    }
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
impl Exp {
    im!(s; pub display_name(idx: u32) -> String => fmt_name(&s.2, &s.3, idx));
}
pub fn compute_base_closure_blake3(dag: &Dag, base_names: &S<String>) -> R<B3> {
    let n2i: M<_, _> = dag
        .decl_order()
        .iter()
        .filter_map(|&nm| {
            let d = dag.names().display(nm);
            base_names.contains(&d).then_some((d, nm))
        })
        .collect();
    let (mut lm, mut em) = (M::new(), M::new());
    let mut dh = DH::new(dag, H::dom(dc::DOM_BASE), &mut lm, &mut em);
    dh.1.u64(base_names.len() as u64);
    for ns in base_names {
        let d = dag
            .get_decl(n2i.get(ns).copied().k(dc::E_ENC)?)
            .k(dc::E_ENC)?;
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
fn idxs(d: &mut dc::Dec<'_>, n: U, lo: u32, hi: u32) -> Result<V3, dc::CErr> {
    let mut out = vec![0; n];
    d.read_idxs(n, lo, hi, false, &mut out)?;
    Ok(out)
}
fn nz_list(d: &mut dc::Dec<'_>, nl: u32) -> Result<V3, dc::CErr> {
    let n = d.next_list_len()?;
    idxs(d, n, 1, nl)
}
fn dec_tbl<T>(
    d: &mut dc::Dec<'_>,
    n: u32,
    sec: U,
    mut f: impl FnMut(&mut dc::Dec<'_>, u32, &[u16]) -> Result<(T, u16), dc::CErr>,
) -> R<V<T>> {
    d.mark(sec);
    let cap = d.cap(n);
    let (mut out, mut ds) = (V::with_capacity(cap), V::with_capacity(cap));
    for i in 1..=n {
        let (v, dep) = f(d, i, &ds)?;
        ds.push(dep);
        out.push(v);
    }
    Ok(out)
}
pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, dc::MAX_WIRE)
}
pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: U) -> R<Exp> {
    use {dc::De, dc::SimpleTail as St, Dd as D, DeltaExpr::*, Ek::*};
    let mut dec = dc::Dec::open(b, max_b)?;
    let (sl, nl, ll, el, dc_cnt) = dec.lens();
    let sc = dec.cap(sl);
    let (mut spans, mut strings) = (V::with_capacity(sc), V::with_capacity(sc));
    for _ in 0..sl {
        let (sp, sb) = dec.next_str_bytes()?;
        strings.push(core::str::from_utf8(sb).k(dc::E_UTF8)?.into());
        spans.push(sp);
    }
    let names = dec_tbl(&mut dec, nl, 0, |d, i, ds| d.next_name(i, &spans, ds))?;
    let levels = dec_tbl(&mut dec, ll, 1, |d, i, ds| d.next_level(i, ds))?;
    let exprs = dec_tbl(&mut dec, el, 2, |d, i, ds| {
        let (raw, dep) = d.next_expr(i, &spans, ds)?;
        let e = match raw {
            De::BVar(v) => BVar(v),
            De::Sort(l) => Sort(l),
            De::ConstHeader(name, n) => Const {
                name,
                us: idxs(d, n, 0, ll)?,
            },
            De::App(fn_expr, arg_expr) => App { fn_expr, arg_expr },
            De::Lam(binder_name, binder_info, ty, body) => Lam {
                binder_name,
                binder_info,
                ty,
                body,
            },
            De::ForallE(binder_name, binder_info, ty, body) => ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            },
            De::LetE(decl_name, ty, val, body, nondep) => LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            },
            De::NatLit(s) => NatLit(s),
            De::StrLit(s) => StrLit(s),
            De::Proj(type_name, idx, struct_expr) => Proj {
                type_name,
                idx,
                struct_expr,
            },
        };
        Ok((e, dep))
    })?;
    dec.mark(3);
    let (mut decls, mut sn) = (V::with_capacity(dec.cap(dc_cnt)), S::new());
    for _ in 0..dc_cnt {
        let (kt, kind, name, lp) = dec.next_decl_head()?;
        ck!(sn.insert(name), dc::E_DUP);
        let level_params = idxs(&mut dec, lp, 1, nl)?;
        let type_expr = dec.next_type_expr()?;
        let (value_expr, detail) = match kind {
            Ind => {
                let (num_params, num_indices, al) = dec.next_ind_prefix()?;
                let (all, ctors) = (idxs(&mut dec, al, 1, nl)?, nz_list(&mut dec, nl)?);
                let (is_rec, is_reflexive, num_nested) = dec.next_ind_suffix()?;
                (
                    None,
                    D::Ind {
                        num_params,
                        num_indices,
                        all,
                        ctors,
                        is_rec,
                        is_reflexive,
                        num_nested,
                    },
                )
            }
            Rec => {
                let all = nz_list(&mut dec, nl)?;
                let (num_params, num_indices, num_motives, num_minors, k, rl) =
                    dec.next_rec_mid()?;
                let rules = (0..rl)
                    .map(|_| {
                        let (ctor, nfields, rhs) = dec.next_rec_rule()?;
                        Ok(RecRule { ctor, nfields, rhs })
                    })
                    .collect::<R<_>>()?;
                (
                    None,
                    D::Rec {
                        all,
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rules,
                        k,
                    },
                )
            }
            _ => match dec.next_simple_tail(kt)? {
                St::Axiom => (None, D::Axiom),
                St::Thm(v) => (Some(v), D::Thm),
                St::Opaque(v) => (Some(v), D::Opaque),
                St::Def(v, hints) => (Some(v), D::Def { hints }),
                St::Quot(quot_kind) => (None, D::Quot { quot_kind }),
                St::Ctor(induct, cidx, num_params, num_fields) => (
                    None,
                    D::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                ),
            },
        };
        decls.push(Ddcl {
            name,
            kind,
            level_params,
            type_expr,
            value_expr,
            detail,
        });
    }
    let mut sd = S::new();
    let uniq = decls
        .iter()
        .all(|d| sd.insert(fmt_name(&strings, &names, d.name)));
    let w = dec.finish(uniq)?;
    Ok(Exp(
        w.header().clone(),
        w.wire_bytes_len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    ))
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
    pub fn new(major: u16, minor: u16, patch: u16) -> R<Self> {
        Ok(Self::of(dc::ver_ok(major, minor, patch)?))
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
fn edesc(p: &Prof, off: U, len: U) -> dc::Desc {
    dc::Desc::of(off, len, p.1 .0, p.1 .1, p.1 .2, p.2, p.3)
}
sealed_record! {
    pub struct BaseProfileAllowlist(0 ref profiles: V<Prof> => [Prof], 1 copy table_digest_blake3: B3)
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl BaseProfileAllowlist {
    pub fn new(mut ps: V<Prof>) -> R<Self> {
        dc::al_len(ps.len())?;
        ps.sort_by(|a, b| a.0.cmp(&b.0));
        let (mut buf, mut ds) = (V::new(), V::with_capacity(ps.len()));
        for p in &ps {
            let s = p.0.as_str();
            ds.push(edesc(p, buf.len(), s.len()));
            buf.extend_from_slice(s.as_bytes());
        }
        Ok(Self(ps, dc::allowlist_ok(&buf, &ds)?.1))
    }
    im! {
        s;
        pub get_by_profile_id(id: &Spid) -> O<&Prof> => s.0.binary_search_by(|p| p.0.cmp(id)).ok().map(|i| &s.0[i]);
        pub admit_delta(d: &Exp, v: Ver) -> R<&Prof> => {
            let ds: V<_> = s.0.iter().map(|p| edesc(p, 0, 0)).collect();
            Ok(&s.0[dc::al_admit(&ds, &d.base_closure_blake3(), d.base_decl_count(), v.0, v.1, v.2)?])
        };
        pub admit_wire_bytes(w: &[u8], v: Ver) -> R<(Exp, &Prof)> => {
            let d = decode_binary_delta_export(w)?;
            let p = s.admit_delta(&d, v)?;
            Ok((d, p))
        };
    }
}
