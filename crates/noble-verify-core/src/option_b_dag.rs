#![forbid(unsafe_code)]
use crate::{pqc_lms::encode_hex, recipe::*};
use alloc::{borrow::Cow, boxed::Box, format};
use core::cmp::Ordering as Ord;
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::{
    RecRule, VerifiedDagExprTableWitness, VerifiedDagTheoremShapeWitness,
};
pub use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::validate_ind_block_membership,
    tcb_parsers::{export_dag_parse_core as edp, optb_dag_env_core::*},
};
pub(crate) mod t {
    pub(crate) use super::{der_c, der_eq, im, pub_codes};
    pub use super::{
        ExportDag as Dag, ExportDecl as Ed, ExportDeclDetail as DD, ExportDeclKind as Ek,
        ExportExpr as Ex, ExportLevel as El, ExportLit as Elit, ExportRecRule as Rr,
        QuotKind as Qk, ReducibilityHint as Rh,
    };
    pub use alloc::{
        collections::{BTreeMap as M, BTreeSet as S},
        string::{String, ToString},
        vec,
        vec::Vec,
    };
    pub type O<T> = Option<T>;
    pub type V<T> = Vec<T>;
    pub type U = usize;
    pub type B = bool;
    pub type S3 = S<u32>;
    pub type V3 = V<u32>;
    pub type B3 = [u8; 32];
}
use t::*;
macro_rules! pub_codes {
    ($($c:ident $(=> $a:ident)?),* $(,)?) => {
        $(pub const $c: &str = stringify!($c); $(const $a: &str = $c;)?)*
    };
}
macro_rules! der_eq {
    ($($i:item)*) => { $(#[derive(Clone, Debug, PartialEq, Eq)] $i)* };
}
macro_rules! der_c {
    ($($i:item)*) => { $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] $i)* };
}
macro_rules! im {
    ($s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $($p fn $f(&self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (mut $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $($p fn $f(&mut self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (val $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $($p fn $f(self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
}
pub(crate) use {der_c, der_eq, im, pub_codes};
pub_structs! {
    pub struct Decl<E> {
        name: u32, kind: Ek, level_params: V3, type_expr: E, value_expr: O<E>, detail: DeclDetail<E>,
    }
    pub struct OptionBNoStdExpectedDef { name: String, expected: Edv }
    pub struct NoStdOptionBBinding {
        theorem_name: String, expected_statement: Ast, expected_defs: V<Edf>,
        pinned_base_decls: M<String, B3>, protected_namespaces: V<String>, max_export_bytes: U,
    }
}
der_eq! {
    pub enum DeclDetail<E> {
        Axiom, Def { hints: Rh }, Thm, Opaque, Quot { quot_kind: Qk },
        Ind { num_params: u64, num_indices: u64, all: V3, ctors: V3, is_rec: B, is_reflexive: B, num_nested: u64 },
        Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
        Rec { all: V3, num_params: u64, num_indices: u64, num_motives: u64, num_minors: u64, rules: V<RecRule<E>>, k: B },
    }
    pub enum ExportLit { NatVal(String), StrVal(String) }
    pub enum ExportExpr {
        BVar(u64), Sort(u64), Const { name: u32, us: V6 }, App { fn_expr: u64, arg_expr: u64 },
        Lam { binder_name: u32, binder_info: Bi, ty: u64, body: u64 },
        ForallE { binder_name: u32, binder_info: Bi, ty: u64, body: u64 },
        LetE { decl_name: u32, ty: u64, val: u64, body: u64, nondep: B },
        Lit(Elit), Proj { type_name: u32, idx: u64, struct_expr: u64 }, MData { inner: u64 },
    }
    pub enum OptionBNoStdLevelAst {
        Zero, Succ(Box<Self>), Max(Box<Self>, Box<Self>), IMax(Box<Self>, Box<Self>), Param(String),
    }
    pub enum OptionBNoStdExprAst {
        BVar(u64), Sort(u64), Const(String), ConstLevels(String, V<Lvl>), App(Box<Self>, Box<Self>),
        Lam { ty: Box<Self>, body: Box<Self> }, ForallE { ty: Box<Self>, body: Box<Self> },
        LetE { ty: Box<Self>, val: Box<Self>, body: Box<Self> },
        Proj { type_name: String, idx: u64, struct_expr: Box<Self> }, NatVal(String), StrVal(String),
    }
    pub enum OptionBNoStdExpectedDefValue {
        ExactDefValueAst(Ast),
        ByteListMatchingBlake3 { layout: Bl, expected_blake3: B3, expected_len: U },
    }
}
pub type ExportRecRule = RecRule<u64>;
pub type ExportDecl = Decl<u64>;
pub type ExportDeclDetail = DeclDetail<u64>;
define_coded_error!(OptionBNoStdError, fn oerr);
use {
    check_export_expr_depth as edep, AxiomPinnedExportDag as Apd, BinderInfo as Bi,
    ByteListLayout as Bl, DagDetailRef as Drf, ExportDeclDigestCtx as Ctx, ExportNameArena as Na,
    OptionBDagCoreError as Oce, OptionBNoStdAuditReport as Ar, OptionBNoStdError as OE,
    OptionBNoStdExpectedDef as Edf, OptionBNoStdExpectedDefValue as Edv,
    OptionBNoStdExprAst as Ast, OptionBNoStdLevelAst as Lvl, VerifiedPinnedAxiom as Vpa,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH as E_A, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH as E_B,
    E_NOSTD_OPTB_DEF_VALUE_MISMATCH as E_D, E_NOSTD_OPTB_FORBIDDEN_AXIOM as E_F,
    E_NOSTD_OPTB_PARSE_INVALID as E_P, E_NOSTD_OPTB_STMT_MISMATCH as E_S,
    E_NOSTD_OPTB_THEOREM_MISSING as E_T, OPTB_BE_LET_EMPTY as BLE, OPTB_BE_TASK_EMPTY as BTE,
};
type R<T = ()> = Result<T, OE>;
type V6 = V<u64>;
type DMap = M<u64, B3>;
type Seg<'a> = (u8, &'a str, u64);
impl From<Oce> for OE {
    fn from(e: Oce) -> Self {
        Self::new(e.error_code(), dag_err_str(e))
    }
}
fn pe(m: impl Into<String>) -> OE {
    oerr(E_P, m)
}
fn p<T, I: ToEk<T>>(v: I) -> R<T> {
    v.ek(E_P)
}
fn ek<T, I: ToEk<T>>(v: I, c: &'static str) -> R<T> {
    v.ek(c)
}
fn fill_b(n: U, f: impl FnOnce(&mut [u8]) -> U) -> V<u8> {
    let mut b = vec![0; n];
    let k = f(&mut b);
    b.truncate(k);
    b
}
pub(crate) fn ax_mask(m: u8) -> V<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .enumerate()
        .filter(|&(i, _)| dag_ax_bit(m, i))
        .map(|(_, &a)| a.into())
        .collect()
}
pub fn is_canonical_decimal_nat(s: &str) -> B {
    edp::is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(h: &str) -> R<B3> {
    p(edp::decode_hex32_nostd(h.as_bytes()))
}
pub(crate) fn push_ekids(e: &Ex, st: &mut V6) {
    if let Some((_, a, b)) = e.bin() {
        st.extend([a, b]);
    } else if let Some((t, v, b)) = e.as_let() {
        st.extend([t, v, b]);
    } else if let Ex::Proj {
        type_name: _,
        idx: _,
        struct_expr: i,
    }
    | Ex::MData { inner: i } = e
    {
        st.push(*i);
    }
}
pub(crate) fn unesc_raw<'a>(r: &'a str, _ln: U) -> R<Cow<'a, str>> {
    if !r.as_bytes().contains(&b'\\') {
        return Ok(Cow::Borrowed(r));
    }
    let mut b = vec![0; r.len()];
    let n = optb_unescape_json_bytes(r.as_bytes(), &mut b)?;
    b.truncate(n);
    Ok(Cow::Owned(p(String::from_utf8(b))?))
}
pub struct NdjsonCursor<'a>(pub &'a str, pub JsonCursorCore<'a>);
fn u64_arr(s: &str, ln: U) -> R<V6> {
    let (mut c, mut st, mut o) = (JsonCursorCore::new(s.as_bytes(), ln), false, vec![]);
    while let Some(v) = dag_cur_u64(&mut c, &mut st, 2)? {
        o.push(v);
    }
    p(edp::check_ndjson_record_eof(s.as_bytes(), c.pos()))?;
    Ok(o)
}
pub(crate) fn seg_cmp(a: &[Seg<'_>], b: &[Seg<'_>]) -> Ord {
    for (&(ka, sa, na), &(kb, sb, nb)) in a.iter().zip(b) {
        let c = optb_cmp_seg_elem(ka, sa.as_bytes(), na, kb, sb.as_bytes(), nb);
        if c != 0 {
            return c.cmp(&0);
        }
    }
    a.len().cmp(&b.len())
}
pub(crate) fn seg_hash(segs: &[Seg<'_>], h: &mut H) {
    h.u64(segs.len() as u64);
    for &(k, s, v) in segs {
        h.u(&optb_encode_name_seg_header(k, s.len(), v));
        if dag_seg_is_str(k) {
            h.u(s.as_bytes());
        }
    }
}
pub(crate) fn seg_fmt<'a>(segs: impl IntoIterator<Item = Seg<'a>>) -> String {
    let mut o = String::new();
    for (i, (k, s, v)) in segs.into_iter().enumerate() {
        if i > 0 {
            o.push('.');
        }
        if dag_seg_is_str(k) {
            o.push_str(s);
        } else {
            wf!(&mut o, "#{v}");
        }
    }
    o
}
#[derive(Clone, Debug)]
pub struct ExportNameArena(
    V<DagNameEntry>,
    V<u8>,
    M<(u32, O<String>, u64), u32>,
    V3,
    M<u64, u32>,
);
impl Na {
    im! {
        a;
        pub get_by_export_id(id: u64) -> O<u32> => dag_dense_idx(id, a.3.len()).map(|i| a.3[i]).or_else(|| a.4.get(&id).copied());
        pub lookup_dotted(d: &str) -> O<u32> => d.split('.').filter(|_| !d.is_empty()).try_fold(0, |c, s| a.2.get(&(c, Some(s.into()), 0)).copied());
        pub matches_dotted_str(c: u32, e: &str) -> B => dag_match_dot(&a.0, &a.1, c, e.as_bytes());
        pub in_protected_namespace(c: u32, pre: &str) -> B => dag_prot_ns(&a.0, &a.1, c, pre.as_bytes());
        pub cmp_names(x: u32, y: u32) -> Ord => dag_cmp_nm(&a.0, &a.1, x, y).cmp(&0);
        wire(c: u32) -> V<u8> => fill_b(dag_wire_len(&a.0, &a.1, c), |b| dag_wire_into(&a.0, &a.1, c, b));
        pub(crate) hash_h(c: u32, h: &mut H) => { h.u(&a.wire(c)); };
        pub hash_into(c: u32, h: &mut blake3::Hasher) => { h.update(&a.wire(c)); };
        pub display(c: u32) -> String => String::from_utf8(fill_b(dag_fmt_len(&a.0, &a.1, c), |b| dag_fmt_into(&a.0, &a.1, c, b))).unwrap_or_default();
    }
    im! {
        mut a;
        ingest(id: u64, pre: u64, ts: O<String>, val: u64) -> R => {
            let (act, par, nid) = dag_name_plan(
                id, pre, a.get_by_export_id(pre), ts.is_some(), ts.as_deref().map_or(&[][..], str::as_bytes),
                a.3.len(), !a.4.is_empty(), a.get_by_export_id(id).is_some(), a.0.len(),
            )?;
            let k = (par, ts, val);
            let c = if let Some(&ex) = a.2.get(&k) { ex } else {
                let (off, len, is_s) = k.1.as_ref().map_or((0, 0, false), |s| { let o = a.1.len(); a.1.extend_from_slice(s.as_bytes()); (o, s.len(), true) });
                a.0.push(dag_name_entry(par, is_s, off, len, val));
                a.2.insert(k, nid);
                nid
            };
            if act == DagNameInsertAction::PushDense { a.3.push(c); } else { a.4.insert(id, c); }
            Ok(())
        };
    }
}
#[derive(Clone, Copy, Debug)]
struct Lr(El, B3, u32);
#[derive(Clone, Debug)]
struct Er(Ex, B3);
impl Ex {
    im! {
        e;
        pub(crate) bin() -> O<(u8, u64, u64)> => match *e {
            Self::App { fn_expr: a, arg_expr: b } => Some((0, a, b)),
            Self::Lam { binder_name: _, binder_info: _, ty: a, body: b } => Some((1, a, b)),
            Self::ForallE { binder_name: _, binder_info: _, ty: a, body: b } => Some((2, a, b)),
            _ => None,
        };
        pub(crate) as_let() -> O<(u64, u64, u64)> => match *e {
            Self::LetE { decl_name: _, ty, val, body, nondep: _ } => Some((ty, val, body)),
            _ => None,
        };
    }
}
impl<E> DeclDetail<E> {
    im! {
        d;
        pub(crate) as_ind() -> O<(u64, &[u32], &[u32], u64)> => match d {
            Self::Ind { num_params: p, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: n } => Some((*p, all, ctors, *n)),
            _ => None,
        };
        pub(crate) as_ctor() -> O<(u32, u64, u64, u64)> => match *d {
            Self::Ctor { induct: i, cidx: c, num_params: p, num_fields: f } => Some((i, c, p, f)),
            _ => None,
        };
        pub(crate) as_rec() -> O<(&[u32], u64, &[RecRule<E>])> => match d {
            Self::Rec { all, num_params: p, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => Some((all, *p, rules)),
            _ => None,
        };
    }
}
impl DD {
    im! {
        d;
        as_core() -> Drf<'_> => {
            use DeclDetail::*;
            let l = dag_dr_leaf;
            match d {
                Axiom => l(Ek::Axiom, None, None),
                Thm => l(Ek::Thm, None, None),
                Opaque => l(Ek::Opaque, None, None),
                Def { hints } => l(Ek::Def, Some(*hints), None),
                Quot { quot_kind } => l(Ek::Quot, None, Some(*quot_kind)),
                Ind { num_params: a, num_indices: b, all, ctors, is_rec: r, is_reflexive: x, num_nested: n } => dag_dr_ind(*a, *b, *n, *r, *x, all, ctors),
                Ctor { induct: i, cidx: c, num_params: a, num_fields: f } => dag_dr_ctor(*i, *c, *a, *f),
                Rec { all, num_params: a, num_indices: b, num_motives: c, num_minors: e, rules: _, k } => dag_dr_rec(*a, *b, *c, *e, *k, all),
            }
        };
    }
}
#[derive(Clone, Debug)]
pub struct ExportDag(
    Na,
    M<u64, Lr>,
    M<u64, Er>,
    M<u32, Ed>,
    V3,
    M<u32, V3>,
    S3,
    O<String>,
    U,
    B3,
);
fn rn(ns: &Na, id: u64) -> R<u32> {
    p(ns.get_by_export_id(id))
}
fn uspan(tr: &str, qs: U, qe: U, ln: U) -> R<String> {
    unesc_raw(&tr[qs + 1..qe - 1], ln).map(Cow::into_owned)
}
#[derive(Default)]
pub struct ExportDeclDigestCtx {
    pub visiting: S3,
    pub decl_memo: M<u32, B3>,
    pub authorized: S3,
}
impl Ctx {
    pub fn new() -> Self {
        Self::default()
    }
}
pub(crate) type Bet = (u64, O<u32>);
pub(crate) fn val_ind_blk(ds: &M<u32, Ed>, bt: &[u32], bm: &[u32]) -> Result<(), String> {
    let (mut descs, mut pool) = (V::with_capacity(bm.len()), vec![]);
    for &nm in bm {
        let dr = ds.get(&nm).ok_or("ind")?.detail.as_core();
        let ok = dr.kind == Ek::Ctor
            && ds
                .get(&dr.induct)
                .and_then(|x| x.detail.as_ind())
                .is_some_and(|(_, _, cs, _)| optb_u32_slice_contains(cs, nm));
        let off = pool.len();
        pool.extend_from_slice(dr.all);
        descs.push(dag_ind_mem(nm, dr, off, ok));
    }
    validate_ind_block_membership(bt, &descs, &pool).map_err(|e| format!("{e:?}"))
}
pub(crate) use DeclHashMode as Dhm;
pub(crate) trait EV {
    fn lv(&self, id: u64) -> O<El>;
    fn ex(&self, id: u64) -> O<&Ex>;
    fn dc(&self, name: u32) -> O<&Ed>;
    fn sb(&self, name: u32) -> O<&[u32]>;
    fn nm(&self, name: u32, expected: &str) -> B;
    fn lk(&self, dotted: &str) -> O<u32>;
    fn dp(&self, name: u32) -> String;
    fn hn(&self, name: u32, h: &mut H);
    fn cn(&self, a: u32, b: u32) -> Ord;
    fn ed(&self, id: u64) -> O<B3>;
    fn ln(&self, mut id: u64, mut rem: u64) -> B {
        if check_level_nat_bound(rem).is_err() {
            return false;
        }
        while rem > 0 {
            let Some(El::Succ(inner)) = self.lv(id) else {
                return false;
            };
            rem -= 1;
            id = inner;
        }
        self.lv(id) == Some(El::Zero)
    }
}
impl EV for Dag {
    im! {
        s;
        lv(id: u64) -> O<El> => s.get_level(id);
        ex(id: u64) -> O<&Ex> => s.get_expr(id);
        dc(n: u32) -> O<&Ed> => s.3.get(&n);
        sb(n: u32) -> O<&[u32]> => s.inductive_siblings(n);
        nm(n: u32, e: &str) -> B => s.0.matches_dotted_str(n, e);
        lk(d: &str) -> O<u32> => s.0.lookup_dotted(d);
        dp(n: u32) -> String => s.0.display(n);
        hn(n: u32, h: &mut H) => s.0.hash_h(n, h);
        cn(a: u32, b: u32) -> Ord => s.0.cmp_names(a, b);
        ed(id: u64) -> O<B3> => s.2.get(&id).map(|r| r.1);
        ln(id: u64, e: u64) -> B => s.level_nat_val(id) == Some(e);
    }
}
fn hash_expr<C>(
    expr: &Ex,
    ctx: &mut C,
    mut hl: impl FnMut(&mut C, u64) -> R<B3>,
    mut he: impl FnMut(&mut C, u64) -> R<B3>,
    hn: impl Fn(u32, &mut H),
) -> R<B3> {
    if let Some((k, a, b)) = expr.bin() {
        return Ok(optb_hash_expr_bin(k, &he(ctx, a)?, &he(ctx, b)?));
    }
    if let Some((t, v, b)) = expr.as_let() {
        return Ok(optb_hash_expr_let(&he(ctx, t)?, &he(ctx, v)?, &he(ctx, b)?));
    }
    let hn_h = |is_p, n, v| {
        let (tb, tn) = optb_encode_expr_domain_tag(is_p);
        let mut h = H::raw(&tb[..tn]);
        hn(n, &mut h);
        h.u64(v);
        h
    };
    Ok(match expr {
        Ex::MData { inner: i } => he(ctx, *i)?,
        Ex::BVar(v) => optb_hash_expr_bvar(*v),
        Ex::Sort(l) => optb_hash_expr_sort(&hl(ctx, *l)?),
        Ex::Const { name: n, us } => {
            let mut h = hn_h(false, *n, us.len() as u64);
            for &u in us {
                h.u(&hl(ctx, u)?);
            }
            h.fin()
        }
        Ex::Proj {
            type_name: tn,
            idx: i,
            struct_expr: s,
        } => hn_h(true, *tn, *i).u(&he(ctx, *s)?).fin(),
        Ex::Lit(Elit::NatVal(s)) => optb_hash_expr_lit(false, s.as_bytes()),
        Ex::Lit(Elit::StrVal(s)) => optb_hash_expr_lit(true, s.as_bytes()),
        _ => return Err(OE::ke(E_P)),
    })
}
pub(crate) struct DH<'a, E: EV + ?Sized>(
    pub(crate) &'a E,
    pub(crate) H,
    &'a mut DMap,
    &'a mut DMap,
);
impl<'a, E: EV + ?Sized> DH<'a, E> {
    pub(crate) fn new(env: &'a E, h: H, lm: &'a mut DMap, em: &'a mut DMap) -> Self {
        Self(env, h, lm, em)
    }
    im! {
        mut s;
        pub(crate) names(ids: &[u32]) => { s.1.u64(ids.len() as u64); for &id in ids { s.0.hn(id, &mut s.1); } };
        pub(crate) expr(id: u64, deps: &mut O<&mut S3>) -> R => {
            let d = expr_merkle(s.0, id, s.2, s.3, 0)?;
            s.1.u(&d);
            if let Some(ds) = deps.as_deref_mut() { cdeps(s.0, id, false, ds)?; }
            Ok(())
        };
        pub(crate) opt_expr(v: O<u64>, deps: &mut O<&mut S3>) -> R => { s.1.fl(v.is_some()); if let Some(id) = v { s.expr(id, deps)?; } Ok(()) };
        head_det(id: u32, d: &Ed, det: B, deps: &mut O<&mut S3>) -> R => {
            s.1.cs(d.kind.as_str()); s.0.hn(id, &mut s.1); s.names(&d.level_params); s.expr(d.type_expr, deps)?;
            if det { s.detail(&d.detail, Dhm::OptB, deps)?; }
            Ok(())
        };
        pub(crate) header(dom: &str, id: u32, d: &Ed, deps: &mut O<&mut S3>) -> R => {
            s.1.cs(dom); s.head_det(id, d, false, deps)?; s.opt_expr(d.value_expr, deps)
        };
        pub(crate) full(dom: &str, id: u32, d: &Ed, mode: Dhm) -> R => { s.header(dom, id, d, &mut None)?; s.detail(&d.detail, mode, &mut None) };
        pub(crate) detail(det: &DD, mode: Dhm, deps: &mut O<&mut S3>) -> R => {
            let dr = det.as_core();
            let db = dag_det_bytes(dr, mode);
            s.1.u(&db.head[..db.head_len]);
            if dr.kind == Ek::Ctor { s.0.hn(dr.induct, &mut s.1); }
            let nls: &[&[u32]] = match dr.kind { Ek::Ind => &[dr.all, dr.ctors], Ek::Rec => &[dr.all], _ => &[] };
            if db.names_first { for xs in nls { s.names(xs); } }
            s.1.u(&db.tail[..db.tail_len]);
            if !db.names_first { for xs in nls { s.names(xs); } }
            if let Some((_, _, rs)) = det.as_rec() {
                s.1.u64(rs.len() as u64);
                for &Rr { ctor, nfields, rhs } in rs { s.0.hn(ctor, &mut s.1); s.1.u64(nfields); s.expr(rhs, deps)?; }
            }
            Ok(())
        };
    }
    pub(crate) fn finish(self) -> B3 {
        self.1.fin()
    }
}
fn lvl_merkle<E: EV + ?Sized>(env: &E, id: u64, lm: &mut DMap, d: U) -> R<B3> {
    let nd = edep(d)?;
    if let Some(&x) = lm.get(&id) {
        return Ok(x);
    }
    let mut g = |q| lvl_merkle(env, q, lm, nd);
    let x = match p(env.lv(id))? {
        El::Zero => optb_hash_level_zero(),
        El::Succ(a) => optb_hash_level_succ(&g(a)?),
        El::Max(a, b) => optb_hash_level_binary(false, &g(a)?, &g(b)?),
        El::IMax(a, b) => optb_hash_level_binary(true, &g(a)?, &g(b)?),
        El::Param(nm) => {
            let mut h = H::raw(&optb_encode_level_param_prefix());
            env.hn(nm, &mut h);
            h.fin()
        }
    };
    lm.insert(id, x);
    Ok(x)
}
fn expr_merkle<E: EV + ?Sized>(env: &E, id: u64, lm: &mut DMap, em: &mut DMap, d: U) -> R<B3> {
    let nd = edep(d)?;
    if let Some(x) = env.ed(id).or_else(|| em.get(&id).copied()) {
        return Ok(x);
    }
    let x = hash_expr(
        p(env.ex(id))?,
        &mut (&mut *lm, &mut *em),
        |(lm, _), c| lvl_merkle(env, c, lm, 0),
        |(lm, em), c| expr_merkle(env, c, lm, em, nd),
        |n, h| env.hn(n, h),
    )?;
    em.insert(id, x);
    Ok(x)
}
pub(crate) fn tdig_env<E: EV + ?Sized>(
    env: &E,
    nm: u32,
    ctx: &mut Ctx,
    lm: &mut DMap,
    em: &mut DMap,
    depth: U,
    det: B,
) -> R<(B3, B)> {
    let nd = edep(depth)?;
    if ctx.visiting.contains(&nm) {
        let mut cyc = H::dom(OPTB_CYCLE_DIGEST_DOMAIN);
        env.hn(nm, &mut cyc);
        return Ok((cyc.fin(), true));
    }
    if let Some(&c) = ctx.decl_memo.get(&nm) {
        ctx.authorized.insert(nm);
        return Ok((c, false));
    }
    let decl = ek(env.dc(nm), E_B)?;
    ctx.visiting.insert(nm);
    ctx.authorized.insert(nm);
    let mut deps = S::new();
    let mut h = {
        let (mut dh, mut od) = (DH::new(env, H::raw(&[]), lm, em), Some(&mut deps));
        dh.header(OPTB_BASE_DECL_DIGEST_DOMAIN, nm, decl, &mut od)?;
        if det {
            dh.detail(&decl.detail, Dhm::OptB, &mut od)?;
        }
        if let Some(sibs) = env.sb(nm) {
            for &sib in sibs {
                ctx.authorized.insert(sib);
                if let Some(sd) = (sib != nm).then(|| env.dc(sib)).flatten() {
                    dh.1.u(&OPTB_IND_SIB_PREFIX);
                    dh.head_det(sib, sd, det, &mut od)?;
                }
            }
            for &sib in sibs {
                deps.remove(&sib);
            }
        }
        dh.1
    };
    if det {
        deps.remove(&nm);
    }
    let mut ord: V3 = deps.into_iter().collect();
    ord.sort_by(|&a, &b| env.cn(a, b));
    let mut cyc = false;
    h.u64(ord.len() as u64);
    for dep in ord {
        let d = env
            .dc(dep)
            .is_some()
            .then(|| tdig_env(env, dep, ctx, lm, em, nd, det))
            .transpose()?;
        h.u(&optb_tdig_dep_tag(d.is_some()));
        env.hn(dep, &mut h);
        if let Some((dd, dc)) = d {
            cyc |= dc;
            h.u(&dd);
        }
    }
    ctx.visiting.remove(&nm);
    let d = h.fin();
    if dag_tdig_memo(cyc) {
        ctx.decl_memo.insert(nm, d);
    }
    Ok((d, cyc))
}
pub(crate) fn tdig_fresh<E: EV + ?Sized>(
    e: &E,
    id: u32,
    ctx: &mut Ctx,
    d: U,
    det: B,
) -> R<(B3, B)> {
    tdig_env(e, id, ctx, &mut M::new(), &mut M::new(), d, det)
}
pub(crate) struct BE<'a, E: EV + ?Sized, F>(pub(crate) &'a E, pub(crate) B, pub(crate) &'a F);
impl<'a, E: EV + ?Sized, F: Fn(u32, &str) -> R> BE<'a, E, F> {
    im! {
        s;
        run(first: BeTask, cap: U) -> R<V<u8>> => {
            use {BeNodeView as Bv, BeStepAction as Bs};
            let (mut ts, mut tl, mut ls, mut ll, mut out, mut nv) = (vec![BTE; cap], 0, vec![], 0, vec![], None);
            let mut m = BeEvalMachine::new_with_task(s.1, first, &mut ts, &mut tl)?;
            loop {
                let (nt, nl) = dag_be_caps(tl, ts.len(), ll, ls.len());
                if nt > ts.len() { ts.resize(nt, BTE); }
                if nl > ls.len() { ls.resize(nl, BLE); }
                match m.step(nv.take(), &mut ts, &mut tl, &mut ls, &mut ll)? {
                    Bs::Done => return Ok(out),
                    Bs::EmitByte(b) => out.push(b),
                    Bs::AuthConst(nm) => (s.2)(nm, &s.0.dp(nm))?,
                    Bs::FetchExpr(id) => {
                        nv = Some(match s.0.ex(id) {
                            Some(Ex::MData { inner: i }) => Bv::MData(*i),
                            Some(Ex::BVar(x)) => Bv::BVar(*x),
                            Some(Ex::App { fn_expr: f, arg_expr: a }) => Bv::App(*f, *a),
                            Some(Ex::Const { name: n, us }) => Bv::const_node(
                                *n, s.0.dp(*n).as_bytes(), us.len(),
                                us.first().is_some_and(|&l| s.0.lv(l) == Some(El::Zero)),
                                s.0.dc(*n).and_then(|d| dag_be_unfold(s.1, d.kind == Ek::Def, d.level_params.len(), d.value_expr)),
                            ),
                            Some(Ex::Lit(Elit::NatVal(v))) => optb_be_nat_view(v.as_bytes()),
                            Some(e) => e.as_let().map_or(Bv::Other, |(t, v, b)| Bv::Let(t, v, b)),
                            None => Bv::Other,
                        });
                    }
                }
            }
        };
        pub(crate) vlist(t: &Bet, layout: Bl, lets: B) -> R => s.run(BeTask::check_list(t.0, layout, lets), 16).map(|_| ());
        pub(crate) decode(id: u64, layout: Bl) -> R<V<u8>> => s.run(BeTask::decode_list(id, layout), 64);
    }
}
impl_getters!(ExportDag {
    cref names at 0: Na, cref decls at 3: M<u32, Ed>, ref decl_order at 4: [u32],
    cref axioms at 6: S3, copy top_level_decl_count at 8: U, copy raw_blake3 at 9: B3,
});
impl Dag {
    pub fn new_empty() -> Self {
        Self(
            Na(vec![dag_root_nm()], vec![], M::new(), vec![0], M::new()),
            M::from([(0, Lr(El::Zero, optb_hash_level_zero(), 0))]),
            M::new(),
            M::new(),
            vec![],
            M::new(),
            S::new(),
            None,
            0,
            [0; 32],
        )
    }
    im! {
        mut dag;
        pub finish_raw_blake3(b3: B3) => dag.9 = b3;
        build_decl_im(tr: &str, ln: U, kind: Ek, obj: ParsedDeclObj) -> R<u32> => {
            use {Ek::*, DD as D};
            let (ns, ds, ord, sc) = (&dag.0, &mut dag.3, &mut dag.4, obj.scalars);
            let rns = |sp: O<(U, U)>| -> R<V3> {
                sp.map_or(Ok(vec![]), |(s, e)| u64_arr(&tr[s..e], ln)?.into_iter().map(|id| rn(ns, id)).collect())
            };
            let level_params = rns(Some(p(obj.lp_span)?))?;
            let value_expr = dag_req_val(kind).then_some(sc.ids[2]).flatten();
            let nm = sc.ids[0].map(|id| rn(ns, id)).transpose()?;
            let (name, type_expr, hints, quot_kind, ind_id) = dag_decl_core(
                kind, &sc, nm, value_expr.is_some(), nm.is_some_and(|n| ds.contains_key(&n)), &level_params,
            )?;
            let [num_params, num_indices, num_fields, num_motives, num_minors, num_nested, cidx] = sc.nums;
            let [_, is_rec, is_reflexive, k] = sc.bools;
            let mut rules = vec![];
            if let Some((rs, re)) = obj.rules_span {
                let (mut c, mut st) = (JsonCursorCore::new(tr[rs..re].as_bytes(), ln), false);
                while let Some((r1, nfields, rhs)) = dag_cur_rule(&mut c, &mut st, 2)? {
                    rules.push(Rr { ctor: rn(ns, r1)?, nfields, rhs });
                }
            }
            let all = rns(obj.all_span)?;
            let detail = match kind {
                Axiom => D::Axiom,
                Def => D::Def { hints },
                Thm => D::Thm,
                Opaque => D::Opaque,
                Quot => D::Quot { quot_kind },
                Ind => D::Ind { num_params, num_indices, all, ctors: rns(obj.ctors_span)?, is_rec, is_reflexive, num_nested },
                Ctor => D::Ctor { induct: rn(ns, ind_id)?, cidx, num_params, num_fields },
                Rec => D::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k },
            };
            ds.insert(name, Ed { name, kind, level_params, type_expr, value_expr, detail });
            ord.push(name);
            Ok(name)
        };
        pub ingest_ndjson_line(raw: &[u8], ln: U) -> R<B> => {
            use {Ek::*, Ex::*, ParsedNdjsonRecord as Pr, RawParsedExpr as Re, RawParsedLevel as Rl};
            let Some((os, oe_end, rec)) = optb_parse_ndjson_line_record(raw)? else { return Ok(false); };
            let tr = p(core::str::from_utf8(&raw[os..oe_end]))?;
            match rec {
                Pr::Meta(qs, qe) => dag.7 = Some(uspan(tr, qs, qe, ln)?),
                Pr::Name(id, pre, sp, val) => {
                    let ts = sp.map(|(qs, qe)| uspan(tr, qs, qe, ln)).transpose()?;
                    dag.0.ingest(id, pre, ts, val)?;
                }
                Pr::Level(id, rl) => {
                    let (ns, lv) = (&dag.0, &mut dag.1);
                    let (ai, bd, pn) = match rl {
                        Rl::Succ(a) => (lv.get(&a).map(|r| (r.2, r.1)), None, None),
                        Rl::Max(a, b) | Rl::IMax(a, b) => (lv.get(&a).map(|r| (r.2, r.1)), lv.get(&b).map(|r| r.1), None),
                        Rl::Param(n) => (None, None, ns.get_by_export_id(n)),
                    };
                    let (l, n, h) = dag_lvl_ingest(id, rl, ai, bd, pn, lv.contains_key(&id), &ns.0, &ns.1)?;
                    lv.insert(id, Lr(l, h, n));
                }
                Pr::Expr(id, re) => {
                    let (ns, lv, ex) = (&dag.0, &dag.1, &mut dag.2);
                    let e = match re {
                        Re::BVar(v) => BVar(v),
                        Re::Sort(l) => Sort(l),
                        Re::Const(n, s, e) => Const { name: rn(ns, n)?, us: u64_arr(&tr[s..e], ln)? },
                        Re::App(fn_expr, arg_expr) => App { fn_expr, arg_expr },
                        Re::MData(inner) => MData { inner },
                        Re::Proj(tn, idx, struct_expr) => Proj { type_name: rn(ns, tn)?, idx, struct_expr },
                        Re::Binder(bk, b) => {
                            let (k, n, bi, ty, val, body, nondep) =
                                dag_decode_binder(bk, &b, b.name.and_then(|x| ns.get_by_export_id(x)))?;
                            match k {
                                0 => Lam { binder_name: n, binder_info: bi, ty, body },
                                1 => ForallE { binder_name: n, binder_info: bi, ty, body },
                                _ => LetE { decl_name: n, ty, val, body, nondep },
                            }
                        }
                        Re::Lit(is_s, qs, qe) => {
                            let sv = uspan(tr, qs, qe, ln)?;
                            Lit(if is_s { Elit::StrVal(sv) } else { Elit::NatVal(sv) })
                        }
                    };
                    let d = hash_expr(
                        &e, &mut (),
                        |_, q| Ok(dag_ref_dig(0, q, lv.get(&q).map(|y| y.1))?),
                        |_, q| Ok(dag_ref_dig(id, q, ex.get(&q).map(|y| y.1))?),
                        |n, h| ns.hash_h(n, h),
                    )?;
                    ck!(ex.insert(id, Er(e, d)).is_none(), E_P);
                }
                Pr::Decl(kind, obj) => {
                    let nm = dag.build_decl_im(tr, ln, kind, obj)?;
                    if kind == Axiom { dag.6.insert(nm); }
                    dag.8 = dag_inc_cnt(dag.8)?;
                }
                Pr::IndBlock(is_unsafe, spans) => {
                    verify_ind_block_header(is_unsafe)?;
                    let (mut bt, mut bm) = (vec![], vec![]);
                    for (kind, sp) in [Ind, Ctor, Rec].into_iter().zip(spans) {
                        if let Some((a, b)) = sp {
                            let (mut c, mut st) = (JsonCursorCore::new(tr[a..b].as_bytes(), ln), false);
                            while let Some(obj) = dag_cur_decl(&mut c, &mut st, 2)? {
                                let nm = dag.build_decl_im(&tr[a..b], ln, kind, obj)?;
                                if kind == Ind { bt.push(nm); }
                                bm.push(nm);
                            }
                        }
                    }
                    val_ind_blk(&dag.3, &bt, &bm).map_err(pe)?;
                    for t in bt { dag.5.insert(t, bm.clone()); }
                    dag.8 = dag_inc_cnt(dag.8)?;
                }
            }
            Ok(true)
        };
    }
    pub fn parse_ndjson(raw: &[u8], max_bytes: U) -> R<Self> {
        check_export_raw_len(raw.len(), max_bytes)?;
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (i, line) in raw.split(|&b| b == b'\n').enumerate() {
            any |= dag.ingest_ndjson_line(line, i + 1)?;
        }
        let w = dag_tbl_ok(any, dag.counts(), raw.len(), max_bytes, blake3_bytes(raw))?;
        dag.9 = w.raw_blake3();
        Ok(dag)
    }
    im! {
        s;
        counts() -> [U; 5] => [s.0 .0.len(), s.1.len(), s.2.len(), s.3.len(), s.8];
        pub get_level(id: u64) -> O<El> => s.1.get(&id).map(|r| r.0);
        pub level_nat_val(id: u64) -> O<u64> => s.1.get(&id).and_then(|l| dag_lvl_nat(l.2));
        pub get_expr(id: u64) -> O<&Ex> => s.2.get(&id).map(|r| &r.0);
        pub strip_mdata_id(id: u64) -> R<u64> => Ok(smdata(s, id));
        pub get_decl(n: u32) -> O<&Ed> => s.3.get(&n);
        pub get_decl_by_str(n: &str) -> O<&Ed> => s.lk(n).and_then(|k| s.3.get(&k));
        pub decl_count() -> U => s.3.len();
        pub inductive_siblings(ty: u32) -> O<&[u32]> => s.5.get(&ty).map(V::as_slice);
        pub format_version() -> O<&str> => s.7.as_deref();
        pub expr_merkle_digest(id: u64) -> R<B3> => p(s.ed(id));
        pub expr_references_const(r: u64, t: &str) -> R<B> => {
            let mut deps = S::new();
            cdeps(s, r, false, &mut deps)?;
            Ok(s.lk(t).is_some_and(|c| deps.contains(&c)))
        };
        dec_bytes(ty: O<(u64, B)>, vid: u64, l: Bl, auth: &S3) -> R<V<u8>> => {
            let chk = |nm, ctx: &str| s.require_authorized_prelude_public(nm, auth, ctx);
            let ev = BE(s, false, &chk);
            if let Some((tid, lets)) = ty { ev.vlist(&(tid, None), l, lets)?; }
            ev.decode(vid, l)
        };
        pub decode_bytes_def_with_base(def: &str, l: Bl, auth: &S3) -> R<V<u8>> => {
            let (_, d, vid) = res_mono(s, def, Ek::Def, E_A)?;
            s.dec_bytes(Some((d.type_expr, true)), vid, l, auth)
        };
        pub collect_expr_deps_public(r: u64, out: &mut S3) -> R => cdeps(s, r, false, out);
        pub verify_exact_ast_public(id: u64, exp: &Ast, ec: &'static str) -> R => vast(s, id, exp, ec, 0);
        pub decode_bytes_expr_public(r: u64, l: Bl, auth: &S3) -> R<V<u8>> => s.dec_bytes(None, r, l, auth);
        fresh_dig(id: u32) -> R<B3> => Ok(tdig_fresh(s, id, &mut Ctx::new(), 0, false)?.0);
        pub compute_transitive_decl_digest_with_detail(n: u32, ctx: &mut Ctx, d: U) -> R<(B3, B)> => tdig_fresh(s, n, ctx, d, true);
        pub compute_transitive_decl_digest(n: &str) -> R<B3> => s.fresh_dig(ek(s.lk(n), E_B)?);
        pub(crate) compute_nested_detail_digest(did: u32) -> R<B3> => {
            let d = ek(s.3.get(&did), E_B)?;
            dag_nest_kind(d.kind)?;
            let (mut lm, mut em) = (M::new(), M::new());
            let mut dh = DH::new(s, H::raw(&[]), &mut lm, &mut em);
            dh.full(PINNED_NESTED_DETAIL_DOMAIN, did, d, Dhm::OptB)?;
            Ok(dh.finish())
        };
        pub(crate) is_pinned_lean435_nested_decl(id: u32) -> B => {
            dag_nest_pin(s.dp(id).as_bytes(), s.fresh_dig(id).ok().zip(s.compute_nested_detail_digest(id).ok()))
        };
        audit_body(raw_len: U, axioms: V<String>, amask: u8, b: &NoStdOptionBBinding) -> R<Ar> => {
            let fver: String = p(s.format_version())?.into();
            let tw = dag_meta_ok(fver.as_bytes(), s.counts(), raw_len, b.max_export_bytes, s.9)?;
            let (mut ctx, mut lm, mut em) = (Ctx::new(), M::new(), M::new());
            for (dn, exp) in &b.pinned_base_decls {
                let key = ek(s.lk(dn).filter(|k| s.3.contains_key(k)), E_B)?;
                let act = tdig_env(s, key, &mut ctx, &mut lm, &mut em, 0, false)?.0;
                if s.6.contains(&key) { chk_ax(dn.clone(), act, Some(exp))?; } else { dag_base_pin(dn.as_bytes(), &act, exp)?; }
            }
            let (auth, d3) = (ctx.authorized, &s.3);
            let (mut rows, mut lpp, mut allp, mut cp) = (V::with_capacity(d3.len()), vec![], vec![], vec![]);
            for (&did, d) in d3 {
                let dr = d.detail.as_core();
                let (ls, ao, co) = (lpp.len(), allp.len(), cp.len());
                lpp.extend_from_slice(&d.level_params);
                allp.extend_from_slice(dr.all);
                cp.extend_from_slice(dr.ctors);
                let rok = d.detail.as_rec().is_none_or(|(_, _, rs)| {
                    rs.iter().all(|r| d3.get(&r.ctor).and_then(|x| x.detail.as_ctor()).is_some_and(|(_, _, _, f)| r.nfields == f))
                });
                let fl = [
                    b.protected_namespaces.iter().any(|p| s.0.in_protected_namespace(did, p)),
                    auth.contains(&did),
                    d.value_expr.is_some(),
                    s.is_pinned_lean435_nested_decl(d.name),
                    dr.quot_kind.is_some_and(|q| s.nm(d.name, q.expected_name())),
                ];
                rows.push(dag_row_ref(d.name, dr, fl, ls, d.level_params.len(), ao, co, rok));
            }
            dag_audit_all(&rows, &lpp, &allp, &cp)?;
            let rm = |n, k, c| res_mono(s, n, k, c);
            let (_, thm, _) = rm(&b.theorem_name, Ek::Thm, E_T)?;
            vast(s, thm.type_expr, &b.expected_statement, E_S, 0)?;
            let (ttb, mut vb, mut evs) = (s.expr_merkle_digest(thm.type_expr)?, S::new(), vec![thm.type_expr]);
            for Edf { name, expected } in &b.expected_defs {
                let key = match expected {
                    Edv::ExactDefValueAst(ast) => {
                        let (k, _, v) = rm(name, Ek::Def, E_D)?;
                        vast(s, v, ast, E_D, 0)?;
                        evs.push(v);
                        k
                    }
                    Edv::ByteListMatchingBlake3 { layout, expected_blake3: eb, expected_len: el } => {
                        let (k, d, v) = rm(name, Ek::Def, E_A)?;
                        let dec = s.dec_bytes(Some((d.type_expr, false)), v, *layout, &auth)?;
                        dag_art_ok(dec.len(), *el, &blake3_bytes(&dec), eb)?;
                        k
                    }
                };
                vb.insert(key);
            }
            let mut closed = true;
            for eid in evs {
                let mut deps = S::new();
                cdeps(s, eid, false, &mut deps)?;
                closed &= deps.iter().all(|d| dag_dep_ok(auth.contains(d), vb.contains(d)));
            }
            let (thw, aw) = dag_thm_fin(
                &tw, thm.name, thm.kind, &thm.level_params, thm.value_expr.is_some(), thm.type_expr, ttb,
                [b.expected_defs.len(), vb.len(), b.pinned_base_decls.len()], closed, amask,
            )?;
            Ok(Ar(
                tw.raw_blake3(), fver, b.theorem_name.clone(), thw.thm_type_blake3(),
                aw.decl_count(), aw.top_level_decl_count(), axioms, aw.verified_base_decls(), aw.value_bound_defs(),
            ))
        };
    }
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &S3, ctx: &str) -> R {
        ensure!(auth.contains(&nm), oerr(E_B, ctx));
        Ok(())
    }
}
impl Lvl {
    pub fn from_nat(n: u64) -> Self {
        (0..n).fold(Self::Zero, |c, _| Self::Succ(Box::new(c)))
    }
}
impl Ast {
    pub fn const_levels(name: impl Into<String>, levels: V<Lvl>) -> Self {
        Self::ConstLevels(name.into(), levels)
    }
    pub fn app(func: Self, arg: Self) -> Self {
        Self::App(Box::new(func), Box::new(arg))
    }
    pub fn app_chain(head: Self, args: V<Self>) -> Self {
        args.into_iter().fold(head, Self::app)
    }
    fn bin(&self) -> O<(u8, &Self, &Self)> {
        match self {
            Self::App(a, b) => Some((0, a, b)),
            Self::Lam { ty: a, body: b } => Some((1, a, b)),
            Self::ForallE { ty: a, body: b } => Some((2, a, b)),
            _ => None,
        }
    }
    pub(crate) fn visit_consts<E>(
        &self,
        max_n: U,
        on_lim: impl FnOnce() -> E,
        mut f: impl FnMut(&str, B) -> Result<B, E>,
    ) -> Result<B, E> {
        let (mut st, mut vis) = (vec![self], 0usize);
        while let Some(n) = st.pop() {
            let Ok(nx) = dag_ast_step(vis, max_n) else {
                return Err(on_lim());
            };
            vis = nx;
            if let Some((_, a, b)) = n.bin() {
                st.extend([a, b]);
                continue;
            }
            match n {
                Self::Const(s) | Self::ConstLevels(s, _) if f(s, false)? => return Ok(true),
                Self::LetE { ty, val, body } => st.extend([&**ty, &**val, &**body]),
                Self::Proj {
                    type_name: s,
                    idx: _,
                    struct_expr: e,
                } => {
                    if f(s, true)? {
                        return Ok(true);
                    }
                    st.push(e);
                }
                _ => {}
            }
        }
        Ok(false)
    }
}
sealed_record! {
    pub struct OptionBNoStdAuditReport(
        0 copy export_blake3: B3, 1 ref format_version: String => str, 2 ref theorem_name: String => str,
        3 copy theorem_type_blake3: B3, 4 copy decl_count: U, 5 copy top_level_decl_count: U,
        6 ref axioms: V<String> => [String], 7 copy verified_base_decls: U, 8 copy value_bound_defs: U,
    )
}
mod axiom_witness {
    use super::edp;
    use crate::{option_b_dag::t::*, recipe::sealed_record};
    sealed_record! { pub struct VerifiedPinnedAxiom(0 ref name: String => str, 1 cref digest: B3) }
    impl VerifiedPinnedAxiom {
        pub fn verify(
            name: String,
            digest: B3,
            ok_n: B,
            ok_p: B,
        ) -> Result<Self, edp::ExportDagParseCoreError> {
            edp::check_axiom_name_and_type_pin_sound(ok_n, ok_p)?;
            Ok(Self(name, digest))
        }
    }
}
pub use axiom_witness::VerifiedPinnedAxiom;
fn chk_ax(nm: String, act: B3, exp: O<&B3>) -> R<(Vpa, u8)> {
    match dag_ax_cls(nm.as_bytes(), &act, exp) {
        DagAxiomCheckOutcome::Admitted(bit) => Ok((p(Vpa::verify(nm, act, true, true))?, bit)),
        DagAxiomCheckOutcome::Forbidden => Err(oerr(E_F, format!("forbidden axiom `{nm}`"))),
        DagAxiomCheckOutcome::ForgedDigest => Err(oerr(
            E_B,
            format!("forged axiom `{nm}` {}", encode_hex(&act)),
        )),
    }
}
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag(Dag, V<String>, V<Vpa>, u8);
impl_getters!(AxiomPinnedExportDag {
    cref dag at 0: Dag, ref verified_axioms at 1: [String], ref verified_axiom_witnesses at 2: [Vpa],
});
impl Apd {
    pub fn parse_and_pin_axioms(raw: &[u8], max_bytes: U) -> R<Self> {
        let (dag, mut ctx, mut mask, mut wits) =
            (Dag::parse_ndjson(raw, max_bytes)?, Ctx::new(), 0u8, vec![]);
        for &ax in &dag.6 {
            let (w, bit) = chk_ax(
                dag.dp(ax),
                tdig_fresh(&dag, ax, &mut ctx, 0, false)?.0,
                None,
            )?;
            wits.push(w);
            mask = dag_ax_or(mask, bit);
        }
        Ok(Self(dag, ax_mask(mask), wits, mask))
    }
    im!(val s; pub into_dag() -> Dag => s.0);
}
pub(crate) fn smdata<E: EV + ?Sized>(env: &E, mut id: u64) -> u64 {
    for _ in 0..MAX_OPTB_MDATA_HOPS {
        let Some(Ex::MData { inner }) = env.ex(id) else {
            break;
        };
        id = *inner;
    }
    id
}
pub(crate) fn cdeps<E: EV + ?Sized>(env: &E, root: u64, lit_t: B, deps: &mut S3) -> R {
    let (mut st, mut vis) = (vec![root], S::new());
    while let Some(raw) = st.pop() {
        let id = smdata(env, raw);
        if !vis.insert(id) {
            continue;
        }
        let e = p(env.ex(id))?;
        match e {
            Ex::Const { name: n, us: _ }
            | Ex::Proj {
                type_name: n,
                idx: _,
                struct_expr: _,
            } => {
                deps.insert(*n);
            }
            Ex::Lit(l) if lit_t => {
                deps.extend(env.lk(dag_lit_nm(matches!(l, Elit::StrVal(_)))));
            }
            _ => {}
        }
        push_ekids(e, &mut st);
    }
    Ok(())
}
fn lvl_match<E: EV + ?Sized>(env: &E, id: u64, exp: &Lvl, d: U) -> B {
    let Ok(nd) = edep(d) else { return false };
    match (env.lv(id), exp) {
        (Some(El::Zero), Lvl::Zero) => true,
        (Some(El::Succ(a)), Lvl::Succ(e)) => lvl_match(env, a, e, nd),
        (Some(El::Max(a1, a2)), Lvl::Max(e1, e2)) | (Some(El::IMax(a1, a2)), Lvl::IMax(e1, e2)) => {
            lvl_match(env, a1, e1, nd) && lvl_match(env, a2, e2, nd)
        }
        (Some(El::Param(nm)), Lvl::Param(e)) => env.nm(nm, e),
        _ => false,
    }
}
pub(crate) fn vast<E: EV + ?Sized>(env: &E, id: u64, exp: &Ast, ec: &'static str, depth: U) -> R {
    use {Ast as A, Ex as X};
    let nd = ek(edep(depth), ec)?;
    let act = ek(env.ex(smdata(env, id)), ec)?;
    let r = |i, e| vast(env, i, e, ec, nd);
    if let (Some((k1, a, b)), Some((k2, x, y))) = (act.bin(), exp.bin()) {
        ck!(k1 == k2, ec);
        r(a, x)?;
        return r(b, y);
    }
    if let (Some((a, b, c)), A::LetE { ty, val, body }) = (act.as_let(), exp) {
        r(a, ty)?;
        r(b, val)?;
        return r(c, body);
    }
    match (act, exp) {
        (
            X::Proj {
                type_name: a,
                idx: i,
                struct_expr: s,
            },
            A::Proj {
                type_name: b,
                idx: j,
                struct_expr: t,
            },
        ) if env.nm(*a, b) && i == j => r(*s, t),
        (X::BVar(a), A::BVar(e)) if a == e => Ok(()),
        (X::Sort(l), A::Sort(e)) if env.ln(*l, *e) => Ok(()),
        (X::Lit(Elit::NatVal(a)), A::NatVal(e)) | (X::Lit(Elit::StrVal(a)), A::StrVal(e))
            if a == e =>
        {
            Ok(())
        }
        (X::Const { name, us: _ }, A::Const(e)) if env.nm(*name, e) => Ok(()),
        (X::Const { name, us }, A::ConstLevels(en, eu))
            if env.nm(*name, en)
                && us.len() == eu.len()
                && us.iter().zip(eu).all(|(&al, el)| lvl_match(env, al, el, 0)) =>
        {
            Ok(())
        }
        _ => Err(OE::ke(ec)),
    }
}
fn res_mono<'a>(dag: &'a Dag, nm: &str, k: Ek, ec: &'static str) -> R<(u32, &'a Ed, u64)> {
    let key = ek(dag.lk(nm), ec)?;
    let d = ek(dag.3.get(&key), ec)?;
    ek(
        dag_mono_ok(d.kind, k, &d.level_params, d.value_expr.is_some()),
        ec,
    )?;
    Ok((key, d, ek(d.value_expr, ec)?))
}
pub fn audit_option_b_export_nostd(raw: &[u8], b: &NoStdOptionBBinding) -> R<(Dag, Ar)> {
    let Apd(dag, axioms, _, amask) = Apd::parse_and_pin_axioms(raw, b.max_export_bytes)?;
    let ar = dag.audit_body(raw.len(), axioms, amask, b)?;
    Ok((dag, ar))
}
