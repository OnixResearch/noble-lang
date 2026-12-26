#![forbid(unsafe_code)]
use crate::{pqc_lms::encode_hex, recipe::*};
use alloc::{borrow::Cow, boxed::Box, format};
use core::cmp::Ordering as Ord;
pub use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::*,
    lean_kernel_ind_core as lki,
    tcb_parsers::{export_dag_parse_core as edp, strict_json_core as sjc},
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
    #[derive(Copy)]
    pub struct RecRule<E> { ctor: u32, nfields: u64, rhs: E }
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
        Axiom,
        Def { hints: Rh },
        Thm,
        Opaque,
        Quot { quot_kind: Qk },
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
    check_export_expr_depth as edep, optb_hash_expr_lit as heli, optb_hash_level_binary as hlb,
    optb_hash_level_zero as hl0, optb_u32_slice_contains as has32, AxiomPinnedExportDag as Apd,
    BinderInfo as Bi, ByteListLayout as Bl, ExportDeclDigestCtx as Ctx, ExportNameArena as Na,
    NdjsonCursor as Cur, OptionBDagCoreError as Oce, OptionBNoStdAuditReport as Ar,
    OptionBNoStdError as OE, OptionBNoStdExpectedDef as Edf, OptionBNoStdExpectedDefValue as Edv,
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
        Self::ke(e.error_code())
    }
}
fn ocl(ln: U, e: Oce) -> OE {
    if e == Oce::DuplicateKey {
        pe(format!("L{ln}: DuplicateKey: duplicate JSON key"))
    } else {
        e.into()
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
pub(crate) fn ax_mask(m: u8) -> V<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .enumerate()
        .filter(|&(i, _)| (m & (1u8 << i)) != 0)
        .map(|(_, &a)| a.into())
        .collect()
}
pub fn is_canonical_decimal_nat(s: &str) -> B {
    edp::is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(hex: &str) -> R<B3> {
    p(edp::decode_hex32_nostd(hex.as_bytes()))
}
pub(crate) fn push_ekids(expr: &Ex, st: &mut V6) {
    if let Some((_, a, b)) = expr.bin() {
        st.extend([a, b]);
    } else if let Some((t, v, b)) = expr.as_let() {
        st.extend([t, v, b]);
    } else if let Ex::Proj {
        type_name: _,
        idx: _,
        struct_expr: i,
    }
    | Ex::MData { inner: i } = expr
    {
        st.push(*i);
    }
}
fn unesc_raw<'a>(raw: &'a str, ln: U) -> R<Cow<'a, str>> {
    if !raw.as_bytes().contains(&b'\\') {
        return Ok(Cow::Borrowed(raw));
    }
    let mut buf = vec![0u8; raw.len()];
    let n = optb_unescape_json_bytes(raw.as_bytes(), &mut buf).map_err(|e| ocl(ln, e))?;
    buf.truncate(n);
    Ok(Cow::Owned(p(String::from_utf8(buf))?))
}
macro_rules! cfw {
    ($($f:ident($($a:ident : $t:ty),*) -> $r:ty);+ $(;)?) => {
        $(pub fn $f(&mut self $(, $a: $t)*) -> R<$r> { self.1.$f($($a),*).map_err(|e| self.ce(e)) })+
    };
}
pub struct NdjsonCursor<'a>(&'a str, JsonCursorCore<'a>);
impl<'a> Cur<'a> {
    pub fn new(src: &'a str, ln: U) -> Self {
        Self(src, JsonCursorCore::new(src.as_bytes(), ln))
    }
    pub fn expect_eof(&mut self) -> R {
        edp::check_ndjson_record_eof(self.1.bytes(), self.1.pos()).map_err(|_| self.err(""))?;
        self.1.set_pos(self.1.bytes().len());
        Ok(())
    }
    cfw! {
        expect_byte(exp: u8) -> ();
        parse_bool() -> B;
        parse_null() -> ();
        parse_u64() -> u64;
        parse_u64_pair(d: U) -> (u64, u64);
        skip_value(d: U) -> ();
    }
    im! {
        c;
        pub line_no() -> U => c.1.line_no();
        pub err(m: &str) -> OE => pe(format!("L{}:{}: {m}", c.1.line_no(), c.1.pos()));
        pub peek() -> O<u8> => c.1.peek();
        ce(e: Oce) -> OE => c.err(if e == Oce::DuplicateKey { "DuplicateKey: duplicate JSON key" } else { "" });
    }
    im! {
        mut c;
        pub skip_ws() => c.1.skip_ws();
        pub parse_int_raw_token() -> Result<&'a str, sjc::StrictJsonCoreError> => {
            let (s, e) = c.1.parse_int_span()?;
            Ok(&c.0[s..e])
        };
        pub parse_string_cow() -> R<Cow<'a, str>> => {
            let (rs, re) = c.1.scan_string_inner().map_err(|e| c.ce(e))?;
            unesc_raw(&c.0[rs..re], c.line_no())
        };
        pub parse_u64_vec(d: U) -> R<V6> => {
            let mut o = vec![];
            c.parse_array(d, |c, _| { o.push(c.parse_u64()?); Ok(()) })?;
            Ok(o)
        };
        pub parse_object(d: U, f: impl FnMut(&mut Self, &str) -> R) -> R<U> => c.parse_object_with(d, &|e| e, f);
        pub parse_array(d: U, f: impl FnMut(&mut Self, U) -> R) -> R<U> => c.delim(d, b'[', b']', &|e| e, f);
    }
    fn delim<E>(
        &mut self,
        d: U,
        op: u8,
        cl: u8,
        m: &impl Fn(OE) -> E,
        mut f: impl FnMut(&mut Self, U) -> Result<(), E>,
    ) -> Result<U, E> {
        edp::check_export_json_depth(d).map_err(|_| m(self.err("")))?;
        if self
            .1
            .open_container(op, cl, d)
            .map_err(|e| m(self.ce(e)))?
        {
            return Ok(0);
        }
        let mut i = 0;
        loop {
            f(self, i)?;
            i += 1;
            if !self.1.next_container(cl).map_err(|e| m(self.ce(e)))? {
                return Ok(i);
            }
        }
    }
    pub fn parse_object_with<E>(
        &mut self,
        d: U,
        m: &impl Fn(OE) -> E,
        mut f: impl FnMut(&mut Self, &str) -> Result<(), E>,
    ) -> Result<U, E> {
        let mut seen = vec![];
        self.delim(d, b'{', b'}', m, |c, _| {
            let ((rs, re), kh, dup) =
                c.1.scan_object_key_and_colon(&seen)
                    .map_err(|e| m(c.ce(e)))?;
            let k = unesc_raw(&c.0[rs..re], c.line_no()).map_err(m)?;
            ensure!(
                !dup,
                m(c.err(&format!("DuplicateKey: duplicate JSON key `{k}`")))
            );
            seen.push(kh);
            f(c, &k)
        })
    }
    pub fn parse_array_with<E>(
        &mut self,
        d: U,
        m: &impl Fn(OE) -> E,
        f: impl FnMut(&mut Self, U) -> Result<(), E>,
    ) -> Result<U, E> {
        self.delim(d, b'[', b']', m, f)
    }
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
        if k == 1 {
            h.u(s.as_bytes());
        }
    }
}
pub(crate) fn seg_fmt<'a>(segs: impl IntoIterator<Item = Seg<'a>>) -> String {
    let mut out = String::new();
    for (i, (k, s, v)) in segs.into_iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        if k == 1 {
            out.push_str(s);
        } else {
            wf!(&mut out, "#{v}");
        }
    }
    out
}
#[derive(Clone, Debug)]
pub struct ExportNameArena(
    V<(u32, O<String>, u64)>,
    M<(u32, O<String>, u64), u32>,
    V3,
    M<u64, u32>,
);
impl Na {
    im! {
        a;
        pub get_by_export_id(id: u64) -> O<u32> => U::try_from(id).ok().and_then(|i| a.2.get(i).copied()).or_else(|| a.3.get(&id).copied());
        pub lookup_dotted(d: &str) -> O<u32> => d
            .split('.')
            .filter(|_| !d.is_empty())
            .try_fold(0, |c, s| a.1.get(&(c, Some(s.into()), 0)).copied());
        pub matches_dotted_str(c: u32, e: &str) -> B => e
            .rsplit('.')
            .filter(|_| !e.is_empty())
            .try_fold(c, |c, s| (c != 0).then(|| &a.0[c as U]).filter(|x| x.1.as_deref() == Some(s)).map(|x| x.0))
            == Some(0);
        pub in_protected_namespace(c: u32, pre: &str) -> B => {
            let t = pre.trim_end_matches('.');
            let (ch, mut ps) = (a.chain(c), t.split('.'));
            !t.is_empty() && ch.iter().zip(&mut ps).all(|(&id, s)| a.0[id as U].1.as_deref() == Some(s)) && ps.next().is_none()
        };
        chain(c: u32) -> V3 => {
            let (mut c, mut b) = (c, vec![]);
            while c != 0 { b.push(c); c = a.0[c as U].0; }
            b.reverse();
            b
        };
        segs(c: u32) -> V<Seg<'_>> => a.chain(c).into_iter().map(|id| match &a.0[id as U] {
            (_, Some(s), _) => (1, s.as_str(), 0),
            (_, None, n) => (2, "", *n),
        }).collect();
        pub cmp_names(x: u32, y: u32) -> Ord => if x == y { Ord::Equal } else { seg_cmp(&a.segs(x), &a.segs(y)) };
        pub(crate) hash_h(c: u32, h: &mut H) => seg_hash(&a.segs(c), h);
        pub hash_into(c: u32, h: &mut blake3::Hasher) => {
            let mut w = H(h.clone());
            a.hash_h(c, &mut w);
            *h = w.0;
        };
        pub display(c: u32) -> String => seg_fmt(a.segs(c));
    }
    fn intern(&mut self, k: (u32, O<String>, u64)) -> R<u32> {
        if let Some(&id) = self.1.get(&k) {
            return Ok(id);
        }
        let id = p(u32::try_from(self.0.len()))?;
        self.0.push(k.clone());
        self.1.insert(k, id);
        Ok(id)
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
fn res_n(ns: &Na, id: u64) -> R<u32> {
    p(ns.get_by_export_id(id))
}
fn lk_lvl(lv: &M<u64, Lr>, nid: u64, rid: u64) -> R<Lr> {
    let x = lv.get(&rid).copied();
    verify_export_dag_ref_acyclic(nid, rid, x.is_some())?;
    p(x)
}
fn unesc_span(tr: &str, qs: U, qe: U, ln: U) -> R<String> {
    unesc_raw(&tr[qs + 1..qe - 1], ln).map(Cow::into_owned)
}
fn build_decl(dag: &mut Dag, tr: &str, ln: U, kind: Ek, obj: ParsedDeclObj) -> R<u32> {
    use {Ek::*, DD as D};
    let (ns, ds, ord, sc) = (&dag.0, &mut dag.3, &mut dag.4, obj.scalars);
    let rns = |sp: O<(U, U)>| -> R<V3> {
        sp.map_or(Ok(vec![]), |(s, e)| {
            Cur::new(&tr[s..e], ln)
                .parse_u64_vec(2)?
                .into_iter()
                .map(|id| res_n(ns, id))
                .collect()
        })
    };
    let lps = rns(Some(p(obj.lp_span)?))?;
    let ve = kind.requires_value_expr().then_some(sc.ids[2]).flatten();
    let nm = sc.ids[0].map(|id| res_n(ns, id)).transpose()?;
    let dup = nm.is_some_and(|n| ds.contains_key(&n));
    match verify_decl_scalars_admission(kind, &sc, nm.is_some(), ve.is_some(), dup, &lps) {
        Ok(_) => {}
        Err(Oce::DuplicateDecl) => {
            return Err(pe(format!(
                "duplicate declaration `{}`",
                ns.display(p(nm)?)
            )));
        }
        Err(Oce::UnsafeDecl) => return Err(pe("unsafe safety")),
        Err(e) => return Err(e.into()),
    }
    let (name, type_expr) = (p(nm)?, p(sc.ids[1])?);
    let [num_params, num_indices, num_fields, num_motives, num_minors, num_nested, cidx] = sc.nums;
    let [_, is_rec, is_reflexive, k] = sc.bools;
    let mut rules = vec![];
    if let Some((rs, re)) = obj.rules_span {
        Cur::new(&tr[rs..re], ln).parse_array(2, |c, _| {
            let (r1, nfields, rhs) = c.1.parse_rec_rule_obj(3).map_err(|e| c.ce(e))?;
            rules.push(Rr {
                ctor: res_n(ns, r1)?,
                nfields,
                rhs,
            });
            Ok(())
        })?;
    }
    let all = rns(obj.all_span)?;
    let detail = match kind {
        Axiom => D::Axiom,
        Def => D::Def {
            hints: sc.hints.unwrap_or(Rh::Regular(0)),
        },
        Thm => D::Thm,
        Opaque => D::Opaque,
        Quot => D::Quot {
            quot_kind: p(sc.quot_kind)?,
        },
        Ind => D::Ind {
            num_params,
            num_indices,
            all,
            ctors: rns(obj.ctors_span)?,
            is_rec,
            is_reflexive,
            num_nested,
        },
        Ctor => D::Ctor {
            induct: res_n(ns, p(sc.ids[3])?)?,
            cidx,
            num_params,
            num_fields,
        },
        Rec => D::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        },
    };
    ds.insert(
        name,
        Ed {
            name,
            kind,
            level_params: lps,
            type_expr,
            value_expr: ve,
            detail,
        },
    );
    ord.push(name);
    Ok(name)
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
    use IndBlockMemberKind as K;
    let (mut descs, mut pool) = (V::with_capacity(bm.len()), vec![]);
    for &nm in bm {
        let md = ds.get(&nm).ok_or("ind")?;
        let (k, ind, all, ok) = if let Some((_, a, _, _)) = md.detail.as_ind() {
            (K::Ind, nm, a, false)
        } else if let Some((a, _, _)) = md.detail.as_rec() {
            (K::Rec, 0, a, false)
        } else if let Some((i, _, _, _)) = md.detail.as_ctor() {
            let ok = ds
                .get(&i)
                .and_then(|pd| pd.detail.as_ind())
                .is_some_and(|(_, _, cs, _)| has32(cs, nm));
            (K::Ctor, i, &[][..], ok)
        } else {
            (K::NonInductive, 0, &[][..], false)
        };
        let st = if all.is_empty() { 0 } else { pool.len() };
        pool.extend_from_slice(all);
        descs.push(optb_ind_member_desc(k, nm, ind, st, all.len(), ok));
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
fn hash_lvl(lvl: El, mut ld: impl FnMut(u64) -> R<B3>, hn: impl Fn(u32, &mut H)) -> R<B3> {
    use El::*;
    Ok(match lvl {
        Zero => hl0(),
        Succ(a) => optb_hash_level_succ(&ld(a)?),
        Max(a, b) => hlb(false, &ld(a)?, &ld(b)?),
        IMax(a, b) => hlb(true, &ld(a)?, &ld(b)?),
        Param(nm) => {
            let mut h = H::raw(&optb_encode_level_param_prefix());
            hn(nm, &mut h);
            h.fin()
        }
    })
}
fn hash_expr<C>(
    expr: &Ex,
    ctx: &mut C,
    mut hl: impl FnMut(&mut C, u64) -> R<B3>,
    mut he: impl FnMut(&mut C, u64) -> R<B3>,
    hn: impl Fn(u32, &mut H),
) -> R<B3> {
    use Ex::*;
    if let Some((k, a, b)) = expr.bin() {
        return Ok(optb_hash_expr_bin(k, &he(ctx, a)?, &he(ctx, b)?));
    }
    if let Some((ty, val, body)) = expr.as_let() {
        return Ok(optb_hash_expr_let(
            &he(ctx, ty)?,
            &he(ctx, val)?,
            &he(ctx, body)?,
        ));
    }
    let hn_h = |is_p, n, v| {
        let (tb, tn) = optb_encode_expr_domain_tag(is_p);
        let mut h = H::raw(&tb[..tn]);
        hn(n, &mut h);
        h.u64(v);
        h
    };
    Ok(match expr {
        MData { inner: i } => he(ctx, *i)?,
        BVar(v) => optb_hash_expr_bvar(*v),
        Sort(l) => optb_hash_expr_sort(&hl(ctx, *l)?),
        Const { name: n, us } => {
            let mut h = hn_h(false, *n, us.len() as u64);
            for &u in us {
                h.u(&hl(ctx, u)?);
            }
            h.fin()
        }
        Proj {
            type_name: tn,
            idx: i,
            struct_expr: s,
        } => hn_h(true, *tn, *i).u(&he(ctx, *s)?).fin(),
        Lit(Elit::NatVal(s)) => heli(false, s.as_bytes()),
        Lit(Elit::StrVal(s)) => heli(true, s.as_bytes()),
        _ => unreachable!(),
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
        nm(id: u32) => s.0.hn(id, &mut s.1);
        pub(crate) names(ids: &[u32]) => { s.1.u64(ids.len() as u64); for &id in ids { s.nm(id); } };
        pub(crate) expr(id: u64, deps: &mut O<&mut S3>) -> R => {
            let d = expr_merkle(s.0, id, s.2, s.3, 0)?;
            s.1.u(&d);
            if let Some(ds) = deps.as_deref_mut() { cdeps(s.0, id, false, ds)?; }
            Ok(())
        };
        pub(crate) opt_expr(v: O<u64>, deps: &mut O<&mut S3>) -> R => {
            s.1.fl(v.is_some());
            if let Some(id) = v { s.expr(id, deps)?; }
            Ok(())
        };
        head_core(id: u32, d: &Ed, deps: &mut O<&mut S3>) -> R => {
            s.1.cs(d.kind.as_str());
            s.nm(id);
            s.names(&d.level_params);
            s.expr(d.type_expr, deps)
        };
        pub(crate) header(dom: &str, id: u32, d: &Ed, deps: &mut O<&mut S3>) -> R => {
            s.1.cs(dom);
            s.head_core(id, d, deps)?;
            s.opt_expr(d.value_expr, deps)
        };
        dtag(k: Ek, m: Dhm) => {
            let (b, n) = optb_encode_detail_tag(k, m);
            s.1.u(&b[..n]);
        };
        leaf(k: Ek, m: Dhm, hi: O<Rh>, qk: O<Qk>) => {
            let (b, n) = optb_encode_detail_leaf(k, m, hi, qk);
            s.1.u(&b[..n]);
        };
        ord_names(mc: B, ns: &[&[u32]], b: &[u8]) => {
            if mc { for xs in ns { s.names(xs); } }
            s.1.u(b);
            if !mc { for xs in ns { s.names(xs); } }
        };
        pub(crate) mdet(det: B, d: &DD, deps: &mut O<&mut S3>) -> R => {
            if det { s.detail(d, Dhm::OptB, deps)?; }
            Ok(())
        };
        pub(crate) full(dom: &str, id: u32, d: &Ed, mode: Dhm) -> R => {
            s.header(dom, id, d, &mut None)?;
            s.detail(&d.detail, mode, &mut None)
        };
    }
    pub(crate) fn detail(&mut self, det: &DD, mode: Dhm, deps: &mut O<&mut S3>) -> R {
        use DeclDetail::*;
        let (s, mc) = (self, mode == Dhm::MeaningClosure);
        match det {
            Axiom => s.leaf(Ek::Axiom, mode, None, None),
            Thm => s.leaf(Ek::Thm, mode, None, None),
            Opaque => s.leaf(Ek::Opaque, mode, None, None),
            Def { hints } => s.leaf(Ek::Def, mode, Some(*hints), None),
            Quot { quot_kind } => s.leaf(Ek::Quot, mode, None, Some(*quot_kind)),
            Ind {
                num_params: np,
                num_indices: ni,
                all,
                ctors,
                is_rec: r,
                is_reflexive: rx,
                num_nested: nn,
            } => {
                let (b, n) = optb_encode_ind_head(mode, *np, *ni);
                s.1.u(&b[..n]);
                s.ord_names(mc, &[all, ctors], &optb_encode_ind_tail(*r, *rx, *nn));
            }
            Ctor {
                induct: ind,
                cidx: c,
                num_params: np,
                num_fields: nf,
            } => {
                s.dtag(Ek::Ctor, mode);
                s.nm(*ind);
                s.1.u(&optb_encode_ctor_nums(*c, *np, *nf));
            }
            Rec {
                all,
                num_params: np,
                num_indices: ni,
                num_motives: nm,
                num_minors: nmin,
                rules,
                k,
            } => {
                s.dtag(Ek::Rec, mode);
                s.ord_names(
                    mc,
                    &[all],
                    &optb_encode_rec_scalars(*np, *ni, *nm, *nmin, *k),
                );
                s.1.u64(rules.len() as u64);
                for &Rr { ctor, nfields, rhs } in rules {
                    s.nm(ctor);
                    s.1.u64(nfields);
                    s.expr(rhs, deps)?;
                }
            }
        }
        Ok(())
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
    let x = hash_lvl(
        p(env.lv(id))?,
        |a| lvl_merkle(env, a, lm, nd),
        |n, h| env.hn(n, h),
    )?;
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
        dh.mdet(det, &decl.detail, &mut od)?;
        if let Some(sibs) = env.sb(nm) {
            for &sib in sibs {
                ctx.authorized.insert(sib);
                if let Some(sd) = (sib != nm).then(|| env.dc(sib)).flatten() {
                    dh.1.u(b"ind-sib:");
                    dh.head_core(sib, sd, &mut od)?;
                    dh.mdet(det, &sd.detail, &mut od)?;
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
    if !cyc {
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
    fn run(&self, first: BeTask, cap: U) -> R<V<u8>> {
        use {BeNodeView as Bv, BeStepAction as Bs};
        let (mut ts, mut tl, mut ls, mut ll, mut out, mut nv) =
            (vec![BTE; cap], 0, vec![], 0, vec![], None);
        let mut m = BeEvalMachine::new_with_task(self.1, first, &mut ts, &mut tl)?;
        loop {
            if tl + 8 > ts.len() {
                ts.resize(tl + 64, BTE);
            }
            if ll + 4 > ls.len() {
                ls.resize(ll + 64, BLE);
            }
            match m.step(nv.take(), &mut ts, &mut tl, &mut ls, &mut ll)? {
                Bs::Done => return Ok(out),
                Bs::EmitByte(b) => out.push(b),
                Bs::AuthConst(nm) => (self.2)(nm, &self.0.dp(nm))?,
                Bs::FetchExpr(id) => {
                    nv = Some(match self.0.ex(id) {
                        Some(Ex::MData { inner: i }) => Bv::MData(*i),
                        Some(Ex::BVar(x)) => Bv::BVar(*x),
                        Some(Ex::App {
                            fn_expr: f,
                            arg_expr: a,
                        }) => Bv::App(*f, *a),
                        Some(Ex::Const { name: n, us }) => Bv::const_node(
                            *n,
                            self.0.dp(*n).as_bytes(),
                            us.len(),
                            us.first().is_some_and(|&l| self.0.lv(l) == Some(El::Zero)),
                            (!self.1)
                                .then(|| self.0.dc(*n))
                                .flatten()
                                .filter(|d| d.kind == Ek::Def && d.level_params.is_empty())
                                .and_then(|d| d.value_expr),
                        ),
                        Some(Ex::Lit(Elit::NatVal(v))) => optb_be_nat_view(v.as_bytes()),
                        Some(e) => e.as_let().map_or(Bv::Other, |(t, v, b)| Bv::Let(t, v, b)),
                        None => Bv::Other,
                    });
                }
            }
        }
    }
    pub(crate) fn vlist(&self, t: &Bet, layout: Bl, lets: B) -> R {
        self.run(BeTask::check_list(t.0, layout, lets), 16)
            .map(|_| ())
    }
    pub(crate) fn decode(&self, id: u64, layout: Bl) -> R<V<u8>> {
        self.run(BeTask::decode_list(id, layout), 64)
    }
}
impl_getters!(ExportDag {
    cref names at 0: Na,
    cref decls at 3: M<u32, Ed>,
    ref decl_order at 4: [u32],
    cref axioms at 6: S3,
    copy top_level_decl_count at 8: U,
    copy raw_blake3 at 9: B3,
});
impl Dag {
    pub fn new_empty() -> Self {
        Self(
            Na(vec![(0, None, 0)], M::new(), vec![0], M::new()),
            M::from([(0, Lr(El::Zero, hl0(), 0))]),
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
    im!(mut s; pub finish_raw_blake3(b3: B3) => s.9 = b3);
    pub fn parse_ndjson(raw: &[u8], max_bytes: U) -> R<Self> {
        check_export_raw_len(raw.len(), max_bytes)?;
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (i, line) in raw.split(|&b| b == b'\n').enumerate() {
            any |= dag.ingest_ndjson_line(line, i + 1)?;
        }
        ck!(any, E_P);
        dag.9 = blake3_bytes(raw);
        Ok(dag)
    }
    pub fn ingest_ndjson_line(&mut self, raw: &[u8], ln: U) -> R<B> {
        use {Ek::*, Ex::*, ParsedNdjsonRecord as Pr, RawParsedExpr as Re, RawParsedLevel as Rl};
        let Some((os, oe, rec)) = (match optb_parse_ndjson_line_record(raw) {
            Ok(v) => v,
            Err(Oce::LineTooLong) => return Err(pe(format!("L{ln}: byte limit"))),
            Err(e) => return Err(ocl(ln, e)),
        }) else {
            return Ok(false);
        };
        let tr = p(core::str::from_utf8(&raw[os..oe]))?;
        match rec {
            Pr::Meta(qs, qe) => self.7 = Some(unesc_span(tr, qs, qe, ln)?),
            Pr::Name(id, pre, sp, val) => {
                let ns = &mut self.0;
                let po = ns.get_by_export_id(pre);
                let ts = sp.map(|(qs, qe)| unesc_span(tr, qs, qe, ln)).transpose()?;
                if let Some(s) = &ts {
                    p(edp::check_parent_ref_strictly_prior(id, pre, po.is_some()))?;
                    p(edp::validate_export_str_segment(s.as_bytes()))?;
                }
                let c = ns.intern((p(po)?, ts, val))?;
                if p(edp::check_export_id_insert(
                    id,
                    ns.2.len(),
                    !ns.3.is_empty(),
                    ns.get_by_export_id(id).is_some(),
                ))? {
                    ns.2.push(c);
                } else {
                    ns.3.insert(id, c);
                }
            }
            Pr::Level(id, rl) => {
                let (ns, lv) = (&self.0, &mut self.1);
                let (l, n) = match rl {
                    Rl::Succ(a) => (El::Succ(a), lk_lvl(lv, id, a)?.2.saturating_add(1)),
                    Rl::Max(a, b) => (El::Max(a, b), u32::MAX),
                    Rl::IMax(a, b) => (El::IMax(a, b), u32::MAX),
                    Rl::Param(n) => (El::Param(res_n(ns, n)?), u32::MAX),
                };
                let h = hash_lvl(l, |q| Ok(lk_lvl(lv, id, q)?.1), |x, h| ns.hash_h(x, h))?;
                ck!(lv.insert(id, Lr(l, h, n)).is_none(), E_P);
            }
            Pr::Expr(id, re) => {
                let (ns, lv, ex) = (&self.0, &self.1, &mut self.2);
                let e = match re {
                    Re::BVar(v) => BVar(v),
                    Re::Sort(l) => Sort(l),
                    Re::Const(n, us_s, us_e) => Const {
                        name: res_n(ns, n)?,
                        us: Cur::new(&tr[us_s..us_e], ln).parse_u64_vec(2)?,
                    },
                    Re::App(fn_expr, arg_expr) => App { fn_expr, arg_expr },
                    Re::MData(inner) => MData { inner },
                    Re::Proj(tn, idx, struct_expr) => Proj {
                        type_name: res_n(ns, tn)?,
                        idx,
                        struct_expr,
                    },
                    Re::Binder(bk, b) => {
                        let (binder_name, binder_info, ty, body) = (
                            b.name.map_or(Ok(0), |n| res_n(ns, n))?,
                            Bi::from_tag(b.binder_info_tag),
                            b.ty,
                            b.body,
                        );
                        match bk {
                            0 => Lam {
                                binder_name,
                                binder_info,
                                ty,
                                body,
                            },
                            1 => ForallE {
                                binder_name,
                                binder_info,
                                ty,
                                body,
                            },
                            _ => LetE {
                                decl_name: binder_name,
                                ty,
                                val: p(b.val)?,
                                body,
                                nondep: b.nondep,
                            },
                        }
                    }
                    Re::Lit(is_s, qs, qe) => {
                        let sv = unesc_span(tr, qs, qe, ln)?;
                        Lit(if is_s {
                            Elit::StrVal(sv)
                        } else {
                            Elit::NatVal(sv)
                        })
                    }
                };
                let d = hash_expr(
                    &e,
                    &mut (),
                    |_, q| Ok(lk_lvl(lv, 0, q)?.1),
                    |_, q| {
                        let x = ex.get(&q);
                        verify_export_dag_ref_acyclic(id, q, x.is_some())?;
                        p(x.map(|y| y.1))
                    },
                    |n, h| ns.hash_h(n, h),
                )?;
                ck!(ex.insert(id, Er(e, d)).is_none(), E_P);
            }
            Pr::Decl(kind, obj) => {
                let nm = build_decl(self, tr, ln, kind, obj)?;
                if kind == Axiom {
                    self.6.insert(nm);
                }
                self.8 += 1;
            }
            Pr::IndBlock(is_unsafe, spans) => {
                verify_ind_block_header(is_unsafe).map_err(|_| pe("unsafe ind"))?;
                let (mut bt, mut bm) = (vec![], vec![]);
                for (kind, sp) in [Ind, Ctor, Rec].into_iter().zip(spans) {
                    if let Some((a, b)) = sp {
                        Cur::new(&tr[a..b], ln).parse_array(2, |c, _| {
                            let obj = c.1.parse_decl_obj(3).map_err(|e| c.ce(e))?;
                            let nm = build_decl(self, c.0, ln, kind, obj)?;
                            if kind == Ind {
                                bt.push(nm);
                            }
                            bm.push(nm);
                            Ok(())
                        })?;
                    }
                }
                val_ind_blk(&self.3, &bt, &bm).map_err(pe)?;
                for t in bt {
                    self.5.insert(t, bm.clone());
                }
                self.8 += 1;
            }
        }
        Ok(true)
    }
    im! {
        s;
        pub get_level(id: u64) -> O<El> => s.1.get(&id).map(|r| r.0);
        pub level_nat_val(id: u64) -> O<u64> => s.1.get(&id).and_then(|l| (l.2 != u32::MAX).then_some(l.2 as u64));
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
            ck!(matches!(d.kind, Ek::Ind | Ek::Ctor | Ek::Rec), E_P);
            let (mut lm, mut em) = (M::new(), M::new());
            let mut dh = DH::new(s, H::raw(&[]), &mut lm, &mut em);
            dh.full(PINNED_NESTED_DETAIL_DOMAIN, did, d, Dhm::OptB)?;
            Ok(dh.finish())
        };
    }
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &S3, ctx: &str) -> R {
        ensure!(auth.contains(&nm), oerr(E_B, ctx));
        Ok(())
    }
    pub(crate) fn is_pinned_lean435_nested_decl(&self, id: u32) -> B {
        classify_pinned_lean_syntax_decl(self.dp(id).as_bytes()).is_some_and(|k| {
            self.fresh_dig(id)
                .ok()
                .zip(self.compute_nested_detail_digest(id).ok())
                .is_some_and(|(m, d)| lki::verify_pinned_nested_decl_digests(k, &m, &d))
        })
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
        use Ast::*;
        match self {
            App(a, b) => Some((0, a, b)),
            Lam { ty: a, body: b } => Some((1, a, b)),
            ForallE { ty: a, body: b } => Some((2, a, b)),
            _ => None,
        }
    }
    pub(crate) fn visit_consts<E>(
        &self,
        max_n: U,
        on_lim: impl FnOnce() -> E,
        mut f: impl FnMut(&str, B) -> Result<B, E>,
    ) -> Result<B, E> {
        use Ast::*;
        let (mut st, mut vis) = (vec![self], 0usize);
        while let Some(n) = st.pop() {
            vis = vis.saturating_add(1);
            ensure!(vis <= max_n, on_lim());
            if let Some((_, a, b)) = n.bin() {
                st.extend([a, b]);
                continue;
            }
            match n {
                Const(s) | ConstLevels(s, _) if f(s, false)? => return Ok(true),
                LetE { ty, val, body } => st.extend([&**ty, &**val, &**body]),
                Proj {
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
    sealed_record! {
        pub struct VerifiedPinnedAxiom(0 ref name: String => str, 1 cref digest: B3)
    }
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
fn chk_ax(nm: String, act: B3, ok_n: B, ok_p: B) -> R<Vpa> {
    match Vpa::verify(nm.clone(), act, ok_n, ok_p) {
        Ok(w) => Ok(w),
        Err(edp::ExportDagParseCoreError::InvalidRecordEnvelope) => {
            Err(oerr(E_F, format!("forbidden axiom `{nm}`")))
        }
        Err(_) => Err(oerr(
            E_B,
            format!("forged axiom `{nm}` Merkle digest `{}`", encode_hex(&act)),
        )),
    }
}
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag(Dag, V<String>, V<Vpa>, u8);
impl_getters!(AxiomPinnedExportDag {
    cref dag at 0: Dag,
    ref verified_axioms at 1: [String],
    ref verified_axiom_witnesses at 2: [Vpa],
});
impl Apd {
    pub fn parse_and_pin_axioms(raw: &[u8], max_bytes: U) -> R<Self> {
        let (dag, mut ctx, mut mask, mut wits) =
            (Dag::parse_ndjson(raw, max_bytes)?, Ctx::new(), 0u8, vec![]);
        for &ax in &dag.6 {
            let nm = dag.dp(ax);
            let act = tdig_fresh(&dag, ax, &mut ctx, 0, false)?.0;
            let (ok_n, ok_p, bit) = optb_classify_axiom_pin(nm.as_bytes(), &act, None);
            wits.push(chk_ax(nm, act, ok_n, ok_p)?);
            mask |= bit;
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
                deps.extend(env.lk(match l {
                    Elit::NatVal(_) => "Nat",
                    Elit::StrVal(_) => "String",
                }));
            }
            _ => {}
        }
        push_ekids(e, &mut st);
    }
    Ok(())
}
fn lvl_match<E: EV + ?Sized>(env: &E, id: u64, exp: &Lvl, d: U) -> B {
    let Ok(nd) = edep(d) else {
        return false;
    };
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
    let d = ek(dag.3.get(&key).filter(|d| d.kind == k), ec)?;
    ek(
        verify_decl_checked(d.kind, &d.level_params, d.value_expr.is_some(), true),
        ec,
    )?;
    Ok((key, d, ek(d.value_expr, ec)?))
}
pub fn audit_option_b_export_nostd(raw: &[u8], b: &NoStdOptionBBinding) -> R<(Dag, Ar)> {
    let Apd(dag, axioms, _, amask) = Apd::parse_and_pin_axioms(raw, b.max_export_bytes)?;
    let fver: String = p(dag.format_version())?.into();
    verify_export_dag_meta_record(fver.as_bytes(), raw.len(), b.max_export_bytes)?;
    let (mut ctx, mut lm, mut em) = (Ctx::new(), M::new(), M::new());
    let mut tdig = |id| tdig_env(&dag, id, &mut ctx, &mut lm, &mut em, 0, false).map(|x| x.0);
    for (dn, exp) in &b.pinned_base_decls {
        let key = ek(dag.lk(dn).filter(|k| dag.3.contains_key(k)), E_B)?;
        let act = tdig(key)?;
        if dag.6.contains(&key) {
            let (ok_n, ok_p, _) = optb_classify_axiom_pin(dn.as_bytes(), &act, Some(exp));
            chk_ax(dn.clone(), act, ok_n, ok_p)?;
        } else {
            verify_pinned_base_decl_digest(false, dn.as_bytes(), &act, exp)?;
        }
    }
    let (auth, d3) = (ctx.authorized, &dag.3);
    macro_rules! gd {
        ($id:expr, $m:ident) => {
            d3.get(&$id).and_then(|x| x.detail.$m().map(|v| (x, v)))
        };
    }
    let pin = |id| dag.is_pinned_lean435_nested_decl(id);
    for (&did, d) in d3 {
        let in_ns = b
            .protected_namespaces
            .iter()
            .any(|p| dag.0.in_protected_namespace(did, p));
        let (dn, lps, hv) = (d.name, &d.level_params, d.value_expr.is_some());
        let qk = match d.detail {
            DD::Quot { quot_kind } => Some(quot_kind),
            _ => None,
        };
        let ind_s = d
            .detail
            .as_ind()
            .map(|(_, all, _, nn)| (nn, pin(dn), has32(all, dn)));
        verify_decl_audit_header(
            in_ns,
            auth.contains(&did),
            d.kind,
            lps,
            hv,
            qk,
            qk.is_some_and(|q| dag.nm(dn, q.expected_name())),
            ind_s,
        )?;
        if let Some((np, all, ctors, nn)) = d.detail.as_ind() {
            for &sib in all {
                let (sd, (snp, sa, _, snn)) = p(gd!(sib, as_ind))?;
                verify_ind_sib_cross(lps, np, all, nn, &sd.level_params, snp, sa, snn, pin(sib))?;
            }
            for (ci, &cn) in ctors.iter().enumerate() {
                let (cd, (i, cidx, cnp, _)) = p(gd!(cn, as_ctor))?;
                verify_ind_ctor_cross(dn, lps, np, ci, &cd.level_params, i, cidx, cnp)?;
            }
        } else if let Some((ind, cidx, np, _)) = d.detail.as_ctor() {
            let (id, (pnp, _, pc, _)) = p(gd!(ind, as_ind))?;
            verify_ctor_parent_cross(hv, dn, lps, np, cidx, &id.level_params, pnp, pc)?;
        } else if let Some((all, np, rules)) = d.detail.as_rec() {
            let &f = p(all.first())?;
            let (_, (pnp, pa, _, pnn)) = p(gd!(f, as_ind))?;
            let rok = rules
                .iter()
                .all(|r| gd!(r.ctor, as_ctor).is_some_and(|(_, (_, _, _, nf))| r.nfields == nf));
            verify_rec_parent_cross(hv, np, all, pnp, pa, pnn, pin(dn), pin(f), rok)?;
        }
    }
    let res = |n, k, c| res_mono(&dag, n, k, c);
    let (_, thm, _) = res(&b.theorem_name, Ek::Thm, E_T)?;
    vast(&dag, thm.type_expr, &b.expected_statement, E_S, 0)?;
    let (ttb, mut vb, mut evs) = (
        dag.expr_merkle_digest(thm.type_expr)?,
        S::new(),
        vec![thm.type_expr],
    );
    for Edf { name, expected } in &b.expected_defs {
        let key = match expected {
            Edv::ExactDefValueAst(ast) => {
                let (k, _, v) = res(name, Ek::Def, E_D)?;
                vast(&dag, v, ast, E_D, 0)?;
                evs.push(v);
                k
            }
            Edv::ByteListMatchingBlake3 {
                layout,
                expected_blake3: eb,
                expected_len: el,
            } => {
                let (k, d, v) = res(name, Ek::Def, E_A)?;
                let dec = dag.dec_bytes(Some((d.type_expr, false)), v, *layout, &auth)?;
                verify_decoded_artifact_bytes_match(dec.len(), *el, &blake3_bytes(&dec), eb)?;
                k
            }
        };
        vb.insert(key);
    }
    let mut closed = true;
    for eid in evs {
        let mut deps = S::new();
        cdeps(&dag, eid, false, &mut deps)?;
        closed &= deps.iter().all(|d| auth.contains(d) || vb.contains(d));
    }
    let aw = verify_base_closure_audit_summary(
        amask,
        closed,
        &dag.9,
        &ttb,
        [dag.3.len(), dag.8, b.pinned_base_decls.len(), vb.len()],
    )?;
    let raw_b3 = dag.9;
    Ok((
        dag,
        Ar(
            raw_b3,
            fver,
            b.theorem_name.clone(),
            ttb,
            aw.decl_count(),
            aw.top_level_decl_count(),
            axioms,
            aw.verified_base_decls(),
            aw.value_bound_defs(),
        ),
    ))
}
