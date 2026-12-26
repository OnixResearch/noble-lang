#![forbid(unsafe_code)]
use crate::{pqc_lms::encode_hex, recipe::*};
use alloc::{borrow::Cow, boxed::Box, format};
use core::{cmp::Ordering as Ord, marker::PhantomData as Pd};
use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core as dce;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness;
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::{
    RecRule, VerifiedDagExprTableWitness, VerifiedDagTheoremShapeWitness,
};
pub use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::*;
use noble_pcc_elf_core::tcb_parsers::{export_dag_parse_core as edp, optb_dag_env_core::*};
pub(crate) mod t {
    pub(crate) use super::{der_c, der_eq, im, pub_codes};
    pub use super::{
        ExportDag as Dag, ExportDecl as Ed, ExportDeclDetail as DD, ExportDeclKind as Ek,
        ExportExpr as Ex, ExportLevel as El, ExportLit as Elit, ExportRecRule as Rr,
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
pub(crate) struct Ops;
impl dce::CoreStrOps<String> for Ops {
    im! {
        _o;
        s_new() -> String => String::new();
        s_from_utf8(bs: &[u8]) -> O<String> => String::from_utf8(bs.to_vec()).ok();
        s_clone(s: &String) -> String => s.clone();
    }
    fn s_as_str<'a>(&self, s: &'a String) -> &'a str {
        s.as_str()
    }
}
impl<T> dce::CoreVecOps<V<T>, T> for Ops {
    im! {
        _o;
        v_new() -> V<T> => V::new();
        v_with_cap(c: U) -> V<T> => V::with_capacity(c);
        v_len(v: &V<T>) -> U => v.len();
        v_push(v: &mut V<T>, x: T) => v.push(x);
        v_pop(v: &mut V<T>) -> O<T> => v.pop();
        v_truncate(v: &mut V<T>, n: U) => v.truncate(n);
    }
    fn v_slice<'a>(&self, v: &'a V<T>) -> &'a [T] {
        v.as_slice()
    }
    fn v_mut_slice<'a>(&self, v: &'a mut V<T>) -> &'a mut [T] {
        v.as_mut_slice()
    }
}
impl<K: core::cmp::Ord, V_> dce::CoreMapOps<M<K, V_>, K, V_> for Ops {
    im! {
        _o;
        m_new() -> M<K, V_> => M::new();
        m_len(m: &M<K, V_>) -> U => m.len();
        m_contains(m: &M<K, V_>, k: &K) -> B => m.contains_key(k);
        m_insert_fresh(m: &mut M<K, V_>, k: K, v: V_) -> B => m.insert(k, v).is_none();
        m_insert(m: &mut M<K, V_>, k: K, v: V_) => { m.insert(k, v); };
    }
    fn m_get<'a>(&self, m: &'a M<K, V_>, k: &K) -> O<&'a V_> {
        m.get(k)
    }
    fn m_get_mut<'a>(&self, m: &'a mut M<K, V_>, k: &K) -> O<&'a mut V_> {
        m.get_mut(k)
    }
}
impl<T: core::cmp::Ord> dce::CoreSetOps<S<T>, T> for Ops {
    im! {
        _o;
        t_new() -> S<T> => S::new();
        t_contains(s: &S<T>, v: &T) -> B => s.contains(v);
        t_insert(s: &mut S<T>, v: T) -> B => s.insert(v);
        t_remove(s: &mut S<T>, v: &T) -> B => s.remove(v);
    }
}
impl dce::CoreSetCollectU32<S3, V3> for Ops {
    fn t_collect_u32(&self, s: &S3, out: &mut V3) {
        out.extend(s.iter().copied());
    }
}
impl dce::CoreVecCloneU32<V3> for Ops {
    fn v_clone_u32(&self, v: &V3) -> V3 {
        v.clone()
    }
}
impl dce::CoreDagHasher for H {
    fn h_raw(p: &[u8]) -> Self {
        Self::raw(p)
    }
    fn h_dom(d: &str) -> Self {
        Self::dom(d)
    }
    im!(mut h; h_bytes(b: &[u8]) => { h.u(b); }; h_bool(v: B) => { h.fl(v); }; h_cstr(s: &str) => { h.cs(s); }; h_u64(v: u64) => { h.u64(v); });
    fn h_fin(&self) -> B3 {
        self.fin()
    }
}
pub type Decl<E> = dce::CoreDecl<E, V3, DeclDetail<E>>;
pub type DeclDetail<E> = dce::CoreDeclDetail<V3, V<RecRule<E>>>;
pub type ExportLit = dce::CoreExportLit<String>;
pub type OptionBNoStdExpectedDef = dce::CoreOptionBNoStdExpectedDef<String, Edv>;
pub type OptionBNoStdExpectedDefValue = dce::CoreOptionBNoStdExpectedDefValue<Ast>;
pub type NoStdOptionBBinding =
    dce::CoreNoStdOptionBBinding<String, Ast, V<Edf>, M<String, B3>, V<String>>;
pub(crate) trait DeclDetailExt<E> {
    fn as_ind(&self) -> O<(u64, &[u32], &[u32], u64)>;
    fn as_ctor(&self) -> O<(u32, u64, u64, u64)>;
    fn as_rec(&self) -> O<(&[u32], u64, &[RecRule<E>])>;
    fn as_core(&self) -> DagDetailRef<'_>;
}
impl<E> DeclDetailExt<E> for DeclDetail<E> {
    im! {
        d;
        as_ind() -> O<(u64, &[u32], &[u32], u64)> => dce::dag_detail_as_ind(&Ops, d);
        as_ctor() -> O<(u32, u64, u64, u64)> => dce::dag_detail_as_ctor(d);
        as_rec() -> O<(&[u32], u64, &[RecRule<E>])> => dce::dag_detail_as_rec(&Ops, d);
        as_core() -> DagDetailRef<'_> => dce::dag_detail_as_core(&Ops, d);
    }
}
der_eq! {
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
}
pub type ExportRecRule = RecRule<u64>;
pub type ExportDecl = Decl<u64>;
pub type ExportDeclDetail = DeclDetail<u64>;
#[derive(Default)]
pub struct ExportDeclDigestCtx {
    pub visiting: S3,
    pub decl_memo: M<u32, B3>,
    pub authorized: S3,
}
impl ExportDeclDigestCtx {
    pub fn new() -> Self {
        Self::default()
    }
}
sealed_record! {
    pub struct OptionBNoStdAuditReport(
        0 copy export_blake3: B3, 1 ref format_version: String => str, 2 ref theorem_name: String => str,
        3 copy theorem_type_blake3: B3, 4 copy decl_count: U, 5 copy top_level_decl_count: U,
        6 ref axioms: V<String> => [String], 7 copy verified_base_decls: U, 8 copy value_bound_defs: U,
    )
}
sealed_record! { pub struct VerifiedPinnedAxiom(0 ref name: String => str, 1 ref digest: B3) }
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag(Dag, V<String>, V<Vpa>, u8);
impl_getters!(AxiomPinnedExportDag {
    cref dag at 0: Dag, ref verified_axioms at 1: [String], ref verified_axiom_witnesses at 2: [Vpa],
});
define_coded_error!(OptionBNoStdError, fn oerr);
use {
    AxiomPinnedExportDag as Apd, BinderInfo as Bi, ByteListLayout as Bl,
    ExportDeclDigestCtx as Ctx, ExportNameArena as Na, OptionBDagCoreError as Oce,
    OptionBNoStdAuditReport as Ar, OptionBNoStdError as OE, OptionBNoStdExpectedDef as Edf,
    OptionBNoStdExpectedDefValue as Edv, OptionBNoStdExprAst as Ast, OptionBNoStdLevelAst as Lvl,
    VerifiedPinnedAxiom as Vpa, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH as E_A,
    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH as E_B, E_NOSTD_OPTB_DEF_VALUE_MISMATCH as E_D,
    E_NOSTD_OPTB_FORBIDDEN_AXIOM as E_F, E_NOSTD_OPTB_PARSE_INVALID as E_P,
    E_NOSTD_OPTB_STMT_MISMATCH as E_S, E_NOSTD_OPTB_THEOREM_MISSING as E_T,
};
type R<T = ()> = Result<T, OE>;
pub(crate) type V6 = V<u64>;
pub(crate) type S6 = S<u64>;
type VI = V<noble_pcc_elf_core::dag_scc_core::IndBlockMemberDesc>;
type DMap = M<u64, B3>;
type Seg<'a> = (u8, &'a str, u64);
impl From<Oce> for OE {
    fn from(e: Oce) -> Self {
        Self::new(e.error_code(), dag_err_str(e))
    }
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
        .filter(|&(i, _)| dce::dag_ax_mask_has_bit(m, i))
        .map(|(_, &a)| a.into())
        .collect()
}
pub fn is_canonical_decimal_nat(s: &str) -> B {
    edp::is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(h: &str) -> R<B3> {
    p(edp::decode_hex32_nostd(h.as_bytes()))
}
pub(crate) fn unesc_raw<'a>(r: &'a str, _ln: U) -> R<Cow<'a, str>> {
    if !dce::dag_needs_json_unescape(r.as_bytes()) {
        return Ok(Cow::Borrowed(r));
    }
    let mut b = vec![0; r.len()];
    let n = optb_unescape_json_bytes(r.as_bytes(), &mut b)?;
    b.truncate(n);
    Ok(Cow::Owned(p(String::from_utf8(b))?))
}
pub struct NdjsonCursor<'a>(pub &'a str, pub JsonCursorCore<'a>);
fn dsegs<'a>(xs: impl IntoIterator<Item = Seg<'a>>) -> V<dce::DagSegElem<'a>> {
    xs.into_iter()
        .map(|(k, s, n)| (k, s.as_bytes(), n))
        .collect()
}
impl dce::DagHashSink for H {
    im!(mut h; hs_bytes(bs: &[u8]) => { h.u(bs); }; hs_u64(v: u64) => { h.u64(v); });
}
pub(crate) fn seg_cmp(a: &[Seg<'_>], b: &[Seg<'_>]) -> Ord {
    dce::dag_seg_cmp_slices(&dsegs(a.iter().copied()), &dsegs(b.iter().copied())).cmp(&0)
}
pub(crate) fn seg_hash(segs: &[Seg<'_>], h: &mut H) {
    dce::dag_seg_hash_into(&dsegs(segs.iter().copied()), h);
}
pub(crate) fn seg_fmt<'a>(segs: impl IntoIterator<Item = Seg<'a>>) -> String {
    let ds = dsegs(segs);
    let mut b = vec![0; dce::dag_seg_fmt_len(&ds)];
    let n = dce::dag_seg_fmt_into(&ds, &mut b);
    b.truncate(n);
    String::from_utf8(b).unwrap_or_default()
}
type CoreNa = dce::CoreExportNameArena<
    String,
    V<DagNameEntry>,
    V<u8>,
    M<(u32, O<String>, u64), u32>,
    V3,
    M<u64, u32>,
>;
#[derive(Clone, Debug)]
pub struct ExportNameArena(CoreNa);
impl Na {
    pub fn new_root() -> Self {
        Self(CoreNa::new_root(&Ops))
    }
    im! {
        a;
        pub get_by_export_id(id: u64) -> O<u32> => a.0.get_by_export_id(&Ops, id);
        pub lookup_dotted(d: &str) -> O<u32> => a.0.lookup_dotted(&Ops, d);
        pub matches_dotted_str(c: u32, e: &str) -> B => a.0.matches_dotted_str(&Ops, c, e);
        pub in_protected_namespace(c: u32, p_: &str) -> B => a.0.in_protected_namespace(&Ops, c, p_);
        pub cmp_names(x: u32, y: u32) -> Ord => a.0.cmp_names_i8(&Ops, x, y).cmp(&0);
        pub(crate) hash_h(c: u32, h: &mut H) => { h.u(&a.0.wire_vec(&Ops, c)); };
        pub hash_into(c: u32, h: &mut blake3::Hasher) => { h.update(&a.0.wire_vec(&Ops, c)); };
        pub display(c: u32) -> String => a.0.display_str(&Ops, c);
    }
}
impl Ex {
    pub(crate) fn as_ref(&self) -> DagExprRef<'_> {
        use DagExprRef as D;
        match self {
            Self::BVar(v) => D::BVar(*v),
            Self::Sort(l) => D::Sort(*l),
            Self::Const { name, us } => D::Const(*name, us),
            Self::App {
                fn_expr: a,
                arg_expr: b,
            } => D::Bin(0, *a, *b),
            Self::Lam {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            } => D::Bin(1, *a, *b),
            Self::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            } => D::Bin(2, *a, *b),
            Self::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => D::Let(*ty, *val, *body),
            Self::Lit(Elit::NatVal(s)) => D::Lit(false, s.as_bytes()),
            Self::Lit(Elit::StrVal(s)) => D::Lit(true, s.as_bytes()),
            Self::Proj {
                type_name,
                idx,
                struct_expr,
            } => D::Proj(*type_name, *idx, *struct_expr),
            Self::MData { inner } => D::MData(*inner),
        }
    }
}
#[derive(Clone, Debug)]
pub struct ExportDag(
    Na,
    M<u64, (El, B3, u32)>,
    M<u64, (Ex, B3)>,
    M<u32, Ed>,
    V3,
    M<u32, V3>,
    S3,
    O<String>,
    U,
    B3,
);
pub(crate) type Bet = (u64, O<u32>);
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
pub(crate) struct Ew<'a, E: EV + ?Sized>(pub(crate) &'a E);
impl<E: EV + ?Sized> dce::CoreDagEnvHost<H, String> for Ew<'_, E> {
    im! {
        w;
        env_lv(id: u64) -> O<El> => w.0.lv(id);
        env_ex_ref(id: u64) -> O<DagExprRef<'_>> => w.0.ex(id).map(Ex::as_ref);
        env_dc_meta(nm: u32) -> O<dce::CoreDeclMeta<'_>> => {
            w.0.dc(nm).map(|d| (d.kind, d.type_expr, d.value_expr, d.level_params.as_slice(), d.detail.as_core()))
        };
        env_dc_rec_rule_len(nm: u32) -> O<U> => w.0.dc(nm)?.detail.as_rec().map(|r| r.2.len());
        env_dc_rec_rule_at(nm: u32, idx: U) -> O<dce::DagRecRuleCore> => {
            let r = w.0.dc(nm)?.detail.as_rec()?.2.get(idx)?;
            Some(dce::DagRecRuleCore { ctor: r.ctor, nfields: r.nfields, rhs: r.rhs })
        };
        env_sb(nm: u32) -> O<&[u32]> => w.0.sb(nm);
        env_nm(nm: u32, e: &str) -> B => w.0.nm(nm, e);
        env_lk(d: &str) -> O<u32> => w.0.lk(d);
        env_dp(nm: u32) -> String => w.0.dp(nm);
        env_hn(nm: u32, h: &mut H) => w.0.hn(nm, h);
        env_cn_i8(a: u32, b: u32) -> i8 => match w.0.cn(a, b) { Ord::Less => -1, Ord::Equal => 0, Ord::Greater => 1 };
        env_ed(id: u64) -> O<B3> => w.0.ed(id);
        env_ln(id: u64, e: u64) -> B => w.0.ln(id, e);
    }
}
struct DmLk<'a>(&'a M<u32, Ed>);
impl dce::CoreDeclDetailLookup for DmLk<'_> {
    fn decl_detail_core(&self, nm: u32) -> O<DagDetailRef<'_>> {
        self.0.get(&nm).map(|d| d.detail.as_core())
    }
}
pub(crate) fn val_ind_blk(ds: &M<u32, Ed>, bt: &[u32], bm: &[u32]) -> Result<(), String> {
    dce::dag_val_ind_blk_lookup_ops::<_, _, VI, V3>(&Ops, &DmLk(ds), bt, bm)
        .map_err(|e| format!("{e:?}"))
}
pub(crate) struct RrView<'a>(pub(crate) &'a DD);
impl dce::CoreRecRuleView for RrView<'_> {
    im! {
        r;
        rr_len() -> O<U> => r.0.as_rec().map(|x| x.2.len());
        rr_at(idx: U) -> O<dce::DagRecRuleCore> => r.0.as_rec()?.2.get(idx).map(|x| dce::DagRecRuleCore { ctor: x.ctor, nfields: x.nfields, rhs: x.rhs });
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
        pub(crate) names(ids: &[u32]) => dce::dag_dh_names_core_ops(&Ew(s.0), &mut s.1, ids);
        pub(crate) expr(id: u64, deps: &mut O<&mut S3>) -> R => {
            Ok(dce::dag_dh_expr_core_ops::<H, String, _, _, _, V6, S6, S3>(
                &Ops, &Ew(s.0), &mut s.1, s.2, s.3, id, deps.as_deref_mut(),
            )?)
        };
        pub(crate) opt_expr(v: O<u64>, deps: &mut O<&mut S3>) -> R => {
            Ok(dce::dag_dh_opt_expr_core_ops::<H, String, _, _, _, V6, S6, S3>(
                &Ops, &Ew(s.0), &mut s.1, s.2, s.3, v, deps.as_deref_mut(),
            )?)
        };
        pub(crate) header(dom: &str, id: u32, _d: &Ed, deps: &mut O<&mut S3>) -> R => {
            Ok(dce::dag_dh_header_core_ops::<H, String, _, _, _, V6, S6, S3>(
                &Ops, &Ew(s.0), &mut s.1, s.2, s.3, dom, id, deps.as_deref_mut(),
            )?)
        };
        pub(crate) full(dom: &str, id: u32, d: &Ed, mode: Dhm) -> R => { s.header(dom, id, d, &mut None)?; s.detail(&d.detail, mode, &mut None) };
        pub(crate) detail(det: &DD, mode: Dhm, deps: &mut O<&mut S3>) -> R => {
            Ok(dce::dag_dh_detail_view_ops::<H, String, _, _, _, _, V6, S6, S3>(
                &Ops, &Ew(s.0), &mut s.1, s.2, s.3, det.as_core(), &RrView(det), mode, deps.as_deref_mut(),
            )?)
        };
    }
    pub(crate) fn finish(self) -> B3 {
        self.1.fin()
    }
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
    Ok(dce::dag_tdig_env_core_ops::<
        H,
        String,
        _,
        _,
        _,
        _,
        V3,
        V6,
        S6,
        S3,
    >(
        &Ops,
        &Ew(env),
        nm,
        &mut ctx.visiting,
        &mut ctx.decl_memo,
        &mut ctx.authorized,
        lm,
        em,
        depth,
        det,
    )?)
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
struct BeAuth<'a, F>(&'a F);
impl<F: Fn(u32, &str) -> R> dce::CoreBeAuthHost for BeAuth<'_, F> {
    fn be_auth_const(&self, nm: u32, dp: &str) -> Result<(), Oce> {
        (self.0)(nm, dp).map_err(|_| Oce::BaseDigestMismatch)
    }
}
pub(crate) struct BE<'a, E: EV + ?Sized, F>(pub(crate) &'a E, pub(crate) B, pub(crate) &'a F);
impl<'a, E: EV + ?Sized, F: Fn(u32, &str) -> R> BE<'a, E, F> {
    im! {
        s;
        run(first: BeTask, cap: U) -> R<V<u8>> => {
            Ok(dce::dag_be_run_core_ops::<H, String, _, _, _, V<BeTask>, V<BeLetNode>, V<u8>>(
                &Ops, &Ew(s.0), &BeAuth(s.2), s.1, first, cap, 20_000_000,
            )?)
        };
        pub(crate) vlist(t: &Bet, layout: Bl, lets: B) -> R => s.run(BeTask::check_list(t.0, layout, lets), dce::dag_be_initial_cap(false)).map(|_| ());
        pub(crate) decode(id: u64, layout: Bl) -> R<V<u8>> => s.run(BeTask::decode_list(id, layout), dce::dag_be_initial_cap(true));
    }
}
impl_getters!(ExportDag {
    cref names at 0: Na, cref decls at 3: M<u32, Ed>, ref decl_order at 4: [u32],
    cref axioms at 6: S3, copy top_level_decl_count at 8: U, copy raw_blake3 at 9: B3,
});
struct ExFac;
impl dce::CoreDagExprFactory<String, Ex, V6, V<Rr>> for ExFac {
    im! {
        _f;
        ef_bvar(v: u64) -> Ex => Ex::BVar(v);
        ef_sort(l: u64) -> Ex => Ex::Sort(l);
        ef_const(name: u32, us: V6) -> Ex => Ex::Const { name, us };
        ef_app(fn_expr: u64, arg_expr: u64) -> Ex => Ex::App { fn_expr, arg_expr };
        ef_mdata(inner: u64) -> Ex => Ex::MData { inner };
        ef_proj(type_name: u32, idx: u64, struct_expr: u64) -> Ex => Ex::Proj { type_name, idx, struct_expr };
        ef_binder(k: u8, n: u32, bi: Bi, ty: u64, val: u64, body: u64, nondep: B) -> Ex => match k {
            0 => Ex::Lam { binder_name: n, binder_info: bi, ty, body },
            1 => Ex::ForallE { binder_name: n, binder_info: bi, ty, body },
            _ => Ex::LetE { decl_name: n, ty, val, body, nondep },
        };
        ef_lit(is_s: B, sv: String) -> Ex => Ex::Lit(if is_s { Elit::StrVal(sv) } else { Elit::NatVal(sv) });
        ef_new_rules() -> V<Rr> => vec![];
        ef_push_rule(rs: &mut V<Rr>, ctor: u32, nfields: u64, rhs: u64) => rs.push(Rr { ctor, nfields, rhs });
    }
    fn ef_as_ref<'a>(&self, e: &'a Ex) -> DagExprRef<'a> {
        e.as_ref()
    }
}
struct Af<'a>(&'a Dag, &'a [String]);
impl dce::CoreAuditFlagsHost for Af<'_> {
    im! {
        a;
        af_in_protected_ns(did: u32) -> B => a.1.iter().any(|p| a.0.0.in_protected_namespace(did, p));
        af_is_pinned_nested(nm: u32) -> B => a.0.is_pinned_lean435_nested_decl(nm);
    }
}
impl Dag {
    pub fn new_empty() -> Self {
        Self(
            Na::new_root(),
            M::from([(0, (El::Zero, optb_hash_level_zero(), 0))]),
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
        mut d;
        pub finish_raw_blake3(b3: B3) => d.9 = b3;
        pub ingest_ndjson_line(raw: &[u8], ln: U) -> R<B> => {
            Ok(dce::dag_ingest_direct_ops::<H, _, _, _, _, _, _, V6, _, _, _, _, _, _, _, VI, _, _>(
                &Ops, &ExFac, &mut d.0.0, &mut d.1, &mut d.2, &mut d.3, &mut d.4, &mut d.5, &mut d.6, &mut d.7, &mut d.8, raw, ln,
            )?)
        };
    }
    pub fn parse_ndjson(raw: &[u8], max_bytes: U) -> R<Self> {
        p(edp::check_ndjson_record_eof(raw, raw.len()))?;
        let mut d = Self::new_empty();
        let bw: VerifiedDagBuilderWitness = dce::dag_parse_ndjson_direct_ops::<
            H,
            _,
            _,
            _,
            _,
            _,
            _,
            V6,
            _,
            _,
            _,
            _,
            _,
            _,
            _,
            VI,
            _,
            _,
        >(
            &Ops,
            &ExFac,
            &mut d.0 .0,
            &mut d.1,
            &mut d.2,
            &mut d.3,
            &mut d.4,
            &mut d.5,
            &mut d.6,
            &mut d.7,
            &mut d.8,
            raw,
            max_bytes,
        )?;
        d.9 = dce::dag_builder_to_table_witness(&bw)?.raw_blake3();
        Ok(d)
    }
    im! {
        s;
        counts() -> [U; 5] => [s.0.0.entries.len(), s.1.len(), s.2.len(), s.3.len(), s.8];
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
            let (_, te, vid) = res_mono(s, def, Ek::Def, E_A)?;
            s.dec_bytes(Some((te, true)), vid, l, auth)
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
            let _tw = dag_meta_ok(fver.as_bytes(), s.counts(), raw_len, b.max_export_bytes, s.9)?;
            let (mut ctx, mut lm, mut em) = (Ctx::new(), M::new(), M::new());
            for (dn, exp) in &b.pinned_base_decls {
                let key = ek(s.lk(dn).filter(|k| s.3.contains_key(k)), E_B)?;
                let act = tdig_env(s, key, &mut ctx, &mut lm, &mut em, 0, false)?.0;
                if s.6.contains(&key) { chk_ax(dn.clone(), act, Some(exp))?; } else { dce::dag_check_pinned_base_entry(dn.as_bytes(), &act, exp)?; }
            }
            let auth = ctx.authorized;
            let dids: V3 = s.3.keys().copied().collect();
            dce::dag_audit_decl_table_ops::<H, String, _, _, _, V<DagDeclAuditRow>, V3, S3>(&Ops, &Ew(s), &Af(s, &b.protected_namespaces), &dids, &auth)?;
            let (tk, te, _) = res_mono(s, &b.theorem_name, Ek::Thm, E_T)?;
            let thm = ek(s.3.get(&tk), E_T)?;
            vast(s, te, &b.expected_statement, E_S, 0)?;
            let (ttb, mut vb, mut evs) = (s.expr_merkle_digest(te)?, S::new(), vec![te]);
            for Edf { name, expected } in &b.expected_defs {
                let key = match expected {
                    Edv::ExactDefValueAst(ast) => { let (k, _, v) = res_mono(s, name, Ek::Def, E_D)?; vast(s, v, ast, E_D, 0)?; evs.push(v); k }
                    Edv::ByteListMatchingBlake3 { layout, expected_blake3: eb, expected_len: el } => {
                        let (k, dte, v) = res_mono(s, name, Ek::Def, E_A)?;
                        let dec = s.dec_bytes(Some((dte, false)), v, *layout, &auth)?;
                        dce::dag_check_decoded_artifact_bytes(&dec, *el, eb)?;
                        k
                    }
                };
                vb.insert(key);
            }
            let closed = dce::dag_audit_check_closed_ops::<H, String, _, _, V3, V6, S6, S3>(&Ops, &Ew(s), &evs, &auth, &vb)?;
            let (thw, aw, bw) = dce::dag_audit_finalize_all(
                fver.as_bytes(), s.counts(), raw_len, b.max_export_bytes, s.9,
                thm.name, thm.kind, &thm.level_params, thm.value_expr.is_some(), thm.type_expr, ttb,
                [b.expected_defs.len(), vb.len(), b.pinned_base_decls.len()], closed, amask,
            )?;
            Ok(Ar(
                bw.raw_blake3(), fver, b.theorem_name.clone(), thw.thm_type_blake3(),
                aw.decl_count(), aw.top_level_decl_count(), axioms,
                aw.verified_base_decls(), aw.value_bound_defs(),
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
struct Av;
impl dce::CoreAstView<Ast, Lvl> for Av {
    fn ast_lvl<'a>(&self, l: &'a Lvl) -> dce::CoreLvlAstRef<'a, Lvl> {
        use dce::CoreLvlAstRef as R_;
        match l {
            Lvl::Zero => R_::Zero,
            Lvl::Succ(a) => R_::Succ(a),
            Lvl::Max(a, b) => R_::Max(a, b),
            Lvl::IMax(a, b) => R_::IMax(a, b),
            Lvl::Param(s) => R_::Param(s),
        }
    }
    fn ast_expr<'a>(&self, a: &'a Ast) -> dce::CoreExprAstRef<'a, Ast, Lvl> {
        use dce::CoreExprAstRef as R_;
        match a {
            Ast::BVar(v) => R_::BVar(*v),
            Ast::Sort(l) => R_::Sort(*l),
            Ast::Const(s) => R_::Const(s),
            Ast::ConstLevels(s, ls) => R_::ConstLevels(s, ls),
            Ast::App(x, y) => R_::Bin(0, x, y),
            Ast::Lam { ty, body } => R_::Bin(1, ty, body),
            Ast::ForallE { ty, body } => R_::Bin(2, ty, body),
            Ast::LetE { ty, val, body } => R_::Let(ty, val, body),
            Ast::Proj {
                type_name,
                idx,
                struct_expr,
            } => R_::Proj(type_name, *idx, struct_expr),
            Ast::NatVal(s) => R_::Lit(false, s),
            Ast::StrVal(s) => R_::Lit(true, s),
        }
    }
}
struct AstCb<E, L, F>(O<L>, F, Pd<E>);
impl<E, L: FnOnce() -> E, F: FnMut(&str, B) -> Result<B, E>> dce::CoreAstConstVisitor<E>
    for AstCb<E, L, F>
{
    fn on_const(&mut self, n: &str, p: B) -> Result<B, E> {
        (self.1)(n, p)
    }
    fn on_limit(&mut self) -> E {
        self.0.take().unwrap_or_else(|| unreachable!())()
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
    pub(crate) fn visit_consts<E>(
        &self,
        max_n: U,
        on_lim: impl FnOnce() -> E,
        f: impl FnMut(&str, B) -> Result<B, E>,
    ) -> Result<B, E> {
        dce::dag_ast_visit_consts_core::<_, _, _, _, V<&Self>, _, _>(
            &Ops,
            &Av,
            self,
            max_n,
            &mut AstCb(Some(on_lim), f, Pd),
        )
    }
}
fn chk_ax(nm: String, act: B3, exp: O<&B3>) -> R<(Vpa, u8)> {
    use dce::DagAxiomPinErr as P;
    match dce::dag_classify_pinned_axiom(0, nm.as_bytes(), &act, exp) {
        Ok(bit) => {
            p(edp::check_axiom_name_and_type_pin_sound(
                bit != 0,
                !nm.is_empty(),
            ))?;
            Ok((Vpa(nm, act), bit))
        }
        Err(P::Forbidden(_)) => Err(oerr(E_F, format!("forbidden axiom `{nm}`"))),
        Err(P::ForgedDigest(_, _)) => Err(oerr(
            E_B,
            format!("forged axiom `{nm}` {}", encode_hex(&act)),
        )),
        Err(P::Core(e)) => Err(e.into()),
    }
}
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
    pub fn into_dag(self) -> Dag {
        self.0
    }
}
pub(crate) fn smdata<E: EV + ?Sized>(env: &E, id: u64) -> u64 {
    dce::dag_smdata_core(&Ew(env), id)
}
pub(crate) fn cdeps<E: EV + ?Sized>(env: &E, root: u64, lit_t: B, deps: &mut S3) -> R {
    Ok(dce::dag_cdeps_core::<H, String, _, _, V6, S6, S3>(
        &Ops,
        &Ew(env),
        root,
        lit_t,
        deps,
        10_000_000,
    )?)
}
pub(crate) fn vast<E: EV + ?Sized>(env: &E, id: u64, exp: &Ast, ec: &'static str, depth: U) -> R {
    ck!(dce::dag_vast_core(&Ew(env), &Av, id, exp, depth), ec);
    Ok(())
}
fn res_mono(dag: &Dag, nm: &str, k: Ek, ec: &'static str) -> R<(u32, u64, u64)> {
    ek(dce::dag_resolve_mono_env_ops(&Ew(dag), nm, k), ec)
}
pub fn audit_option_b_export_nostd(raw: &[u8], b: &NoStdOptionBBinding) -> R<(Dag, Ar)> {
    let Apd(dag, axioms, _, amask) = Apd::parse_and_pin_axioms(raw, b.max_export_bytes)?;
    let ar = dag.audit_body(raw.len(), axioms, amask, b)?;
    Ok((dag, ar))
}
