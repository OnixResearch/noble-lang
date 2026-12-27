#![forbid(unsafe_code)]
use crate::recipe::*;
use alloc::{
    borrow::{Cow, ToOwned},
    boxed::Box,
};
use core::{
    cmp::Ordering as Ord,
    marker::PhantomData as Pd,
    ops::{Deref, DerefMut},
};
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedDagDeclAuditWitness;
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::{
    RecRule, VerifiedDagExprTableWitness, VerifiedDagTheoremShapeWitness,
};
pub use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::*;
use noble_pcc_elf_core::tcb_parsers::{
    dag_cic_env_core as dce, dag_cic_link_core as dcl, export_dag_parse_core as edp,
    optb_dag_env_core::*,
};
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
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
/// Verus opt-in protocol for every shared item macro: a leading `@v` marker emits
/// `#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]` on each generated item; the
/// internal `@m <meta>;` arm carries the attribute (`cfg_attr(any(), ..)` is the inert form).
macro_rules! pub_codes {
    (@m $m:meta; $($c:ident $(=> $a:ident)?),* $(,)?) => {
        $(#[$m] pub const $c: &'static str = stringify!($c); $(#[$m] const $a: &'static str = $c;)?)*
    };
    (@v $($x:tt)*) => { $crate::option_b_dag::pub_codes!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::option_b_dag::pub_codes!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! der_eq {
    (@m $m:meta; $($i:item)*) => { $(#[$m] #[derive(Clone, Debug, PartialEq, Eq)] $i)* };
    (@v $($i:item)*) => { $(#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)] #[derive(Clone, Debug, PartialEq, Eq)] $i)* };
    ($($i:item)*) => { $(#[derive(Clone, Debug, PartialEq, Eq)] $i)* };
}
macro_rules! der_c {
    (@m $m:meta; $($i:item)*) => { $(#[$m] #[derive(Clone, Copy, Debug, PartialEq, Eq)] $i)* };
    (@v $($i:item)*) => { $(#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)] #[derive(Clone, Copy, Debug, PartialEq, Eq)] $i)* };
    ($($i:item)*) => { $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] $i)* };
}
macro_rules! im {
    (@m $m:meta; $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $(#[$m] $p fn $f(&self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (@m $m:meta; mut $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $(#[$m] $p fn $f(&mut self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (@m $m:meta; val $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $(#[$m] $p fn $f(self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (@v $($x:tt)*) => { $crate::option_b_dag::im!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::option_b_dag::im!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
pub(crate) use {der_c, der_eq, im, pub_codes};
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ops;
// NOTE: `CoreStrOps` is unannotated solely because `vstd` lacks a spec for `String::from_utf8` /
// `core::str::from_utf8` (and `#![forbid(unsafe_code)]` forbids `str::from_utf8_unchecked`).
// Callers still verify end-to-end against `noble_pcc_elf_core`'s verified `CoreStrOps` trait.
impl dce::CoreStrOps<String> for Ops {
    im! {
        _o;
        s_new() -> String => String::new();
        s_from_utf8(bs: &[u8]) -> O<String> => String::from_utf8(bs.to_vec()).ok();
        s_clone(s: &String) -> String => s.clone();
    }
    fn s_as_str<'a>(&self, s: &'a String) -> &'a str {
        s
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> dce::CoreVecOps<V<T>, T> for Ops {
    im! {
        @v _o;
        v_new() -> V<T> => V::new();
        v_with_cap(c: U) -> V<T> => V::with_capacity(c);
        v_len(v: &V<T>) -> U => v.len();
        v_push(v: &mut V<T>, x: T) => v.push(x);
        v_pop(v: &mut V<T>) -> O<T> => v.pop();
        v_truncate(v: &mut V<T>, n: U) => v.truncate(n);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_slice<'a>(&self, v: &'a V<T>) -> &'a [T] {
        v.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_mut_slice<'a>(&self, v: &'a mut V<T>) -> &'a mut [T] {
        v.as_mut_slice()
    }
}
// NOTE: `CoreMapOps` is unannotated solely because `vstd::std_specs::btree` lacks `BTreeMap::get_mut`.
// Callers still verify end-to-end against `noble_pcc_elf_core`'s verified `CoreMapOps` trait.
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: core::cmp::Ord> dce::CoreSetOps<S<T>, T> for Ops {
    im! {
        @v _o;
        t_new() -> S<T> => S::new();
        t_contains(s: &S<T>, v: &T) -> B => s.contains(v);
        t_insert(s: &mut S<T>, v: T) -> B => s.insert(v);
        t_remove(s: &mut S<T>, v: &T) -> B => s.remove(v);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K, V_> dcl::CoreMapClearOps<M<K, V_>> for Ops {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn m_clear(&self, m: &mut M<K, V_>) {
        m.clear();
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> dcl::CoreSetClearOps<S<T>> for Ops {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn t_clear(&self, s: &mut S<T>) {
        s.clear();
    }
}
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(it),
            vstd::std_specs::iter::IteratorSpec::decrease(it) is Some,
    )
)]
pub(crate) fn drain_copy_iter<'a, T: Copy + 'a, I: Iterator<Item = &'a T>>(
    it: &mut I,
    out: &mut V<T>,
) {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(it),
                vstd::std_specs::iter::IteratorSpec::decrease(it) is Some,
            decreases vstd::std_specs::iter::IteratorSpec::decrease(it)->0,
        )
    )]
    loop {
        match it.next() {
            Some(x) => out.push(*x),
            None => break,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreSetCollectU32<S3, V3> for Ops {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn t_collect_u32(&self, s: &S3, out: &mut V3) {
        let mut it = s.iter();
        drain_copy_iter(&mut it, out);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreVecCloneU32<V3> for Ops {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_clone_u32(&self, v: &V3) -> V3 {
        v.clone()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreDagHasher for H {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn h_raw(p: &[u8]) -> Self {
        Self::raw(p)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn h_dom(d: &str) -> Self {
        Self::dom(d)
    }
    im!(@v mut h; h_bytes(b: &[u8]) => { h.u(b); }; h_bool(v: B) => { h.fl(v); }; h_cstr(s: &str) => { h.cs(s); }; h_u64(v: u64) => { h.u64(v); });
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
pub type ExportDeclDigestCtx = dcl::CoreExportDeclDigestCtx<S3, M<u32, B3>>;
pub type OptionBNoStdAuditReport = dcl::CoreOptionBNoStdAuditReport<Ops, String, V<String>>;
pub type VerifiedPinnedAxiom = dcl::CoreVerifiedPinnedAxiom<Ops, String>;
type CoreApd = dcl::CorePinnedDag<Ops, Dag, String, V<String>, V<Vpa>>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag(CoreApd);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Deref for AxiomPinnedExportDag {
    type Target = CoreApd;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait DeclDetailExt<E> {
    fn as_ind(&self) -> O<(u64, &[u32], &[u32], u64)>;
    fn as_rec(&self) -> O<(&[u32], u64, &[RecRule<E>])>;
    fn as_core(&self) -> DagDetailRef<'_>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> DeclDetailExt<E> for DeclDetail<E> {
    im! {
        @v d;
        as_ind() -> O<(u64, &[u32], &[u32], u64)> => dce::dag_detail_as_ind(&Ops, d);
        as_rec() -> O<(&[u32], u64, &[RecRule<E>])> => dce::dag_detail_as_rec(&Ops, d);
        as_core() -> DagDetailRef<'_> => dce::dag_detail_as_core(&Ops, d);
    }
}
der_eq! {
    @v pub enum ExportExpr {
        BVar(u64), Sort(u64), Const { name: u32, us: V6 }, App { fn_expr: u64, arg_expr: u64 },
        Lam { binder_name: u32, binder_info: Bi, ty: u64, body: u64 },
        ForallE { binder_name: u32, binder_info: Bi, ty: u64, body: u64 },
        LetE { decl_name: u32, ty: u64, val: u64, body: u64, nondep: B },
        Lit(Elit), Proj { type_name: u32, idx: u64, struct_expr: u64 }, MData { inner: u64 },
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub enum OptionBNoStdLevelAst {
    Zero,
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    IMax(Box<Self>, Box<Self>),
    Param(String),
}
impl Clone for OptionBNoStdLevelAst {
    fn clone(&self) -> Self {
        match self {
            Self::Zero => Self::Zero,
            Self::Succ(a) => Self::Succ(a.clone()),
            Self::Max(a, b) => Self::Max(a.clone(), b.clone()),
            Self::IMax(a, b) => Self::IMax(a.clone(), b.clone()),
            Self::Param(s) => Self::Param(s.clone()),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub enum OptionBNoStdExprAst {
    BVar(u64),
    Sort(u64),
    Const(String),
    ConstLevels(String, V<Lvl>),
    App(Box<Self>, Box<Self>),
    Lam {
        ty: Box<Self>,
        body: Box<Self>,
    },
    ForallE {
        ty: Box<Self>,
        body: Box<Self>,
    },
    LetE {
        ty: Box<Self>,
        val: Box<Self>,
        body: Box<Self>,
    },
    Proj {
        type_name: String,
        idx: u64,
        struct_expr: Box<Self>,
    },
    NatVal(String),
    StrVal(String),
}
impl Clone for OptionBNoStdExprAst {
    fn clone(&self) -> Self {
        match self {
            Self::BVar(v) => Self::BVar(*v),
            Self::Sort(v) => Self::Sort(*v),
            Self::Const(s) => Self::Const(s.clone()),
            Self::ConstLevels(s, ls) => Self::ConstLevels(s.clone(), ls.clone()),
            Self::App(a, b) => Self::App(a.clone(), b.clone()),
            Self::Lam { ty, body } => Self::Lam {
                ty: ty.clone(),
                body: body.clone(),
            },
            Self::ForallE { ty, body } => Self::ForallE {
                ty: ty.clone(),
                body: body.clone(),
            },
            Self::LetE { ty, val, body } => Self::LetE {
                ty: ty.clone(),
                val: val.clone(),
                body: body.clone(),
            },
            Self::Proj {
                type_name,
                idx,
                struct_expr,
            } => Self::Proj {
                type_name: type_name.clone(),
                idx: *idx,
                struct_expr: struct_expr.clone(),
            },
            Self::NatVal(s) => Self::NatVal(s.clone()),
            Self::StrVal(s) => Self::StrVal(s.clone()),
        }
    }
}
pub type ExportRecRule = RecRule<u64>;
pub type ExportDecl = Decl<u64>;
pub type ExportDeclDetail = DeclDetail<u64>;
define_coded_error!(@v OptionBNoStdError, fn oerr);
use {
    AxiomPinnedExportDag as Apd, BinderInfo as Bi, ByteListLayout as Bl,
    ExportDeclDigestCtx as Ctx, ExportNameArena as Na, OptionBDagCoreError as Oce,
    OptionBNoStdAuditReport as Ar, OptionBNoStdError as OE, OptionBNoStdExpectedDef as Edf,
    OptionBNoStdExpectedDefValue as Edv, OptionBNoStdExprAst as Ast, OptionBNoStdLevelAst as Lvl,
    VerifiedPinnedAxiom as Vpa, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH as E_B,
    E_NOSTD_OPTB_FORBIDDEN_AXIOM as E_F, E_NOSTD_OPTB_PARSE_INVALID as E_P,
};
type R<T = ()> = Result<T, OE>;
pub(crate) type V6 = V<u64>;
pub(crate) type S6 = S<u64>;
type VI = V<noble_pcc_elf_core::dag_scc_core::IndBlockMemberDesc>;
type DMap = M<u64, B3>;
type Seg<'a> = (u8, &'a str, u64);
type Bdl = dcl::CoreDagBundle<
    H,
    DMap,
    M<u32, B3>,
    V3,
    V6,
    S6,
    S3,
    V<DagDeclAuditRow>,
    V<BeTask>,
    V<BeLetNode>,
    V<u8>,
    VI,
>;
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<Oce> for OE {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: Oce) -> Self {
        vstd::prelude::arbitrary()
    }
}
impl vstd::std_specs::convert::FromSpecImpl<dcl::DagAuditLinkErr<String>> for OE {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: dcl::DagAuditLinkErr<String>) -> Self {
        vstd::prelude::arbitrary()
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<Oce> for OE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: Oce) -> Self {
        Self::new(e.error_code(), dag_err_str(e))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn utf8_via_ops<O_: dce::CoreStrOps<String>>(ops: &O_, bs: &[u8]) -> String {
    match ops.s_from_utf8(bs) {
        Some(s) => s,
        None => String::new(),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn utf8_lossy_empty(bs: &[u8]) -> String {
    utf8_via_ops(&Ops, bs)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hex_nibble(n: u8) -> u8 {
    if n < 10 {
        48u8 + n
    } else if n < 16 {
        97u8 + (n - 10)
    } else {
        48u8
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn push_hex32(out: &mut V<u8>, bytes: &B3) {
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 32,
        decreases 32 - i,
    ))]
    while i < 32 {
        let b = bytes[i];
        out.push(hex_nibble(b >> 4));
        out.push(hex_nibble(b & 0x0f));
        i = i + 1;
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<dcl::DagAuditLinkErr<String>> for OE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: dcl::DagAuditLinkErr<String>) -> Self {
        match e {
            dcl::DagAuditLinkErr::Core(c) => c.into(),
            dcl::DagAuditLinkErr::Coded(c) => Self::ke(c),
            dcl::DagAuditLinkErr::ForbiddenAxiom(nm) => {
                let mut buf = V::<u8>::new();
                buf.extend_from_slice("forbidden axiom `".as_bytes());
                buf.extend_from_slice(nm.as_str().as_bytes());
                buf.push(96u8);
                oerr(E_F, utf8_lossy_empty(buf.as_slice()))
            }
            dcl::DagAuditLinkErr::ForgedAxiom(nm, a) => {
                let mut buf = V::<u8>::new();
                buf.extend_from_slice("forged axiom `".as_bytes());
                buf.extend_from_slice(nm.as_str().as_bytes());
                buf.extend_from_slice("` ".as_bytes());
                push_hex32(&mut buf, &a);
                oerr(E_B, utf8_lossy_empty(buf.as_slice()))
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn p<T, I: ToEk<T>>(v: I) -> R<T> {
    v.ek(E_P)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn ax_mask(m: u8) -> V<String> {
    dcl::dag_ax_mask_collect_ops(&Ops, m)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_canonical_decimal_nat(s: &str) -> B {
    edp::is_canonical_nat_val_bytes(s.as_bytes())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_hex32_strict(h: &str) -> R<B3> {
    p(edp::decode_hex32_nostd(h.as_bytes()))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn unesc_raw<'a>(r: &'a str, _ln: U) -> R<Cow<'a, str>> {
    Ok(
        match dcl::dag_unesc_owned_ops::<String, V<u8>, _>(&Ops, r.as_bytes())? {
            Some(s) => Cow::Owned(s),
            None => Cow::Borrowed(r),
        },
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct NdjsonCursor<'a>(pub &'a str, pub JsonCursorCore<'a>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn dsegs<'a>(xs: &[Seg<'a>]) -> V<dce::DagSegElem<'a>> {
    let mut out = V::<dce::DagSegElem<'a>>::with_capacity(xs.len());
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i,
    ))]
    while i < xs.len() {
        let (k, s, n) = xs[i];
        out.push((k, s.as_bytes(), n));
        i = i + 1;
    }
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::DagHashSink for H {
    im!(@v mut h; hs_bytes(bs: &[u8]) => { h.u(bs); }; hs_u64(v: u64) => { h.u64(v); });
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn seg_fmt<'a>(segs: &[Seg<'a>]) -> String {
    let ds = dsegs(segs);
    dcl::dag_seg_fmt_ops::<String, V<u8>, _>(&Ops, ds.as_slice())
}
type CoreNa = dcl::CoreNameArenaOps<
    Ops,
    String,
    V<DagNameEntry>,
    V<u8>,
    M<(u32, O<String>, u64), u32>,
    V3,
    M<u64, u32>,
>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct ExportNameArena(CoreNa);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Deref for ExportNameArena {
    type Target = CoreNa;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Na {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_root() -> Self {
        Self(CoreNa::new_root(Ops))
    }
    im! {
        @v a;
        pub cmp_names(x: u32, y: u32) -> Ord => {
            let c = a.0.cmp_names_i8(x, y);
            if c < 0 {
                Ord::Less
            } else if c > 0 {
                Ord::Greater
            } else {
                Ord::Equal
            }
        };
        pub(crate) hash_h(c: u32, h: &mut H) => {
            let w = a.0.wire_vec(c);
            h.u(w.as_slice());
        };
        pub wire_bytes(c: u32) -> V<u8> => a.0.wire_vec(c);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ex {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
            Self::Lit(Elit::NatVal(s)) => D::Lit(false, s.as_str().as_bytes()),
            Self::Lit(Elit::StrVal(s)) => D::Lit(true, s.as_str().as_bytes()),
            Self::Proj {
                type_name,
                idx,
                struct_expr,
            } => D::Proj(*type_name, *idx, *struct_expr),
            Self::MData { inner } => D::MData(*inner),
        }
    }
}
type CoreTab = dcl::CoreExportDagTables<
    Ops,
    String,
    Ex,
    V3,
    V<Rr>,
    M<u64, (El, B3, u32)>,
    M<u64, (Ex, B3)>,
    M<u32, Ed>,
    M<u32, V3>,
    S3,
>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct ExportDag(Na, CoreTab);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Deref for ExportDag {
    type Target = CoreTab;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn deref(&self) -> &Self::Target {
        &self.1
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl DerefMut for ExportDag {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.1
    }
}
pub(crate) type Bet = (u64, O<u32>);
pub(crate) use DeclHashMode as Dhm;
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ln(&self, mut id: u64, mut rem: u64) -> B {
        if check_level_nat_bound(rem).is_err() {
            return false;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
        while rem > 0u64 {
            match self.lv(id) {
                Some(El::Succ(inner)) => {
                    rem = rem - 1u64;
                    id = inner;
                }
                _ => return false,
            }
        }
        match self.lv(id) {
            Some(El::Zero) => true,
            _ => false,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E: EV + ?Sized> EV for &E {
    im! {
        @v w;
        lv(id: u64) -> O<El> => (**w).lv(id);
        ex(id: u64) -> O<&Ex> => (**w).ex(id);
        dc(n: u32) -> O<&Ed> => (**w).dc(n);
        sb(n: u32) -> O<&[u32]> => (**w).sb(n);
        nm(n: u32, e: &str) -> B => (**w).nm(n, e);
        lk(d: &str) -> O<u32> => (**w).lk(d);
        dp(n: u32) -> String => (**w).dp(n);
        hn(n: u32, h: &mut H) => (**w).hn(n, h);
        cn(a: u32, b: u32) -> Ord => (**w).cn(a, b);
        ed(id: u64) -> O<B3> => (**w).ed(id);
        ln(id: u64, e: u64) -> B => (**w).ln(id, e);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Ew<E>(pub(crate) E);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E: EV> dce::CoreDagEnvHost<H, String> for Ew<E> {
    im! {
        @v w;
        env_lv(id: u64) -> O<El> => w.0.lv(id);
        env_ex_ref(id: u64) -> O<DagExprRef<'_>> => match w.0.ex(id) {
            Some(ex) => Some(ex.as_ref()),
            None => None,
        };
        env_dc_meta(nm: u32) -> O<dce::CoreDeclMeta<'_>> => match w.0.dc(nm) {
            Some(d) => Some((d.kind, d.type_expr, d.value_expr, d.level_params.as_slice(), d.detail.as_core())),
            None => None,
        };
        env_dc_rec_rule_len(nm: u32) -> O<U> => match w.0.dc(nm) {
            Some(d) => match d.detail.as_rec() {
                Some(r) => Some(r.2.len()),
                None => None,
            },
            None => None,
        };
        env_dc_rec_rule_at(nm: u32, idx: U) -> O<dce::DagRecRuleCore> => match w.0.dc(nm) {
            Some(d) => match d.detail.as_rec() {
                Some(rec) => {
                    if idx < rec.2.len() {
                        let r = &rec.2[idx];
                        Some(dce::DagRecRuleCore { ctor: r.ctor, nfields: r.nfields, rhs: r.rhs })
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => None,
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct DmLk<'a>(&'a M<u32, Ed>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreDeclDetailLookup for DmLk<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn decl_detail_core(&self, nm: u32) -> O<DagDetailRef<'_>> {
        match self.0.get(&nm) {
            Some(d) => Some(d.detail.as_core()),
            None => None,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn val_ind_blk(ds: &M<u32, Ed>, bt: &[u32], bm: &[u32]) -> Result<(), String> {
    match dce::dag_val_ind_blk_lookup_ops::<_, _, VI, V3>(&Ops, &DmLk(ds), bt, bm) {
        Ok(()) => Ok(()),
        Err(_) => Err("inductive_block_invalid".to_owned()),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct RrView<'a>(pub(crate) &'a DD);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreRecRuleView for RrView<'_> {
    im! {
        @v r;
        rr_len() -> O<U> => match r.0.as_rec() {
            Some(x) => Some(x.2.len()),
            None => None,
        };
        rr_at(idx: U) -> O<dce::DagRecRuleCore> => match r.0.as_rec() {
            Some(x) => {
                if idx < x.2.len() {
                    let y = &x.2[idx];
                    Some(dce::DagRecRuleCore { ctor: y.ctor, nfields: y.nfields, rhs: y.rhs })
                } else {
                    None
                }
            }
            None => None,
        };
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl EV for Dag {
    im! {
        @v s;
        lv(id: u64) -> O<El> => s.get_level(id);
        ex(id: u64) -> O<&Ex> => s.get_expr(id);
        dc(n: u32) -> O<&Ed> => s.get_decl(n);
        sb(n: u32) -> O<&[u32]> => s.inductive_siblings(n);
        nm(n: u32, e: &str) -> B => s.0.matches_dotted_str(n, e);
        lk(d: &str) -> O<u32> => s.0.lookup_dotted(d);
        dp(n: u32) -> String => s.0.display(n);
        hn(n: u32, h: &mut H) => s.0.hash_h(n, h);
        cn(a: u32, b: u32) -> Ord => s.0.cmp_names(a, b);
        ed(id: u64) -> O<B3> => s.1.expr_digest(id);
        ln(id: u64, e: u64) -> B => s.level_nat_val(id) == Some(e);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct DH<'a, E: EV + ?Sized>(
    pub(crate) &'a E,
    pub(crate) H,
    &'a mut DMap,
    &'a mut DMap,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, E: EV + ?Sized> DH<'a, E> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn new(env: &'a E, h: H, lm: &'a mut DMap, em: &'a mut DMap) -> Self {
        Self(env, h, lm, em)
    }
    im! {
        @v mut s;
        pub(crate) u64(v: u64) => { s.1.u64(v); };
        pub(crate) names(ids: &[u32]) => dce::dag_dh_names_core_ops(&Ew(s.0), &mut s.1, ids);
        pub(crate) expr(id: u64, deps: &mut O<&mut S3>) -> R => {
            let d = match deps { Some(r) => Some(&mut **r), None => None };
            Ok(Bdl::dh_expr(&Ops, &Ew(s.0), &mut s.1, s.2, s.3, id, d)?)
        };
        pub(crate) opt_expr(v: O<u64>, deps: &mut O<&mut S3>) -> R => {
            let d = match deps { Some(r) => Some(&mut **r), None => None };
            Ok(Bdl::dh_opt_expr(&Ops, &Ew(s.0), &mut s.1, s.2, s.3, v, d)?)
        };
        pub(crate) header(dom: &str, id: u32, _d: &Ed, deps: &mut O<&mut S3>) -> R => {
            let d = match deps { Some(r) => Some(&mut **r), None => None };
            Ok(Bdl::dh_header(&Ops, &Ew(s.0), &mut s.1, s.2, s.3, dom, id, d)?)
        };
        pub(crate) full(dom: &str, id: u32, d: &Ed, mode: Dhm) -> R => {
            s.header(dom, id, d, &mut None)?; s.detail(&d.detail, mode, &mut None)
        };
        pub(crate) detail(det: &DD, mode: Dhm, deps: &mut O<&mut S3>) -> R => {
            let d = match deps { Some(r) => Some(&mut **r), None => None };
            Ok(Bdl::dh_detail(
                &Ops, &Ew(s.0), &mut s.1, s.2, s.3, det.as_core(), &RrView(det), mode,
                d,
            )?)
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn finish(self) -> B3 {
        self.1.fin()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn tdig_fresh<E: EV + ?Sized>(
    e: &E,
    id: u32,
    ctx: &mut Ctx,
    d: U,
    det: B,
) -> R<(B3, B)> {
    Ok(Bdl::tdig_fresh(&Ops, &Ew(e), id, ctx, d, det)?)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct BeAuth<'a, F>(&'a F);
// Closure adapter for legacy `pub(crate)` `BE` shim (dispatches arbitrary `Fn`, which cannot
// satisfy `CoreBeAuthHost::be_auth_const` without a trait precondition).
impl<F: Fn(u32, &str) -> R> dce::CoreBeAuthHost for BeAuth<'_, F> {
    fn be_auth_const(&self, nm: u32, dp: &str) -> Result<(), Oce> {
        match (self.0)(nm, dp) {
            Ok(()) => Ok(()),
            Err(_) => Err(Oce::BaseDigestMismatch),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct BE<'a, E: EV + ?Sized, F>(pub(crate) &'a E, pub(crate) B, pub(crate) &'a F);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, E: EV + ?Sized, F: Fn(u32, &str) -> R> BE<'a, E, F> {
    im! {
        @v s;
        run(first: BeTask, dec: B) -> R<V<u8>> => Ok(Bdl::be_run(&Ops, &Ew(s.0), &BeAuth(s.2), s.1, first, dec)?);
        pub(crate) vlist(t: &Bet, layout: Bl, lets: B) -> R => match s.run(BeTask::check_list(t.0, layout, lets), false) {
            Ok(_) => Ok(()),
            Err(e) => Err(e),
        };
        pub(crate) decode(id: u64, layout: Bl) -> R<V<u8>> => s.run(BeTask::decode_list(id, layout), true);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct ExFac;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreDagExprFactory<String, Ex, V6, V<Rr>> for ExFac {
    im! {
        @v _f;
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
        ef_new_rules() -> V<Rr> => V::new();
        ef_push_rule(rs: &mut V<Rr>, ctor: u32, nfields: u64, rhs: u64) => rs.push(Rr { ctor, nfields, rhs });
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_as_ref<'a>(&self, e: &'a Ex) -> DagExprRef<'a> {
        e.as_ref()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Af<'a>(&'a Dag, &'a [String]);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreAuditFlagsHost for Af<'_> {
    im! {
        @v a;
        af_in_protected_ns(did: u32) -> B => {
            let mut i: U = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= a.1.len(),
                decreases a.1.len() - i,
            ))]
            while i < a.1.len() {
                if a.0.0.in_protected_namespace(did, a.1[i].as_str()) {
                    return true;
                }
                i = i + 1;
            }
            false
        };
        af_is_pinned_nested(nm: u32) -> B => a.0.is_pinned_lean435_nested_decl(nm);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn collect_pinned_base_decls_from_dag(
    dag: &Dag,
    dids: &[u32],
    pinned: &M<String, B3>,
) -> (V<(String, B3)>, B) {
    let mut out = V::<(String, B3)>::with_capacity(pinned.len());
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= dids.len(),
        decreases dids.len() - i,
    ))]
    while i < dids.len() {
        let did = dids[i];
        let nm = dag.0.display(did);
        if dag.0.lookup_dotted(nm.as_str()) == Some(did) {
            if let Some(exp) = pinned.get(nm.as_str()) {
                out.push((nm, *exp));
            }
        }
        i = i + 1;
    }
    let all_matched = out.len() == pinned.len();
    (out, all_matched)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Dag {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_empty() -> Self {
        Self(Na::new_root(), CoreTab::new_empty(Ops))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_ndjson(raw: &[u8], max_bytes: U) -> R<Self> {
        p(edp::check_ndjson_record_eof(raw, raw.len()))?;
        let mut d = Self::new_empty();
        let _bw: VerifiedDagBuilderWitness =
            Bdl::parse_ndjson(&ExFac, &mut d.0 .0.inner, &mut d.1, raw, max_bytes)?;
        Ok(d)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ingest_ndjson_line(&mut self, raw: &[u8], ln: U) -> R<B> {
        Ok(Bdl::ingest_line(
            &ExFac,
            &mut self.0 .0.inner,
            &mut self.1,
            raw,
            ln,
        )?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn names(&self) -> &Na {
        &self.0
    }
    im! {
        @v s;
        pub strip_mdata_id(id: u64) -> R<u64> => Ok(smdata(s, id));
        pub get_decl_by_str(n: &str) -> O<&Ed> => match s.lk(n) {
            Some(k) => s.get_decl(k),
            None => None,
        };
        pub expr_merkle_digest(id: u64) -> R<B3> => p(s.ed(id));
        pub expr_references_const(r: u64, t: &str) -> R<B> => Ok(Bdl::expr_references_const(&Ops, &Ew(s), r, t)?);
        pub decode_bytes_def_with_base(def: &str, l: Bl, auth: &S3) -> R<V<u8>> => Ok(Bdl::dec_bytes_def(&Ops, &Ew(s), auth, def, l)?);
        pub collect_expr_deps_public(r: u64, out: &mut S3) -> R => cdeps(s, r, false, out);
        pub verify_exact_ast_public(id: u64, exp: &Ast, ec: &'static str) -> R => vast(s, id, exp, ec, 0);
        pub decode_bytes_expr_public(r: u64, l: Bl, auth: &S3) -> R<V<u8>> => Ok(Bdl::dec_bytes_set(&Ops, &Ew(s), auth, None, r, l)?);
        pub compute_transitive_decl_digest_with_detail(n: u32, ctx: &mut Ctx, d: U) -> R<(B3, B)> => tdig_fresh(s, n, ctx, d, true);
        pub compute_transitive_decl_digest(n: &str) -> R<B3> => Ok(Bdl::tdig_by_name(&Ops, &Ew(s), n)?);
        pub(crate) is_pinned_lean435_nested_decl(id: u32) -> B => match s.get_decl(id) {
            Some(d) => Bdl::is_pinned_nested(&Ops, &Ew(s), &RrView(&d.detail), id),
            None => false,
        };
        audit_body(raw_len: U, axioms: V<String>, amask: u8, b: &NoStdOptionBBinding) -> R<Ar> => {
            let fver: String = p(s.format_version())?.to_owned();
            let mut dids = V3::with_capacity(s.1.decls.len());
            let mut dit = s.1.decls.keys();
            drain_copy_iter(&mut dit, &mut dids);
            let (owned_pins, all_matched) =
                collect_pinned_base_decls_from_dag(s, dids.as_slice(), &b.pinned_base_decls);
            let mut pins = V::<(&str, B3)>::with_capacity(owned_pins.len());
            let mut pi: U = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant pi <= owned_pins.len(),
                decreases owned_pins.len() - pi,
            ))]
            while pi < owned_pins.len() {
                pins.push((owned_pins[pi].0.as_str(), owned_pins[pi].1));
                pi = pi + 1;
            }
            if !all_matched {
                pins.push(("\0", [0u8; 32]));
            }
            Ok(Bdl::audit_body_report(
                Ops, &Ew(s), &Av, &Af(s, b.protected_namespaces.as_slice()), b, pins.as_slice(), &s.1.axioms, fver,
                axioms, s.1.counts(&s.0 .0.inner), dids.as_slice(), raw_len, s.1.raw_blake3, amask,
            )?)
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &S3, ctx: &str) -> R {
        ensure!(auth.contains(&nm), oerr(E_B, ctx));
        Ok(())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lvl {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_nat(n: u64) -> Self {
        let mut cur = Self::Zero;
        let mut i: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= n,
            decreases n - i,
        ))]
        while i < n {
            cur = Self::Succ(Box::new(cur));
            i = i + 1;
        }
        cur
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Av;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreAstView<Ast, Lvl> for Av {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct AstCb<E, L, F>(L, F, Pd<E>);
// Closure adapter for `pub(crate)` `visit_consts` shim (dispatches arbitrary `Fn`/`FnMut`,
// which cannot satisfy `CoreAstConstVisitor` without trait preconditions).
impl<E, L: Fn() -> E, F: FnMut(&str, B) -> Result<B, E>> dce::CoreAstConstVisitor<E>
    for AstCb<E, L, F>
{
    fn on_const(&mut self, n: &str, p: B) -> Result<B, E> {
        (self.1)(n, p)
    }
    fn on_limit(&mut self) -> E {
        (self.0)()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ast {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn const_levels(name: impl Into<String>, levels: V<Lvl>) -> Self {
        Self::ConstLevels(name.into(), levels)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn app(func: Self, arg: Self) -> Self {
        Self::App(Box::new(func), Box::new(arg))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn app_chain(head: Self, mut args: V<Self>) -> Self {
        let mut cur = head;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            decreases args.len(),
        ))]
        while args.len() > 0 {
            let a = args.remove(0);
            cur = Self::app(cur, a);
        }
        cur
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn visit_consts<E>(
        &self,
        max_n: U,
        on_lim: impl Fn() -> E,
        f: impl FnMut(&str, B) -> Result<B, E>,
    ) -> Result<B, E> {
        dce::dag_ast_visit_consts_core::<_, _, _, _, V<&Self>, _, _>(
            &Ops,
            &Av,
            self,
            max_n,
            &mut AstCb(on_lim, f, Pd),
        )
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Apd {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_and_pin_axioms(raw: &[u8], max_bytes: U) -> R<Self> {
        let dag = Dag::parse_ndjson(raw, max_bytes)?;
        let apd = Bdl::pin_all_into_apd(Ops, (), &Ew(&dag), dag.axioms())?;
        Ok(Self(apd.with_dag(dag)))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_dag(self) -> Dag {
        self.0.into_dag()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn smdata<E: EV + ?Sized>(env: &E, id: u64) -> u64 {
    dce::dag_smdata_core(&Ew(env), id)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn cdeps<E: EV + ?Sized>(env: &E, root: u64, lit_t: B, deps: &mut S3) -> R {
    Ok(Bdl::cdeps(&Ops, &Ew(env), root, lit_t, deps)?)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn vast<E: EV + ?Sized>(env: &E, id: u64, exp: &Ast, ec: &'static str, depth: U) -> R {
    ck!(dce::dag_vast_core(&Ew(env), &Av, id, exp, depth), ec);
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn audit_option_b_export_nostd(raw: &[u8], b: &NoStdOptionBBinding) -> R<(Dag, Ar)> {
    let (dag, axioms, amask) = Apd::parse_and_pin_axioms(raw, b.max_export_bytes)?
        .0
        .into_audit_parts();
    let ar = dag.audit_body(raw.len(), axioms, amask, b)?;
    Ok((dag, ar))
}
