#![forbid(unsafe_code)]
use crate::recipe::*;
use alloc::{
    borrow::{Cow, ToOwned},
    boxed::Box,
};
use core::{
    cmp::Ordering as Ord,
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ops;
// NOTE: `CoreStrOps` is unannotated solely because `vstd` lacks a spec for `String::from_utf8` /
// `core::str::from_utf8` (and `#![forbid(unsafe_code)]` forbids `str::from_utf8_unchecked`).
// Callers still verify end-to-end against `noble_pcc_elf_core`'s verified `CoreStrOps` trait.
impl dce::CoreStrOps<String> for Ops {
    fn s_new(&self) -> String {
        String::new()
    }
    fn s_from_utf8(&self, bs: &[u8]) -> O<String> {
        String::from_utf8(bs.to_vec()).ok()
    }
    fn s_clone(&self, s: &String) -> String {
        s.clone()
    }
    fn s_as_str<'a>(&self, s: &'a String) -> &'a str {
        s
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> dce::CoreVecOps<V<T>, T> for Ops {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_new(&self) -> V<T> {
        V::new()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_with_cap(&self, c: U) -> V<T> {
        V::with_capacity(c)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_len(&self, v: &V<T>) -> U {
        v.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_push(&self, v: &mut V<T>, x: T) {
        v.push(x)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_pop(&self, v: &mut V<T>) -> O<T> {
        v.pop()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn v_truncate(&self, v: &mut V<T>, n: U) {
        v.truncate(n)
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
    fn m_new(&self) -> M<K, V_> {
        M::new()
    }
    fn m_len(&self, m: &M<K, V_>) -> U {
        m.len()
    }
    fn m_contains(&self, m: &M<K, V_>, k: &K) -> B {
        m.contains_key(k)
    }
    fn m_insert_fresh(&self, m: &mut M<K, V_>, k: K, v: V_) -> B {
        m.insert(k, v).is_none()
    }
    fn m_insert(&self, m: &mut M<K, V_>, k: K, v: V_) {
        let _ = m.insert(k, v);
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn t_new(&self) -> S<T> {
        S::new()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn t_contains(&self, s: &S<T>, v: &T) -> B {
        s.contains(v)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn t_insert(&self, s: &mut S<T>, v: T) -> B {
        s.insert(v)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn t_remove(&self, s: &mut S<T>, v: &T) -> B {
        s.remove(v)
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
pub fn drain_copy_iter<'a, T: Copy + 'a, I: Iterator<Item = &'a T>>(it: &mut I, out: &mut V<T>) {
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn h_bytes(&mut self, b: &[u8]) {
        {
            self.u(b);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn h_bool(&mut self, v: B) {
        {
            self.fl(v);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn h_cstr(&mut self, s: &str) {
        {
            self.cs(s);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn h_u64(&mut self, v: u64) {
        {
            self.u64(v);
        }
    }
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_ind(&self) -> O<(u64, &[u32], &[u32], u64)> {
        dce::dag_detail_as_ind(&Ops, self)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_rec(&self) -> O<(&[u32], u64, &[RecRule<E>])> {
        dce::dag_detail_as_rec(&Ops, self)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_core(&self) -> DagDetailRef<'_> {
        dce::dag_detail_as_core(&Ops, self)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportExpr {
    BVar(u64),
    Sort(u64),
    Const {
        name: u32,
        us: V6,
    },
    App {
        fn_expr: u64,
        arg_expr: u64,
    },
    Lam {
        binder_name: u32,
        binder_info: Bi,
        ty: u64,
        body: u64,
    },
    ForallE {
        binder_name: u32,
        binder_info: Bi,
        ty: u64,
        body: u64,
    },
    LetE {
        decl_name: u32,
        ty: u64,
        val: u64,
        body: u64,
        nondep: B,
    },
    Lit(Elit),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: u64,
    },
    MData {
        inner: u64,
    },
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBNoStdLevelAst {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    pub fn clone_lvl(&self) -> Self {
        match self {
            Self::Zero => Self::Zero,
            Self::Succ(a) => Self::Succ(Box::new(a.clone_lvl())),
            Self::Max(a, b) => Self::Max(Box::new(a.clone_lvl()), Box::new(b.clone_lvl())),
            Self::IMax(a, b) => Self::IMax(Box::new(a.clone_lvl()), Box::new(b.clone_lvl())),
            Self::Param(s) => Self::Param(s.clone()),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    pub fn structural_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Zero, Self::Zero) => true,
            (Self::Succ(a), Self::Succ(b)) => a.structural_eq(b),
            (Self::Max(a1, a2), Self::Max(b1, b2)) => a1.structural_eq(b1) && a2.structural_eq(b2),
            (Self::IMax(a1, a2), Self::IMax(b1, b2)) => {
                a1.structural_eq(b1) && a2.structural_eq(b2)
            }
            (Self::Param(a), Self::Param(b)) => a.as_str() == b.as_str(),
            _ => false,
        }
    }
}
impl Clone for OptionBNoStdLevelAst {
    fn clone(&self) -> Self {
        self.clone_lvl()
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn s_from_utf8_ops<O: dce::CoreStrOps<String>>(ops: &O, bs: &[u8]) -> Option<String> {
    ops.s_from_utf8(bs)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::recipe::MapElem<Lvl> for Lvl {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_elem(&self) -> Lvl {
        self.clone_lvl()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBNoStdExprAst {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    pub fn clone_ast(&self) -> Self {
        match self {
            Self::BVar(v) => Self::BVar(*v),
            Self::Sort(v) => Self::Sort(*v),
            Self::Const(s) => Self::Const(s.clone()),
            Self::ConstLevels(s, ls) => Self::ConstLevels(s.clone(), crate::recipe::map_slice(ls)),
            Self::App(a, b) => Self::App(Box::new(a.clone_ast()), Box::new(b.clone_ast())),
            Self::Lam { ty, body } => Self::Lam {
                ty: Box::new(ty.clone_ast()),
                body: Box::new(body.clone_ast()),
            },
            Self::ForallE { ty, body } => Self::ForallE {
                ty: Box::new(ty.clone_ast()),
                body: Box::new(body.clone_ast()),
            },
            Self::LetE { ty, val, body } => Self::LetE {
                ty: Box::new(ty.clone_ast()),
                val: Box::new(val.clone_ast()),
                body: Box::new(body.clone_ast()),
            },
            Self::Proj {
                type_name,
                idx,
                struct_expr,
            } => Self::Proj {
                type_name: type_name.clone(),
                idx: *idx,
                struct_expr: Box::new(struct_expr.clone_ast()),
            },
            Self::NatVal(s) => Self::NatVal(s.clone()),
            Self::StrVal(s) => Self::StrVal(s.clone()),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn direct_const_name(&self) -> Option<&str> {
        match self {
            Self::Const(n) => Some(n.as_str()),
            Self::ConstLevels(n, _) => Some(n.as_str()),
            Self::Proj {
                type_name: n,
                idx: _,
                struct_expr: _,
            } => Some(n.as_str()),
            Self::BVar(_)
            | Self::Sort(_)
            | Self::App(_, _)
            | Self::Lam { ty: _, body: _ }
            | Self::ForallE { ty: _, body: _ }
            | Self::LetE {
                ty: _,
                val: _,
                body: _,
            }
            | Self::NatVal(_)
            | Self::StrVal(_) => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn push_children<'a>(&'a self, st: &mut Vec<&'a Self>) {
        match self {
            Self::App(f, a) => {
                st.push(&**f);
                st.push(&**a);
            }
            Self::Lam { ty, body } => {
                st.push(&**ty);
                st.push(&**body);
            }
            Self::ForallE { ty, body } => {
                st.push(&**ty);
                st.push(&**body);
            }
            Self::LetE { ty, val, body } => {
                st.push(&**ty);
                st.push(&**val);
                st.push(&**body);
            }
            Self::Proj {
                type_name: _,
                idx: _,
                struct_expr,
            } => {
                st.push(&**struct_expr);
            }
            Self::BVar(_)
            | Self::Sort(_)
            | Self::Const(_)
            | Self::ConstLevels(_, _)
            | Self::NatVal(_)
            | Self::StrVal(_) => {}
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn collect_const_names(&self) -> (alloc::collections::BTreeSet<String>, Vec<String>) {
        let mut set: alloc::collections::BTreeSet<String> = alloc::collections::BTreeSet::new();
        let mut list: Vec<String> = Vec::new();
        let mut st: Vec<&Self> = alloc::vec![self];
        let mut steps: usize = 0;
        let max_steps: usize = 65_536;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
        while steps < max_steps {
            let c = match st.pop() {
                Some(v) => v,
                None => break,
            };
            if let Some(n) = c.direct_const_name() {
                let owned = n.to_owned();
                if set.insert(owned.clone()) {
                    list.push(owned);
                }
            }
            c.push_children(&mut st);
            steps = steps + 1;
        }
        (set, list)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    pub fn structural_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::BVar(a), Self::BVar(b)) => *a == *b,
            (Self::Sort(a), Self::Sort(b)) => *a == *b,
            (Self::Const(a), Self::Const(b)) => a.as_str() == b.as_str(),
            (Self::ConstLevels(a, la), Self::ConstLevels(b, lb)) => {
                if a.as_str() != b.as_str() || la.len() != lb.len() {
                    return false;
                }
                let mut i: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= la@.len(), la@.len() == lb@.len(), decreases la@.len() - i))]
                while i < la.len() {
                    if !la[i].structural_eq(&lb[i]) {
                        return false;
                    }
                    i = i + 1;
                }
                true
            }
            (Self::App(a1, a2), Self::App(b1, b2)) => a1.structural_eq(b1) && a2.structural_eq(b2),
            (Self::Lam { ty: t1, body: b1 }, Self::Lam { ty: t2, body: b2 }) => {
                t1.structural_eq(t2) && b1.structural_eq(b2)
            }
            (Self::ForallE { ty: t1, body: b1 }, Self::ForallE { ty: t2, body: b2 }) => {
                t1.structural_eq(t2) && b1.structural_eq(b2)
            }
            (
                Self::LetE {
                    ty: t1,
                    val: v1,
                    body: b1,
                },
                Self::LetE {
                    ty: t2,
                    val: v2,
                    body: b2,
                },
            ) => t1.structural_eq(t2) && v1.structural_eq(v2) && b1.structural_eq(b2),
            (
                Self::Proj {
                    type_name: n1,
                    idx: i1,
                    struct_expr: s1,
                },
                Self::Proj {
                    type_name: n2,
                    idx: i2,
                    struct_expr: s2,
                },
            ) => n1.as_str() == n2.as_str() && *i1 == *i2 && s1.structural_eq(s2),
            (Self::NatVal(a), Self::NatVal(b)) => a.as_str() == b.as_str(),
            (Self::StrVal(a), Self::StrVal(b)) => a.as_str() == b.as_str(),
            _ => false,
        }
    }
}
impl Clone for OptionBNoStdExprAst {
    fn clone(&self) -> Self {
        self.clone_ast()
    }
}
pub type ExportRecRule = RecRule<u64>;
pub type ExportDecl = Decl<u64>;
pub type ExportDeclDetail = DeclDetail<u64>;
pub type OptionBNoStdError = crate::recipe::CodedError<6>;
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn oerr(c: &'static str, m: impl Into<crate::recipe::String>) -> OptionBNoStdError {
    OptionBNoStdError::new(c, m)
}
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
pub fn decode_utf8_string(bs: &[u8]) -> Option<String> {
    s_from_utf8_ops(&Ops, bs)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn utf8_lossy_empty(bs: &[u8]) -> String {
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hs_bytes(&mut self, bs: &[u8]) {
        {
            self.u(bs);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hs_u64(&mut self, v: u64) {
        {
            self.u64(v);
        }
    }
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cmp_names(&self, x: u32, y: u32) -> Ord {
        crate::recipe::i8_to_ord(self.0.cmp_names_i8(x, y))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn hash_h(&self, c: u32, h: &mut H) {
        {
            let w = self.0.wire_vec(c);
            h.u(w.as_slice());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wire_bytes(&self, c: u32) -> V<u8> {
        self.0.wire_vec(c)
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EXPR_CHUNK_LEN_U64: u64 = 4096u64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EXPR_CHUNK_LEN: U = 4096usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EXPR_MAX_DENSE_ID: u64 = 8_388_608u64;
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@.len() == EXPR_CHUNK_LEN))]
fn alloc_expr_chunk() -> V<O<(Ex, B3)>> {
    let mut ch: V<O<(Ex, B3)>> = V::with_capacity(EXPR_CHUNK_LEN);
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= EXPR_CHUNK_LEN,
            ch@.len() == i,
        decreases EXPR_CHUNK_LEN - i,
    ))]
    while i < EXPR_CHUNK_LEN {
        ch.push(None);
        i = i + 1;
    }
    ch
}
/// Chunked dense expression table (`4096`-slot / `256 KiB` `mmap`-backed pages) with a sparse
/// overflow table for IDs `>= 8_388_608`, eliminating `BTreeMap` sequential-split bloat.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct DenseExprMap {
    chunks: V<V<O<(Ex, B3)>>>,
    sparse: V<(u64, (Ex, B3))>,
    len: U,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl DenseExprMap {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        Self {
            chunks: V::new(),
            sparse: V::new(),
            len: 0,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn len(&self) -> U {
        self.len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get(&self, k: u64) -> O<&(Ex, B3)> {
        if k < EXPR_MAX_DENSE_ID {
            let ci = (k / EXPR_CHUNK_LEN_U64) as U;
            let off = (k % EXPR_CHUNK_LEN_U64) as U;
            if ci < self.chunks.len() {
                let ch = &self.chunks[ci];
                if off < ch.len() {
                    match &ch[off] {
                        Some(v) => return Some(v),
                        None => return None,
                    }
                }
            }
            return None;
        }
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= self.sparse@.len(),
            decreases self.sparse@.len() - i,
        ))]
        while i < self.sparse.len() {
            if self.sparse[i].0 == k {
                return Some(&self.sparse[i].1);
            }
            i = i + 1;
        }
        None
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn contains(&self, k: u64) -> B {
        self.get(k).is_some()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn insert_fresh(&mut self, k: u64, v: (Ex, B3)) -> B {
        if k < EXPR_MAX_DENSE_ID {
            let ci = (k / EXPR_CHUNK_LEN_U64) as U;
            let off = (k % EXPR_CHUNK_LEN_U64) as U;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    ci < 2048usize,
                    off < EXPR_CHUNK_LEN,
                decreases if self.chunks@.len() <= ci { ci + 1 - self.chunks@.len() } else { 0 },
            ))]
            while self.chunks.len() <= ci {
                self.chunks.push(V::new());
            }
            if self.chunks[ci].len() < EXPR_CHUNK_LEN {
                let mut ch = alloc_expr_chunk();
                ch[off] = Some(v);
                self.chunks[ci] = ch;
                self.len = self.len.saturating_add(1);
                return true;
            }
            let was_none = self.chunks[ci][off].is_none();
            self.chunks[ci][off] = Some(v);
            if was_none {
                self.len = self.len.saturating_add(1);
            }
            return was_none;
        }
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= self.sparse@.len(),
            decreases self.sparse@.len() - i,
        ))]
        while i < self.sparse.len() {
            if self.sparse[i].0 == k {
                self.sparse[i] = (k, v);
                return false;
            }
            i = i + 1;
        }
        self.sparse.push((k, v));
        self.len = self.len.saturating_add(1);
        true
    }
}
// NOTE: `get_mut` is unannotated because Verus does not support returning `&mut` from methods.
impl DenseExprMap {
    fn get_mut(&mut self, k: u64) -> O<&mut (Ex, B3)> {
        if k < EXPR_MAX_DENSE_ID {
            let ci = (k / EXPR_CHUNK_LEN_U64) as U;
            let off = (k % EXPR_CHUNK_LEN_U64) as U;
            return self
                .chunks
                .get_mut(ci)
                .and_then(|ch| ch.get_mut(off))
                .and_then(|slot| slot.as_mut());
        }
        let mut i: U = 0;
        while i < self.sparse.len() {
            if self.sparse[i].0 == k {
                return Some(&mut self.sparse[i].1);
            }
            i = i + 1;
        }
        None
    }
}
// NOTE: `CoreMapOps` is unannotated because `m_get_mut` returns `&mut`; all `DenseExprMap`
// operations (`new`, `len`, `get`, `contains`, `insert_fresh`, `alloc_expr_chunk`) are verified.
impl dce::CoreMapOps<DenseExprMap, u64, (Ex, B3)> for Ops {
    fn m_new(&self) -> DenseExprMap {
        DenseExprMap::new()
    }
    fn m_len(&self, m: &DenseExprMap) -> U {
        m.len()
    }
    fn m_contains(&self, m: &DenseExprMap, k: &u64) -> B {
        m.contains(*k)
    }
    fn m_insert_fresh(&self, m: &mut DenseExprMap, k: u64, v: (Ex, B3)) -> B {
        m.insert_fresh(k, v)
    }
    fn m_insert(&self, m: &mut DenseExprMap, k: u64, v: (Ex, B3)) {
        let _ = m.insert_fresh(k, v);
    }
    fn m_get<'a>(&self, m: &'a DenseExprMap, k: &u64) -> O<&'a (Ex, B3)> {
        m.get(*k)
    }
    fn m_get_mut<'a>(&self, m: &'a mut DenseExprMap, k: &u64) -> O<&'a mut (Ex, B3)> {
        m.get_mut(*k)
    }
}
type CoreTab = dcl::CoreExportDagTables<
    Ops,
    String,
    Ex,
    V3,
    V<Rr>,
    M<u64, (El, B3, u32)>,
    DenseExprMap,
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
    fn ln(&self, id: u64, rem: u64) -> B;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E: EV + ?Sized> EV for &E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lv(&self, id: u64) -> O<El> {
        (**self).lv(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex(&self, id: u64) -> O<&Ex> {
        (**self).ex(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dc(&self, n: u32) -> O<&Ed> {
        (**self).dc(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sb(&self, n: u32) -> O<&[u32]> {
        (**self).sb(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn nm(&self, n: u32, e: &str) -> B {
        (**self).nm(n, e)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lk(&self, d: &str) -> O<u32> {
        (**self).lk(d)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dp(&self, n: u32) -> String {
        (**self).dp(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hn(&self, n: u32, h: &mut H) {
        (**self).hn(n, h)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cn(&self, a: u32, b: u32) -> Ord {
        (**self).cn(a, b)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ed(&self, id: u64) -> O<B3> {
        (**self).ed(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ln(&self, id: u64, e: u64) -> B {
        (**self).ln(id, e)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Ew<E>(pub(crate) E);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E: EV> dce::CoreDagEnvHost<H, String> for Ew<E> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_lv(&self, id: u64) -> O<El> {
        self.0.lv(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_ex_ref(&self, id: u64) -> O<DagExprRef<'_>> {
        match self.0.ex(id) {
            Some(ex) => Some(ex.as_ref()),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_dc_meta(&self, nm: u32) -> O<dce::CoreDeclMeta<'_>> {
        match self.0.dc(nm) {
            Some(d) => Some((
                d.kind,
                d.type_expr,
                d.value_expr,
                d.level_params.as_slice(),
                d.detail.as_core(),
            )),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_dc_rec_rule_len(&self, nm: u32) -> O<U> {
        match self.0.dc(nm) {
            Some(d) => match d.detail.as_rec() {
                Some(r) => Some(r.2.len()),
                None => None,
            },
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_dc_rec_rule_at(&self, nm: u32, idx: U) -> O<dce::DagRecRuleCore> {
        match self.0.dc(nm) {
            Some(d) => rec_rule_core_at(&d.detail, idx),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_sb(&self, nm: u32) -> O<&[u32]> {
        self.0.sb(nm)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_nm(&self, nm: u32, e: &str) -> B {
        self.0.nm(nm, e)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_lk(&self, d: &str) -> O<u32> {
        self.0.lk(d)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_dp(&self, nm: u32) -> String {
        self.0.dp(nm)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_hn(&self, nm: u32, h: &mut H) {
        self.0.hn(nm, h)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_cn_i8(&self, a: u32, b: u32) -> i8 {
        match self.0.cn(a, b) {
            Ord::Less => -1,
            Ord::Equal => 0,
            Ord::Greater => 1,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_ed(&self, id: u64) -> O<B3> {
        self.0.ed(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_ln(&self, id: u64, e: u64) -> B {
        self.0.ln(id, e)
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
fn rec_rule_core_at(det: &DD, idx: U) -> O<dce::DagRecRuleCore> {
    match det.as_rec() {
        Some(rec) => {
            if idx < rec.2.len() {
                let r = &rec.2[idx];
                Some(dce::DagRecRuleCore {
                    ctor: r.ctor,
                    nfields: r.nfields,
                    rhs: r.rhs,
                })
            } else {
                None
            }
        }
        None => None,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn reborrow_deps<'b>(deps: &'b mut O<&mut S3>) -> O<&'b mut S3> {
    match deps {
        Some(r) => Some(&mut **r),
        None => None,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct RrView<'a>(pub(crate) &'a DD);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreRecRuleView for RrView<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rr_len(&self) -> O<U> {
        match self.0.as_rec() {
            Some(x) => Some(x.2.len()),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rr_at(&self, idx: U) -> O<dce::DagRecRuleCore> {
        rec_rule_core_at(self.0, idx)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl EV for Dag {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lv(&self, id: u64) -> O<El> {
        self.get_level(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex(&self, id: u64) -> O<&Ex> {
        self.get_expr(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dc(&self, n: u32) -> O<&Ed> {
        self.get_decl(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sb(&self, n: u32) -> O<&[u32]> {
        self.inductive_siblings(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn nm(&self, n: u32, e: &str) -> B {
        self.0.matches_dotted_str(n, e)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lk(&self, d: &str) -> O<u32> {
        self.0.lookup_dotted(d)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dp(&self, n: u32) -> String {
        self.0.display(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hn(&self, n: u32, h: &mut H) {
        self.0.hash_h(n, h)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cn(&self, a: u32, b: u32) -> Ord {
        self.0.cmp_names(a, b)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ed(&self, id: u64) -> O<B3> {
        self.1.expr_digest(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ln(&self, id: u64, e: u64) -> B {
        self.level_nat_val(id) == Some(e)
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn hm(&mut self) -> &mut H {
        &mut self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn u64(&mut self, v: u64) {
        {
            self.1.u64(v);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn names(&mut self, ids: &[u32]) {
        dce::dag_dh_names_core_ops(&Ew(self.0), &mut self.1, ids)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn expr(&mut self, id: u64, deps: &mut O<&mut S3>) -> R {
        Ok(Bdl::dh_expr(
            &Ops,
            &Ew(self.0),
            &mut self.1,
            self.2,
            self.3,
            id,
            reborrow_deps(deps),
        )?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn opt_expr(&mut self, v: O<u64>, deps: &mut O<&mut S3>) -> R {
        self.1.fl(v.is_some());
        match v {
            Some(id) => self.expr(id, deps),
            None => Ok(()),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn header(&mut self, dom: &str, id: u32, _d: &Ed, deps: &mut O<&mut S3>) -> R {
        Ok(Bdl::dh_header(
            &Ops,
            &Ew(self.0),
            &mut self.1,
            self.2,
            self.3,
            dom,
            id,
            reborrow_deps(deps),
        )?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn full(&mut self, dom: &str, id: u32, d: &Ed, mode: Dhm) -> R {
        self.header(dom, id, d, &mut None)?;
        self.detail(&d.detail, mode, &mut None)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn detail(&mut self, det: &DD, mode: Dhm, deps: &mut O<&mut S3>) -> R {
        Ok(Bdl::dh_detail(
            &Ops,
            &Ew(self.0),
            &mut self.1,
            self.2,
            self.3,
            det.as_core(),
            &RrView(det),
            mode,
            reborrow_deps(deps),
        )?)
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
pub(crate) struct ExFac;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreDagExprFactory<String, Ex, V6, V<Rr>> for ExFac {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_bvar(&self, v: u64) -> Ex {
        Ex::BVar(v)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_sort(&self, l: u64) -> Ex {
        Ex::Sort(l)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_const(&self, name: u32, us: V6) -> Ex {
        Ex::Const { name, us }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_app(&self, fn_expr: u64, arg_expr: u64) -> Ex {
        Ex::App { fn_expr, arg_expr }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_mdata(&self, inner: u64) -> Ex {
        Ex::MData { inner }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_proj(&self, type_name: u32, idx: u64, struct_expr: u64) -> Ex {
        Ex::Proj {
            type_name,
            idx,
            struct_expr,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_binder(&self, k: u8, n: u32, bi: Bi, ty: u64, val: u64, body: u64, nondep: B) -> Ex {
        match k {
            0 => Ex::Lam {
                binder_name: n,
                binder_info: bi,
                ty,
                body,
            },
            1 => Ex::ForallE {
                binder_name: n,
                binder_info: bi,
                ty,
                body,
            },
            _ => Ex::LetE {
                decl_name: n,
                ty,
                val,
                body,
                nondep,
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_lit(&self, is_s: B, sv: String) -> Ex {
        Ex::Lit(if is_s {
            Elit::StrVal(sv)
        } else {
            Elit::NatVal(sv)
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_new_rules(&self) -> V<Rr> {
        V::new()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ef_push_rule(&self, rs: &mut V<Rr>, ctor: u32, nfields: u64, rhs: u64) {
        rs.push(Rr { ctor, nfields, rhs })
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn af_in_protected_ns(&self, did: u32) -> B {
        {
            let mut i: U = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= self.1.len(),
                decreases self.1.len() - i,
            ))]
            while i < self.1.len() {
                if self.0 .0.in_protected_namespace(did, self.1[i].as_str()) {
                    return true;
                }
                i = i + 1;
            }
            false
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn af_is_pinned_nested(&self, nm: u32) -> B {
        self.0.is_pinned_lean435_nested_decl(nm)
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn strip_mdata_id(&self, id: u64) -> R<u64> {
        Ok(smdata(self, id))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_decl_by_str(&self, n: &str) -> O<&Ed> {
        match self.lk(n) {
            Some(k) => self.get_decl(k),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expr_merkle_digest(&self, id: u64) -> R<B3> {
        p(self.ed(id))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expr_references_const(&self, r: u64, t: &str) -> R<B> {
        Ok(Bdl::expr_references_const(&Ops, &Ew(self), r, t)?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn decode_bytes_def_with_base(&self, def: &str, l: Bl, auth: &S3) -> R<V<u8>> {
        Ok(Bdl::dec_bytes_def(&Ops, &Ew(self), auth, def, l)?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn collect_expr_deps_public(&self, r: u64, out: &mut S3) -> R {
        cdeps(self, r, false, out)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_exact_ast_public(&self, id: u64, exp: &Ast, ec: &'static str) -> R {
        vast(self, id, exp, ec, 0)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn decode_bytes_expr_public(&self, r: u64, l: Bl, auth: &S3) -> R<V<u8>> {
        Ok(Bdl::dec_bytes_set(&Ops, &Ew(self), auth, None, r, l)?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn compute_transitive_decl_digest_with_detail(
        &self,
        n: u32,
        ctx: &mut Ctx,
        d: U,
    ) -> R<(B3, B)> {
        tdig_fresh(self, n, ctx, d, true)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn compute_transitive_decl_digest(&self, n: &str) -> R<B3> {
        Ok(Bdl::tdig_by_name(&Ops, &Ew(self), n)?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn is_pinned_lean435_nested_decl(&self, id: u32) -> B {
        match self.get_decl(id) {
            Some(d) => Bdl::is_pinned_nested(&Ops, &Ew(self), &RrView(&d.detail), id),
            None => false,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn audit_body(
        &self,
        raw_len: U,
        axioms: V<String>,
        amask: u8,
        b: &NoStdOptionBBinding,
    ) -> R<Ar> {
        {
            let fver: String = p(self.format_version())?.to_owned();
            let mut dids = V3::with_capacity(self.1.decls.len());
            let mut dit = self.1.decls.keys();
            drain_copy_iter(&mut dit, &mut dids);
            let (owned_pins, all_matched) =
                collect_pinned_base_decls_from_dag(self, dids.as_slice(), &b.pinned_base_decls);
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
                Ops,
                &Ew(self),
                &Av,
                &Af(self, b.protected_namespaces.as_slice()),
                b,
                pins.as_slice(),
                &self.1.axioms,
                fver,
                axioms,
                self.1.counts(&self.0 .0.inner),
                dids.as_slice(),
                raw_len,
                self.1.raw_blake3,
                amask,
            )?)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &S3, ctx: &str) -> R {
        if !(auth.contains(&nm)) {
            return Err(oerr(E_B, ctx));
        }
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
    if !(dce::dag_vast_core(&Ew(env), &Av, id, exp, depth)) {
        return Err(crate::recipe::ErrKey::ke(ec));
    }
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
#[cfg(verus_keep_ghost)]
verus! {
    pub proof fn lemma_zero_digest_not_nonzero()
        ensures
            !spec_digest32_nonzero(Seq::new(32, |_i: int| 0u8)),
    {
    }
    pub proof fn lemma_digest32_nonzero_at_index(d: Seq<u8>, idx: int)
        requires
            d.len() == 32,
            0 <= idx < 32,
            d[idx] != 0u8,
        ensures
            spec_digest32_nonzero(d),
    {
    }
    pub proof fn lemma_digest32_all_zero_iff_not_nonzero(d: Seq<u8>)
        requires
            d.len() == 32,
        ensures
            !spec_digest32_nonzero(d) <==> (forall|i: int| 0 <= i < 32 ==> d[i] == 0u8),
    {
    }
    pub proof fn lemma_digest32_eq_preserves_nonzero(a: Seq<u8>, b: Seq<u8>)
        requires
            a =~= b,
            spec_digest32_nonzero(a),
        ensures
            spec_digest32_nonzero(b),
    {
        let i = choose|i: int| 0 <= i < 32 && a[i] != 0u8;
        assert(b[i] != 0u8);
    }
    pub proof fn lemma_digest32_nonzero_implies_neq_zero(d: Seq<u8>)
        requires
            d.len() == 32,
            spec_digest32_nonzero(d),
        ensures
            d != Seq::new(32, |_i: int| 0u8),
    {
        let i = choose|i: int| 0 <= i < 32 && d[i] != 0u8;
        let z = Seq::new(32, |_j: int| 0u8);
        assert(d[i] != z[i]);
    }
    pub proof fn lemma_digest32_neq_zero_implies_nonzero(d: Seq<u8>)
        requires
            d.len() == 32,
            d != Seq::new(32, |_i: int| 0u8),
        ensures
            spec_digest32_nonzero(d),
    {
        if !spec_digest32_nonzero(d) {
            assert(d =~= Seq::new(32, |_i: int| 0u8));
        }
    }
    pub proof fn lemma_digest32_const_nonzero(v: u8)
        requires
            v != 0u8,
        ensures
            spec_digest32_nonzero(Seq::new(32, |_i: int| v)),
    {
        let s = Seq::new(32, |_i: int| v);
        assert(s[0] == v);
    }
    pub proof fn lemma_digest32_short_seq_not_nonzero(d: Seq<u8>)
        requires
            d.len() < 32,
        ensures
            !spec_digest32_nonzero(d),
    {
    }
    pub proof fn lemma_digest32_long_seq_not_nonzero(d: Seq<u8>)
        requires
            d.len() > 32,
        ensures
            !spec_digest32_nonzero(d),
    {
    }
    pub proof fn lemma_digest32_nonzero_implies_len_32(d: Seq<u8>)
        requires
            spec_digest32_nonzero(d),
        ensures
            d.len() == 32,
    {
    }
}
