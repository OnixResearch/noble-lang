#![forbid(unsafe_code)]
use crate::{binary_delta_export::*, option_b_dag::*, recipe::*};
use alloc::borrow::ToOwned;
use core::cmp::Ordering as Ord;
pub use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{
    BaseCheckpointRoots, VerifiedCicWhnfStepWitness,
};
pub use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::*;
pub use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::*;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedCicDefEqCoreWitness;
use noble_pcc_elf_core::tcb_parsers::{
    cic_ev_wc_core as cw, dag_cic_env_core as dce,
    dag_cic_link_core::{self as dcl, CoreCicEnvBridge},
};
use noble_pcc_elf_core::{
    lean_kernel_arena_core::*,
    lean_kernel_ind_core::{driver::*, *},
    lean_kernel_level_core::{LeanKernelLevelError as KLE, LevelNode as LN, LevelNodeKind},
    lean_kernel_whnf_core::{CoreReducibilityHint as Crh, WhnfCoreError as WCE},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const QU: &'static str = E_KERNEL_UNKNOWN_CONST;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const QI: &'static str = E_KERNEL_INVALID_IND;
pub type DeltaUnfoldEvent = cw::CoreDeltaUnfoldEvent<String>;
pub type DeltaVerifyPolicy = cw::CoreDeltaVerifyPolicy<String, OptionBNoStdExprAst>;
pub type NoStdKernelReport = dcl::CoreNoStdKernelReport<Ops, String, V<String>>;
use {
    BaseCheckpointRoots as Bcr, BaseEnvCheckpoint as Bcp, BinaryDeltaKernelReport as Bdr,
    CicArenaView as Cav, CicExecCoreError as Cce, CicExprNodeCore as CN, CicHostBuf as Chb,
    CicKernelHost as Ckh, CicKernelState as KS, CicRawLevel as Crl, DeltaEnvOverlay as Deo,
    DeltaUnfoldContext as Uc, DeltaVerifyPolicy as Dvp, KernelCheckLimits as Kl,
    KernelEnvSource as Kes, KernelEvalMode as Em, MemoCacheKind as Mk, NoOpUnfoldObserver as NoOp,
    NoStdKernelError as Ne, NoStdKernelReport as Nkr, UnfoldObserver as Uo,
    VerifiedDeclSummary as Vs,
};
type R<T = ()> = Result<T, Ne>;
type RC<T = ()> = Result<T, Cce>;
type L = u32;
type E = u32;
type Caches = [M<E, E>; 3];
type FLA = dce::CoreFrozenLevelArena<wf_lv::WfLvVec, M<LN, L>>;
type FEA = dce::CoreFrozenExprArena<V<CN>, V3, V<u8>>;
type CicBdl = dcl::CoreCicBundle<
    H,
    M<u32, u32>,
    M<u32, V3>,
    M<u32, u8>,
    V3,
    V<V3>,
    V<(u32, V3, U)>,
    V6,
    S6,
    S3,
    V<U>,
    V<u8>,
>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn lp(d: &Ed) -> &[u32] {
    d.level_params.as_slice()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hv(d: &Ed) -> B {
    d.value_expr.is_some()
}
pub(super) use crate::option_b_dag::{drain_copy_iter as drain_copy, s_from_utf8_ops};
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn concat_str_ops(a: &str, b: &str) -> String {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let mut buf: V<u8> = V::with_capacity(ab.len().saturating_add(bb.len()));
    buf.extend_from_slice(ab);
    buf.extend_from_slice(bb);
    match s_from_utf8_ops(&Ops, buf.as_slice()) {
        Some(s) => s,
        None => String::new(),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait UnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: Uc);
}
// NOTE: Verus `#[verus_verify]` does not emit `VERUS_UNERASED_PROXY__IS_NOOP` on trait associated
// consts; the trait itself and `record_unfold_event` / `ObsW` are verified.
impl<T: Uo> Uo for &mut T {
    const IS_NOOP: B = T::IS_NOOP;
    fn on_delta_unfold(&mut self, d: &str, c: Uc) {
        (**self).on_delta_unfold(d, c);
    }
}
impl Uo for NoOp {
    const IS_NOOP: B = true;
    fn on_delta_unfold(&mut self, _: &str, _: Uc) {}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct ObsW<T>(T);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Uo> dcl::CoreUnfoldObserverBridge for ObsW<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn uo_is_noop(&self) -> B {
        T::IS_NOOP
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn uo_on_delta_unfold(&mut self, dn: &str, ctx: Uc) {
        self.0.on_delta_unfold(dn, ctx);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct EvMk;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dcl::CoreUnfoldEventMaker<String, DeltaUnfoldEvent> for EvMk {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mk_unfold_event(&self, decl_name: String, context: Uc) -> DeltaUnfoldEvent {
        DeltaUnfoldEvent { decl_name, context }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordingUnfoldObserver(dce::CoreRecordingUnfoldObserver<V<DeltaUnfoldEvent>>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RecordingUnfoldObserver {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn with_capacity_limit(max_events: U) -> Self {
        Self(dce::CoreRecordingUnfoldObserver::from_empty(
            V::new(),
            max_events,
        ))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn events(&self) -> &[DeltaUnfoldEvent] {
        self.0.events_inner().as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn total_unfolds(&self) -> u64 {
        self.0.total_unfolds()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dropped_events(&self) -> u64 {
        self.0.dropped_events()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn unfolded_decl_names(&self) -> S<String> {
        let evs = self.0.events_inner();
        let mut out: S<String> = S::new();
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= evs@.len(),
                decreases evs@.len() - i,
            )
        )]
        while i < evs.len() {
            out.insert(evs[i].decl_name.clone());
            i = i + 1;
        }
        out
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn record_unfold_event(
    inner: &mut dce::CoreRecordingUnfoldObserver<V<DeltaUnfoldEvent>>,
    dn: &str,
    context: Uc,
) {
    dcl::cic_record_unfold_event_ops(&Ops, &EvMk, inner, dn, context);
}
impl Uo for RecordingUnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, dn: &str, context: Uc) {
        record_unfold_event(&mut self.0, dn, context);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn guard_delta_unfold_observed<T: Uo>(
    o: &mut T,
    dn: &str,
    ctx: Uc,
    is_def: B,
    has_val: B,
    lps: U,
    us: U,
) -> Result<B, WCE> {
    dcl::cic_guard_delta_unfold_observed_ops(&mut ObsW(o), dn, ctx, is_def, has_val, lps, us)
}
pub type NoStdKernelError = crate::recipe::CodedError<4>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: &'static str) -> Result<T, NoStdKernelError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<OptionBNoStdError> for Ne {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: OptionBNoStdError) -> Self {
        Self {
            code: e.code,
            message: e.message,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<BinaryDeltaError> for Ne {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: BinaryDeltaError) -> Self {
        Self {
            code: e.code,
            message: e.message,
        }
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<OptionBNoStdError> for Ne {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: OptionBNoStdError) -> Self {
        arbitrary()
    }
}
impl vstd::std_specs::convert::FromSpecImpl<BinaryDeltaError> for Ne {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: BinaryDeltaError) -> Self {
        arbitrary()
    }
}
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<KLE> for Ne {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: KLE) -> Self { arbitrary() }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<KLE> for Ne {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: KLE) -> Self {
        Self::ke(cic_map_level_err_code(e))
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<Cce> for Ne {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: Cce) -> Self { arbitrary() }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<Cce> for Ne {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: Cce) -> Self {
        Self::ke(e.error_code())
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<CicDeltaCheckError> for Ne {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: CicDeltaCheckError) -> Self { arbitrary() }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<CicDeltaCheckError> for Ne {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: CicDeltaCheckError) -> Self {
        Self::ke(e.error_code())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum KernelEnvSource<'a> {
    Full(&'a Dag),
    Delta(&'a Bcp, &'a Deo),
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Kes<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn delta(self) -> O<(&'a Bcp, &'a Deo)> {
        match self {
            Self::Full(_) => None,
            Self::Delta(c, o) => Some((c, o)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bd(self) -> &'a Dag {
        match self {
            Self::Full(d) => d,
            Self::Delta(c, _) => &c.7,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn di(self, id: u64) -> O<(&'a Deo, U)> {
        match self {
            Self::Full(_) => None,
            Self::Delta(_, o) => match cic_decode_delta_id(id) {
                Some(i) => Some((o, i)),
                None => None,
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dname(self, n: u32) -> O<&'a str> {
        match self {
            Self::Full(_) => None,
            Self::Delta(_, o) => match cic_decode_delta_name(n) {
                Some(i) => {
                    if i < o.0.len() {
                        Some(o.0[i].as_str())
                    } else {
                        Some("")
                    }
                }
                None => None,
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn glv(self, id: u64) -> O<El> {
        match self.di(id) {
            Some((o, i)) => {
                if i < o.2.len() {
                    Some(o.2[i])
                } else {
                    None
                }
            }
            None => self.bd().get_level(id),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ge(self, id: u64) -> O<&'a Ex> {
        match self.di(id) {
            Some((o, i)) => {
                if i < o.3.len() {
                    Some(&o.3[i])
                } else {
                    None
                }
            }
            None => self.bd().get_expr(id),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn base_if_visible(self, n: u32) -> O<&'a Dag> {
        match self {
            Self::Full(d) => Some(d),
            Self::Delta(cp, _) => {
                if cp.2.contains(&n) {
                    Some(&cp.7)
                } else {
                    None
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn gd(self, n: u32) -> O<&'a Ed> {
        if let Self::Delta(_, ov) = self {
            if let Some(d) = ov.4.get(&n) {
                return Some(d);
            }
        }
        self.base_if_visible(n)?.get_decl(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pin_nest(self, n: u32) -> B {
        {
            let base_ok = match self {
                Self::Full(_) => true,
                Self::Delta(c, o) => !o.4.contains_key(&n) && c.2.contains(&n),
            };
            base_ok && self.bd().is_pinned_lean435_nested_decl(n)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn deps(self, r: u64, d: &mut S3) -> R {
        match cdeps(&self, r, false, d) {
            Ok(()) => Ok(()),
            Err(e) => Err(Ne::new(QU, e.message)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tdig_id(self, id: u32) -> R<B3> {
        {
            let mut ctx = ExportDeclDigestCtx::new();
            match tdig_fresh(&self, id, &mut ctx, 0, false) {
                Ok((dig, _)) => Ok(dig),
                Err(e) => Err(Ne::new(QU, e.message)),
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl EV for Kes<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lv(&self, id: u64) -> O<El> {
        self.glv(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex(&self, id: u64) -> O<&Ex> {
        self.ge(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dc(&self, n: u32) -> O<&Ed> {
        self.gd(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sb(&self, n: u32) -> O<&[u32]> {
        if let Kes::Delta(_, ov) = *self {
            if let Some(v) = ov.6.get(&n) {
                return Some(v.as_slice());
            }
        }
        self.base_if_visible(n)?.inductive_siblings(n)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn nm(&self, n: u32, e: &str) -> B {
        match self.dname(n) {
            Some(s) => optb_bytes_eq(s.as_bytes(), e.as_bytes()),
            None => self.bd().nm(n, e),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lk(&self, d: &str) -> O<u32> {
        match *self {
            Kes::Full(dag) => dag.lk(d),
            Kes::Delta(c, o) => match c.lk_disp(d) {
                Some(id) => Some(id),
                None => match o.1.get(d) {
                    Some(id) => Some(*id),
                    None => None,
                },
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dp(&self, n: u32) -> String {
        match self.dname(n) {
            Some(s) => s.to_owned(),
            None => self.bd().dp(n),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ed(&self, id: u64) -> O<B3> {
        {
            if self.delta().is_none() || dce::cic_env_id_is_base(id) {
                match self.bd().expr_merkle_digest(id) {
                    Ok(dig) => Some(dig),
                    Err(_) => None,
                }
            } else {
                None
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ln(&self, id: u64, rem: u64) -> B {
        {
            if check_level_nat_bound(rem).is_err() {
                return false;
            }
            let mut cur_id = id;
            let mut cur_rem = rem;
            #[cfg_attr(verus_keep_ghost, verus_spec(decreases cur_rem))]
            while cur_rem > 0u64 {
                match self.glv(cur_id) {
                    Some(El::Succ(inner)) => {
                        cur_rem = cur_rem - 1u64;
                        cur_id = inner;
                    }
                    _ => return false,
                }
            }
            match self.glv(cur_id) {
                Some(El::Zero) => true,
                _ => false,
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hn(&self, n: u32, h: &mut H) {
        if let Some(d) = self.dname(n) {
            dcl::cic_hash_delta_name_ops::<V<_>, _, _>(&Ops, d, h);
        } else {
            self.bd().hn(n, h);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cn(&self, a: u32, b: u32) -> Ord {
        if a == b {
            Ord::Equal
        } else if self.delta().is_none() || dce::cic_env_names_both_base(a, b) {
            self.bd().cn(a, b)
        } else {
            let (sa, sb) = (self.dp(a), self.dp(b));
            let cmp = dcl::cic_cmp_delta_names_ops::<V<_>, _>(&Ops, sa.as_str(), sb.as_str());
            crate::recipe::i8_to_ord(cmp)
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_copy<T: Copy>(o: O<&T>) -> O<T> {
    match o {
        Some(v) => Some(*v),
        None => None,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
mod wf_lv {
    use super::*;
    #[cfg(verus_keep_ghost)]
    use noble_pcc_elf_core::lean_kernel_level_core::{
        spec_layered_get, spec_layered_len, spec_level_dag_wf,
    };

    #[cfg(verus_keep_ghost)]
    verus! {
        pub open spec fn spec_lv_node_ok(n: LN, idx: int) -> bool {
            match n.kind {
                LevelNodeKind::Zero => true,
                LevelNodeKind::Param => true,
                LevelNodeKind::Succ => (n.a as int) < idx,
                LevelNodeKind::Max => (n.a as int) < idx && (n.b as int) < idx,
                LevelNodeKind::IMax => (n.a as int) < idx && (n.b as int) < idx,
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) struct WfLvVec {
        nodes: V<LN>,
        base_len: U,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
        impl WfLvVec {
            #[verifier::type_invariant]
            closed spec fn wf(self) -> bool {
                ((self.base_len as int) == 0 && self.nodes@.len() > 0
                    ==> self.nodes@[0].kind == LevelNodeKind::Zero)
                    && forall|j: int| #![trigger self.nodes@[j]]
                        0 <= j < self.nodes@.len()
                            ==> spec_lv_node_ok(self.nodes@[j], (self.base_len as int) + j)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl WfLvVec {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub(super) fn new_delta(base_len: U) -> Self {
            Self {
                nodes: V::new(),
                base_len,
            }
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub(super) fn len(&self) -> U {
            self.nodes.len()
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub(super) fn push(&mut self, nd: LN) {
            let bl = self.base_len;
            let mut cur = Self::new_delta(bl);
            core::mem::swap(self, &mut cur);
            #[cfg(verus_keep_ghost)]
            proof! {
                use_type_invariant(&cur);
            }
            let Self {
                mut nodes,
                base_len,
            } = cur;
            let len = nodes.len();
            if len <= U::MAX - base_len {
                let idx = base_len + len;
                let ok = if idx == 0 {
                    match nd.kind {
                        LevelNodeKind::Zero => true,
                        _ => false,
                    }
                } else {
                    match nd.kind {
                        LevelNodeKind::Zero | LevelNodeKind::Param => true,
                        LevelNodeKind::Succ => (nd.a as U) < idx,
                        LevelNodeKind::Max | LevelNodeKind::IMax => {
                            (nd.a as U) < idx && (nd.b as U) < idx
                        }
                    }
                };
                if ok {
                    nodes.push(nd);
                }
            }
            *self = Self { nodes, base_len };
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_level_dag_wf(res.lv_b@, res.lv_d@),
    ))]
    pub(super) fn slices<'b>(b: O<&'b WfLvVec>, d: &'b WfLvVec) -> dcl::CoreLvSlices<'b> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(d);
        }
        match b {
            Some(bv) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    use_type_invariant(bv);
                }
                if bv.base_len == 0 && bv.nodes.len() > 0 && d.base_len == bv.nodes.len() {
                    let lv_b = bv.nodes.as_slice();
                    let lv_d = d.nodes.as_slice();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(spec_layered_len(lv_b@, lv_d@) > 0);
                        assert(spec_layered_get(lv_b@, lv_d@, 0) == bv.nodes@[0]);
                        assert forall|i: int| #![trigger spec_layered_get(lv_b@, lv_d@, i)]
                            0 <= i < spec_layered_len(lv_b@, lv_d@) implies {
                                let n = spec_layered_get(lv_b@, lv_d@, i);
                                spec_lv_node_ok(n, i)
                            } by {
                                if i < lv_b@.len() {
                                    assert(spec_layered_get(lv_b@, lv_d@, i) == bv.nodes@[i]);
                                } else {
                                    let j = i - lv_b@.len();
                                    assert(spec_layered_get(lv_b@, lv_d@, i) == d.nodes@[j]);
                                    assert((d.base_len as int) + j == i);
                                }
                            }
                    }
                    return dcl::CoreLvSlices { lv_b, lv_d };
                }
            }
            None => {
                if d.base_len == 0 && d.nodes.len() > 0 {
                    let lv_b: &'b [LN] = &[];
                    let lv_d = d.nodes.as_slice();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(spec_layered_len(lv_b@, lv_d@) == d.nodes@.len());
                        assert(spec_layered_get(lv_b@, lv_d@, 0) == d.nodes@[0]);
                        assert forall|i: int| #![trigger spec_layered_get(lv_b@, lv_d@, i)]
                            0 <= i < spec_layered_len(lv_b@, lv_d@) implies {
                                let n = spec_layered_get(lv_b@, lv_d@, i);
                                spec_lv_node_ok(n, i)
                            } by {
                                assert(spec_layered_get(lv_b@, lv_d@, i) == d.nodes@[i]);
                            }
                    }
                    return dcl::CoreLvSlices { lv_b, lv_d };
                }
            }
        }
        let z: &'static [LN] = &[LN {
            kind: LevelNodeKind::Zero,
            a: 0u32,
            b: 0u32,
        }];
        dcl::CoreLvSlices { lv_b: z, lv_d: &[] }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> CoreCicEnvBridge<'a, H, String, wf_lv::WfLvVec, M<LN, L>, V<CN>, V3, V<u8>>
    for Ew<Kes<'a>>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_is_delta_mode(&self) -> B {
        self.0.delta().is_some()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_is_delta_decl(&self, nm: u32) -> B {
        match self.0 {
            Kes::Full(_) => false,
            Kes::Delta(_, o) => o.4.contains_key(&nm),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_pin_nest(&self, nm: u32) -> B {
        self.0.pin_nest(nm)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_lps(&self, nm: u32) -> &'a [u32] {
        match self.0.gd(nm) {
            Some(d) => lp(d),
            None => &[],
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_ind_slices(&self, nm: u32) -> (&'a [u32], &'a [u32]) {
        match self.0.gd(nm) {
            Some(d) => match d.detail.as_ind() {
                Some(i) => (i.1, i.2),
                None => (&[], &[]),
            },
            None => (&[], &[]),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_rec_all(&self, nm: u32) -> &'a [u32] {
        match self.0.gd(nm) {
            Some(d) => match d.detail.as_rec() {
                Some(r) => r.0,
                None => &[],
            },
            None => &[],
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_raw_expr(&self, eid: u64) -> O<cw::CicRawExprView> {
        match self.0.ge(eid) {
            Some(e) => Some(dce::cic_env_raw_expr_view_core(e.as_ref())),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_raw_us(&self, eid: u64) -> &'a [u64] {
        match self.0.ge(eid) {
            Some(Ex::Const { name: _, us }) => us.as_slice(),
            _ => &[],
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_raw_lit(&self, eid: u64) -> &'a [u8] {
        match self.0.ge(eid) {
            Some(Ex::Lit(Elit::NatVal(s))) => s.as_str().as_bytes(),
            Some(Ex::Lit(Elit::StrVal(s))) => s.as_str().as_bytes(),
            _ => &[],
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_tdig_id(&self, nm: u32) -> O<B3> {
        match self.0.tdig_id(nm) {
            Ok(dig) => Some(dig),
            Err(_) => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_rec_sibling_name(&self, inm: u32) -> O<u32> {
        {
            let base = self.0.dp(inm);
            let rec_name = concat_str_ops(base.as_str(), dce::DAG_CIC_ENV_REC_SUFFIX);
            self.0.lk(rec_name.as_str())
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_base_lm_get(&self, eid: u64) -> O<L> {
        match self.0 {
            Kes::Full(_) => None,
            Kes::Delta(b, _) => opt_copy(b.10.get(&eid)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_base_em_get(&self, eid: u64) -> O<E> {
        if let Kes::Delta(b, _) = self.0 {
            opt_copy(b.11.get(&eid))
        } else {
            None
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_base_cc_get(&self, slot: U, e: E) -> O<E> {
        match self.0.delta() {
            Some((b, _)) if slot < 3 => opt_copy(b.12[slot].get(&e)),
            _ => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_base_hdr(&self) -> O<(&'a B3, [B; 2], [B; 8])> {
        match self.0 {
            Kes::Full(_) => None,
            Kes::Delta(c, _) => Some((&c.0, c.13, c.14)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_base_lv(&self) -> O<&'a FLA> {
        if let Kes::Delta(c, _) = self.0 {
            Some(&c.8)
        } else {
            None
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_base_ex(&self) -> O<&'a FEA> {
        match self.0.delta() {
            Some((c, _)) => Some(&c.9),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_lv_new_delta(&self, base_len: U) -> wf_lv::WfLvVec {
        wf_lv::WfLvVec::new_delta(base_len)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_lv_len(&self, v: &wf_lv::WfLvVec) -> U {
        v.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_lv_push(&self, v: &mut wf_lv::WfLvVec, nd: LN) {
        v.push(nd)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cb_lv_slices<'b>(
        &self,
        b: O<&'b wf_lv::WfLvVec>,
        d: &'b wf_lv::WfLvVec,
    ) -> dcl::CoreLvSlices<'b> {
        wf_lv::slices(b, d)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct DeltaEnvOverlay(
    V<String>,
    M<String, u32>,
    V<El>,
    V<Ex>,
    M<u32, Ed>,
    V3,
    M<u32, V3>,
);
type CoreKc<'a, T> = dcl::CoreKernelChecker<
    'a,
    H,
    String,
    Ew<Kes<'a>>,
    ObsW<T>,
    Ops,
    wf_lv::WfLvVec,
    M<LN, L>,
    V<CN>,
    V3,
    V<u8>,
    M<u64, L>,
    M<u64, E>,
    V<CicLocalDecl>,
    M<E, E>,
    S<(E, E)>,
    V<E>,
    V<(u32, E, E)>,
    V<L>,
    M<(E, u32), E>,
    V6,
    S6,
    V<(E, U)>,
    S3,
>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct RecAdmitReq(u32, u32, u64, B, B, B, O<u64>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait KcMode<'a> {
    type Obs: Uo;
    fn core_ref(&self) -> &CoreKc<'a, Self::Obs>;
    fn core_mut(&mut self) -> &mut CoreKc<'a, Self::Obs>;
    fn m_prep_ctor_admit(&self, cnm: u32, inm: u32) -> RC<(U, B)>;
    fn m_prep_rec_admit(&self, r: RecAdmitReq) -> RC<B>;
    fn m_check_ind_pre(&self, nm: u32) -> RC;
    fn m_intern_raw_expr(&mut self, raw: u64, d: U) -> RC<E>;
    fn m_rwo_abs_1(&mut self, e: E, fid: u32, d: U) -> RC<E>;
    fn m_dc_push(&mut self, e: E) -> CicArgSpan;
    fn m_validate_lps_and_intern(&mut self, nm: u32, rhs_opt: O<u64>) -> RC<E>;
    fn m_finalize_icr(&mut self, req: CicIcrFinish) -> RC<Vs>;
    fn m_finalize_axiom(&mut self, nm: u32) -> RC<Vs>;
    fn m_dq_op(&mut self, t: E, s: E, rec: O<B>) -> B;
    fn m_unfold_guard_obs(&mut self, nm: u32, ctx: Uc, ln: U) -> RC<O<u64>>;
    fn m_rwo_inst(&mut self, e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E>;
    fn m_mentions_ind_block(&mut self, e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct KcBox<'a, M>(M, core::marker::PhantomData<&'a ()>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, M: KcMode<'a>> KcBox<'a, M> {
    fn core(&self) -> &CoreKc<'a, M::Obs> {
        self.0.core_ref()
    }
    fn core_mut(&mut self) -> &mut CoreKc<'a, M::Obs> {
        self.0.core_mut()
    }
    fn g(&self) -> &Ew<Kes<'a>> {
        &self.0.core_ref().g
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, M: KcMode<'a>> Ckh for KcBox<'a, M> {
    fn st(&self) -> &KS {
        self.0.core_ref().st()
    }
    fn view(&self) -> Cav<'_> {
        self.0.core_ref().view()
    }
    fn cache_get(&self, e: E, k: Mk, cl_only: B) -> O<E> {
        self.0.core_ref().cache_get(e, k, cl_only)
    }
    fn raw_level(&self, eid: u64) -> O<Crl> {
        self.0.core_ref().raw_level(eid)
    }
    fn decl_head(&self, nm: u32) -> O<CicDeclHead> {
        self.0.core_ref().decl_head(nm)
    }
    fn ind_info(&self, nm: u32) -> O<CicIndInfo> {
        self.0.core_ref().ind_info(nm)
    }
    fn ctor_info(&self, nm: u32) -> O<CicCtorInfo> {
        self.0.core_ref().ctor_info(nm)
    }
    fn rec_info(&self, nm: u32) -> O<CicRecInfo> {
        self.0.core_ref().rec_info(nm)
    }
    fn rec_rule_at(&self, nm: u32, idx: U) -> O<CicRecRuleInfo> {
        self.0.core_ref().rec_rule_at(nm, idx)
    }
    fn unfold_hint(&self, h: E) -> O<Crh> {
        self.0.core_ref().unfold_hint(h)
    }
    fn rec_target_idx(&self, rnm: u32) -> O<U> {
        self.0.core_ref().rec_target_idx(rnm)
    }
    fn split_mut(&mut self) -> (&mut KS, Cav<'_>) {
        self.0.core_mut().split_mut()
    }
    fn lv_intern(&mut self, nd: LN) -> RC<L> {
        self.0.core_mut().lv_intern(nd)
    }
    fn lm_op(&mut self, eid: u64, set: O<L>) -> O<L> {
        self.0.core_mut().lm_op(eid, set)
    }
    fn ex_alloc(&mut self, nd: CN, us: &[u32], lit: &[u8]) -> RC<E> {
        self.0.core_mut().ex_alloc(nd, us, lit)
    }
    fn ex_alloc_const_span(&mut self, nm: u32, s: U, n: U) -> RC<E> {
        self.0.core_mut().ex_alloc_const_span(nm, s, n)
    }
    fn alloc_nat_u128(&mut self, v: u128) -> RC<E> {
        self.0.core_mut().alloc_nat_u128(v)
    }
    fn local_push(&mut self, ld: CicLocalDecl) {
        self.0.core_mut().local_push(ld)
    }
    fn arg_push(&mut self, v: E) {
        self.0.core_mut().arg_push(v)
    }
    fn ib_push(&mut self, fid: u32, fv: E, dom: E) {
        self.0.core_mut().ib_push(fid, fv, dom)
    }
    fn lv_push(&mut self, v: L) {
        self.0.core_mut().lv_push(v)
    }
    fn buf_trunc(&mut self, w: Chb, n: U) {
        self.0.core_mut().buf_trunc(w, n)
    }
    fn clear_decl_caches(&mut self) {
        self.0.core_mut().clear_decl_caches()
    }
    fn expand_nat_lit_node(&mut self, e: E, pin: B) -> RC<O<O<E>>> {
        self.0.core_mut().expand_nat_lit_node(e, pin)
    }
    fn cache_put(&mut self, k: E, v: E, kind: Mk) {
        self.0.core_mut().cache_put(k, v, kind)
    }
    fn decl_lps(&self, nm: u32) -> &[u32] {
        self.g().cb_lps(nm)
    }
    fn ind_slices(&self, nm: u32) -> (&[u32], &[u32]) {
        self.g().cb_ind_slices(nm)
    }
    fn rec_all(&self, nm: u32) -> &[u32] {
        self.g().cb_rec_all(nm)
    }
    fn decl_digest_opt(&self, nm: u32) -> O<B3> {
        self.g().cb_tdig_id(nm)
    }
    fn rec_sibling_rec_name(&self, inm: u32) -> O<u32> {
        self.g().cb_rec_sibling_name(inm)
    }
    fn lookup_name_str(&self, s: &str) -> O<u32> {
        self.g().0.lk(s)
    }
    fn name_is_str(&self, nm: u32, s: &str) -> B {
        self.g().0.nm(nm, s)
    }
    fn prep_ctor_admit(&self, cnm: u32, inm: u32) -> RC<(U, B)> {
        self.0.m_prep_ctor_admit(cnm, inm)
    }
    fn prep_rec_admit(
        &self,
        rnm: u32,
        tnm: u32,
        tm: u64,
        ipr: B,
        idnz: B,
        sub: B,
        c0: O<u64>,
    ) -> RC<B> {
        self.0
            .m_prep_rec_admit(RecAdmitReq(rnm, tnm, tm, ipr, idnz, sub, c0))
    }
    fn check_ind_pre(&self, nm: u32) -> RC {
        self.0.m_check_ind_pre(nm)
    }
    fn intern_raw_expr(&mut self, raw: u64, d: U) -> RC<E> {
        self.0.m_intern_raw_expr(raw, d)
    }
    fn rwo_abs_1(&mut self, e: E, fid: u32, d: U) -> RC<E> {
        self.0.m_rwo_abs_1(e, fid, d)
    }
    fn dc_push(&mut self, e: E) -> CicArgSpan {
        self.0.m_dc_push(e)
    }
    fn validate_lps_and_intern(&mut self, nm: u32, rhs_opt: O<u64>) -> RC<E> {
        self.0.m_validate_lps_and_intern(nm, rhs_opt)
    }
    fn finalize_icr(&mut self, req: CicIcrFinish) -> RC<Vs> {
        self.0.m_finalize_icr(req)
    }
    fn finalize_axiom(&mut self, nm: u32) -> RC<Vs> {
        self.0.m_finalize_axiom(nm)
    }
    fn dq_op(&mut self, t: E, s: E, rec: O<B>) -> B {
        self.0.m_dq_op(t, s, rec)
    }
    fn unfold_guard_obs(&mut self, nm: u32, ctx: Uc, ln: U) -> RC<O<u64>> {
        self.0.m_unfold_guard_obs(nm, ctx, ln)
    }
    fn rwo_inst(&mut self, e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> {
        self.0.m_rwo_inst(e, sp, sv, d)
    }
    fn mentions_ind_block(&mut self, e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> {
        self.0.m_mentions_ind_block(e, inm, mode, ex_c, d)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, M: KcMode<'a>> cw::CicKcAux<'a> for KcBox<'a, M> {
    fn kc_lps(&self, nm: u32) -> &'a [u32] {
        self.g().cb_lps(nm)
    }
    fn kc_ind_s(&self, nm: u32) -> (&'a [u32], &'a [u32]) {
        self.g().cb_ind_slices(nm)
    }
    fn kc_raw_expr(&self, eid: u64) -> O<cw::CicRawExprView> {
        self.g().cb_raw_expr(eid)
    }
    fn kc_raw_us(&self, eid: u64) -> &'a [u64] {
        self.g().cb_raw_us(eid)
    }
    fn kc_raw_lit(&self, eid: u64) -> &'a [u8] {
        self.g().cb_raw_lit(eid)
    }
    fn kc_ie_get(&self, eid: u64) -> O<E> {
        self.0.core_ref().kc_ie_get(eid)
    }
    fn kc_ie_put(&mut self, eid: u64, kid: E) {
        self.0.core_mut().kc_ie_put(eid, kid)
    }
    fn kc_ab_rev(&mut self, start: U) {
        self.0.core_mut().kc_ab_rev(start)
    }
    fn kc_sync(&mut self) {
        self.0.core_mut().kc_sync()
    }
    fn kc_il(&mut self, eid: u64, alw: O<&[u32]>, d: U) -> RC<L> {
        let md = self.0.core_ref().s.limits.max_depth;
        if md > CIC_MAX_SAFE_DEPTH {
            return Err(Cce::DepthExceeded);
        }
        cic_intern_level(self, eid, alw, d, md)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct KcBaseInner<'a, O_: Uo = NoOp>(CoreKc<'a, O_>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, T: Uo> KcMode<'a> for KcBaseInner<'a, T> {
    type Obs = T;
    fn core_ref(&self) -> &CoreKc<'a, T> {
        &self.0
    }
    fn core_mut(&mut self) -> &mut CoreKc<'a, T> {
        &mut self.0
    }
    fn m_prep_ctor_admit(&self, _cnm: u32, _inm: u32) -> RC<(U, B)> {
        Err(Cce::InvalidCtor)
    }
    fn m_prep_rec_admit(&self, _r: RecAdmitReq) -> RC<B> {
        Err(Cce::InvalidRec)
    }
    fn m_check_ind_pre(&self, _nm: u32) -> RC {
        Err(Cce::InvalidInd)
    }
    fn m_intern_raw_expr(&mut self, _raw: u64, _d: U) -> RC<E> {
        Err(Cce::UnknownConst)
    }
    fn m_rwo_abs_1(&mut self, _e: E, _fid: u32, _d: U) -> RC<E> {
        Err(Cce::UnknownConst)
    }
    fn m_dc_push(&mut self, e: E) -> CicArgSpan {
        CicArgSpan {
            head: e,
            start: 0,
            len: 0,
        }
    }
    fn m_validate_lps_and_intern(&mut self, _nm: u32, _rhs_opt: O<u64>) -> RC<E> {
        Err(Cce::UnknownConst)
    }
    fn m_finalize_icr(&mut self, _req: CicIcrFinish) -> RC<Vs> {
        Err(Cce::InvalidInd)
    }
    fn m_finalize_axiom(&mut self, _nm: u32) -> RC<Vs> {
        Err(Cce::ForbiddenAxiom)
    }
    fn m_dq_op(&mut self, _t: E, _s: E, _rec: O<B>) -> B {
        false
    }
    fn m_unfold_guard_obs(&mut self, _nm: u32, _ctx: Uc, _ln: U) -> RC<O<u64>> {
        Err(Cce::UnknownConst)
    }
    fn m_rwo_inst(&mut self, _e: E, _sp: O<(U, U)>, _sv: E, _d: U) -> RC<E> {
        Err(Cce::UnknownConst)
    }
    fn m_mentions_ind_block(&mut self, _e: E, _inm: u32, _mode: u8, _ex_c: u32, _d: U) -> RC<B> {
        Err(Cce::InvalidInd)
    }
}
type KcBase<'a, O_ = NoOp> = KcBox<'a, KcBaseInner<'a, O_>>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct KcFull<'a, O_: Uo = NoOp>(KcBase<'a, O_>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, T: Uo> KcFull<'a, T> {
    fn rwo_m(&mut self, e: E, is_i: B, s: &[E], fv: u32, d: U) -> RC<E> {
        let md = self.0.core().s.limits.max_depth.saturating_add(2);
        dcl::cic_kc_rwo_ops::<_, _, M<(E, u32), E>>(&Ops, &mut self.0, e, is_i, s, fv, d, md)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, T: Uo> KcMode<'a> for KcFull<'a, T> {
    type Obs = T;
    fn core_ref(&self) -> &CoreKc<'a, T> {
        self.0.core()
    }
    fn core_mut(&mut self) -> &mut CoreKc<'a, T> {
        self.0.core_mut()
    }
    fn m_prep_ctor_admit(&self, cnm: u32, inm: u32) -> RC<(U, B)> {
        cw::cic_kc_prep_ctor(&self.0, cnm, inm)
    }
    fn m_prep_rec_admit(&self, r: RecAdmitReq) -> RC<B> {
        cw::cic_kc_prep_rec(&self.0, r.0, r.1, r.2, r.3, r.4, r.5, r.6)
    }
    fn m_check_ind_pre(&self, nm: u32) -> RC {
        cw::cic_kc_check_ind_pre(&self.0, nm)
    }
    fn m_intern_raw_expr(&mut self, raw: u64, d: U) -> RC<E> {
        {
            let md = self.0.core().s.limits.max_depth.saturating_add(2);
            cw::cic_kc_ie(&mut self.0, raw, d, md)
        }
    }
    fn m_rwo_abs_1(&mut self, e: E, fid: u32, d: U) -> RC<E> {
        self.rwo_m(e, false, &[], fid, d)
    }
    fn m_dc_push(&mut self, e: E) -> CicArgSpan {
        cw::cic_kc_dc_push(&mut self.0, e)
    }
    fn m_validate_lps_and_intern(&mut self, nm: u32, rhs_opt: O<u64>) -> RC<E> {
        CicBdl::validate_lps(&Ops, &mut self.0, nm, rhs_opt)
    }
    fn m_finalize_icr(&mut self, req: CicIcrFinish) -> RC<Vs> {
        cw::cic_kc_finalize_icr(&mut self.0, req)
    }
    fn m_finalize_axiom(&mut self, nm: u32) -> RC<Vs> {
        {
            let anm = self.0.core().g.0.dp(nm);
            cw::cic_kc_finalize_axiom(&mut self.0, nm, anm.as_str().as_bytes())
        }
    }
    fn m_dq_op(&mut self, t: E, s: E, rec: O<B>) -> B {
        {
            let (has, dlen) = (self.0.core().dq_contains(t, s), self.0.core().dq_len);
            let (p0, p1, hit, ins) = cw::cic_kc_dq_step(&self.0, t, s, rec, has, dlen);
            self.0.core_mut().dq_record_result(p0, p1, hit, ins)
        }
    }
    fn m_unfold_guard_obs(&mut self, nm: u32, ctx: Uc, ln: U) -> RC<O<u64>> {
        {
            let (v, n) = match cw::cic_kc_unfold_guard(&self.0, nm, ln, T::IS_NOOP) {
                Ok(pair) => pair,
                Err(e) => return Err(e),
            };
            if n {
                self.0.core_mut().notify_unfold(nm, ctx);
            }
            Ok(v)
        }
    }
    fn m_rwo_inst(&mut self, e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> {
        match sp {
            Some((s, n)) => {
                let sl = self.0.core().copy_ab_span(s, n);
                self.rwo_m(e, true, sl.as_slice(), 0, d)
            }
            None => {
                let one = [sv];
                self.rwo_m(e, true, &one, 0, d)
            }
        }
    }
    fn m_mentions_ind_block(&mut self, e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> {
        {
            let (tgts, ba) = match self.0.core_mut().prepare_mentions_block(inm, mode, ex_c) {
                Ok(pair) => pair,
                Err(err) => return Err(err),
            };
            let g = self.0.core().g;
            dcl::cic_kc_mentions_ind_ops::<_, H, String, _, _, V<(E, U)>, S3>(
                &Ops,
                &mut self.0,
                &g,
                &tgts,
                ba,
                e,
                d,
            )
        }
    }
}
type KC<'a, O_ = NoOp> = KcBox<'a, KcFull<'a, O_>>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, T: Uo> KC<'a, T> {
    fn new(g: Kes<'a>, l: Kl, em: Em, obs: T, _cp: O<&'a Bcp>, ov: U) -> Self {
        KcBox(
            KcFull(KcBox(
                KcBaseInner(CoreKc::new(Ops, Ew(g), l, em, ObsW(obs), ov)),
                core::marker::PhantomData,
            )),
            core::marker::PhantomData,
        )
    }
    fn dp(&self, n: u32) -> String {
        self.core().g.0.dp(n)
    }
    fn cdecl_ctx(&mut self, d: &Ed) -> R<Vs> {
        let is_d = self.core().g.0.delta().is_some();
        let r = match cic_check_decl_body(self, d.name) {
            Ok(v) => Ok(v),
            Err(e) => {
                let nm = self.dp(d.name);
                Err(Ne::new(
                    cic_map_exec_err_code_for_mode(e, is_d),
                    concat_str_ops(nm.as_str(), ":"),
                ))
            }
        };
        self.core_mut().kc_sync();
        r
    }
    fn into_core(self) -> CoreKc<'a, T> {
        self.0 .0 .0 .0
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V3>> {
    match CicBdl::topo_multi(&Ops, &Ew(dag), dag.decl_order(), roots, l.max_decls) {
        Ok(v) => Ok(v),
        Err(e) => Err(Ne::from(e)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_export_dag_kernel(dag: &Dag, r: &str, l: &Kl) -> R<Nkr> {
    check_export_dag_kernel_with_mode(dag, r, l, Em::Standard)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_export_dag_kernel_with_mode(dag: &Dag, r: &str, l: &Kl, m: Em) -> R<Nkr> {
    let mut noop = NoOp;
    check_export_dag_kernel_with_observer(dag, r, l, m, &mut noop)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_export_dag_kernel_with_observer<T: Uo>(
    dag: &Dag,
    root: &str,
    l: &Kl,
    m: Em,
    o: &mut T,
) -> R<Nkr> {
    vlim(l)?;
    let rn = match dag.lk(root) {
        Some(id) => id,
        None => return Err(Ne::ke(QU)),
    };
    let root_arr = [rn];
    let topo = topo_multi(dag, &root_arr, l)?;
    let mut ch = KC::new(Kes::Full(dag), *l, m, o, None, 0);
    let (di, dh) = (ch.core().dq_inserts, ch.core().dq_hits);
    let (_ew, dqw): (VerifiedCicEnvStateWitness, VerifiedCicDefEqCoreWitness) =
        match dcl::cic_run_full_kernel_with_witness(&Ops, &mut ch, &topo, *l, di, dh) {
            Ok(pair) => pair,
            Err((nm, e)) => {
                let dnm = ch.dp(nm);
                return Err(Ne::new(
                    cic_map_exec_err_code_for_mode(e, false),
                    concat_str_ops(dnm.as_str(), ":"),
                ));
            }
        };
    Ok(Nkr::from_verified_witness(
        Ops,
        &dqw,
        root.to_owned(),
        ax_mask(dqw.permitted_axiom_mask()),
    ))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BaseEnvCheckpoint(
    B3,
    S<String>,
    S3,
    V3,
    u8,
    M<u32, u8>,
    M<String, u32>,
    Dag,
    FLA,
    FEA,
    M<u64, L>,
    M<u64, E>,
    Caches,
    [B; 2],
    [B; 8],
    V<String>,
    U,
    U,
    u64,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseEnvCheckpoint {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn closure_blake3(&self) -> B3 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_decl_names(&self) -> &S<String> {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms_used(&self) -> &[String] {
        &self.15
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_theorems(&self) -> U {
        self.16
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_defs(&self) -> U {
        self.17
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn steps_used(&self) -> u64 {
        self.18
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bcp {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_decl_count(&self) -> U {
        self.1.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expr_nodes_allocated(&self) -> U {
        self.9.nodes.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lk_disp(&self, d: &str) -> O<u32> {
        {
            if d.is_empty() {
                Some(0)
            } else {
                match self.7.lk(d) {
                    Some(id) => Some(id),
                    None => match self.6.get(d) {
                        Some(id) => Some(*id),
                        None => None,
                    },
                }
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaKernelReport(
    B3,
    B3,
    O<String>,
    U,
    U,
    U,
    U,
    V<String>,
    O<V<String>>,
    O<B3>,
    u64,
    U,
    U,
    U,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BinaryDeltaKernelReport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_closure_blake3(&self) -> B3 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_payload_blake3(&self) -> B3 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_decl_count(&self) -> U {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_checked_decls(&self) -> U {
        self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_checked_theorems(&self) -> U {
        self.5
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_checked_defs(&self) -> U {
        self.6
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms_used(&self) -> &[String] {
        &self.7
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn meaning_closure_blake3(&self) -> O<B3> {
        self.9
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn steps_used(&self) -> u64 {
        self.10
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_expr_nodes_allocated(&self) -> U {
        self.11
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn total_expr_nodes_in_env(&self) -> U {
        self.12
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn delta_wire_bytes(&self) -> U {
        self.13
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bdr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_axioms_used(&self) -> O<&[String]> {
        match &self.8 {
            Some(v) => Some(v.as_slice()),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_root(&self) -> O<&str> {
        match &self.2 {
            Some(s) => Some(s.as_str()),
            None => None,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn dlim(l: Kl) -> DriverLimits {
    l.to_driver_limits()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vlim(l: &Kl) -> R {
    match check_arena_alloc_capacity(0, 0, l.max_expr_nodes) {
        Ok(_) => {}
        Err(_) => return Err(Ne::ke(E_KERNEL_ALLOC_EXCEEDED)),
    }
    match cic_validate_kernel_limits(*l) {
        Ok(()) => Ok(()),
        Err(e) => Err(Ne::from(e)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ax_bit(nm: &str) -> O<u8> {
    cic_ax_bit_from_name(nm.as_bytes())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> R<Bcp> {
    checkpoint_base_env_with_mode(n, r, m, l, Em::Standard)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn checkpoint_base_env_with_mode(n: &[u8], r: Bcr<'_>, m: U, l: &Kl, em: Em) -> R<Bcp> {
    let dag = match Dag::parse_ndjson(n, m) {
        Ok(d) => d,
        Err(e) => return Err(Ne::from(e)),
    };
    checkpoint_base_dag_with_mode(dag, r, l, em)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> R<Bcp> {
    checkpoint_base_dag_with_mode(d, r, l, Em::Standard)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct BaseChk<'a, 'b>(&'a mut KC<'b, NoOp>, &'b Dag);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreBaseCheckHost<Ne> for BaseChk<'_, '_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bc_check_decl(&mut self, nm: u32) -> R<u8> {
        let decl = match self.1.get_decl(nm) {
            Some(d) => d,
            None => return Err(Ne::ke(QU)),
        };
        let vs = self.0.cdecl_ctx(decl)?;
        Ok(vs.permitted_axiom_bit)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bc_map_exec_err(&self, e: Cce) -> Ne {
        Ne::from(e)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn checkpoint_base_dag_with_mode(bd: Dag, roots: Bcr<'_>, l: &Kl, mode: Em) -> R<Bcp> {
    vlim(l)?;
    let rids: V3 = match roots {
        Bcr::AllDeclsInDag => {
            let mut out: V3 = V::new();
            out.extend_from_slice(bd.decl_order());
            out
        }
        Bcr::ReachableFrom(rs) => {
            let mut out: V3 = V::with_capacity(rs.len());
            let mut i: U = 0;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        i <= rs@.len(),
                    decreases rs@.len() - i,
                )
            )]
            while i < rs.len() {
                match bd.lk(rs[i]) {
                    Some(id) => out.push(id),
                    None => return Err(Ne::ke(QU)),
                }
                i = i + 1;
            }
            out
        }
    };
    match cic_checkpoint_require_nonempty_roots(rids.len()) {
        Ok(()) => {}
        Err(e) => return Err(Ne::from(e)),
    }
    let topo = topo_multi(&bd, rids.as_slice(), l)?;
    let (mut vids, mut bn, mut xnm, mut bam) = (S::new(), S::new(), M::new(), M::new());
    let (lv, ex, lm, em, cc, bp, op, cl_b3, dqw) = {
        let mut ch = KC::new(Kes::Full(&bd), *l, mode, NoOp, None, 0);
        let (bmask, ct, cd) = dce::cic_env_checkpoint_decls_ops(
            &Ops,
            &Ew(&bd),
            &mut BaseChk(&mut ch, &bd),
            &topo,
            &mut vids,
            &mut bn,
            &mut xnm,
            &mut bam,
        )?;
        let mut all_ids: V6 = V::new();
        let mut lm_keys = ch.core().lm.keys();
        drain_copy(&mut lm_keys, &mut all_ids);
        let mut em_keys = ch.core().emp.keys();
        drain_copy(&mut em_keys, &mut all_ids);
        let cl_b3 = compute_base_closure_blake3(&bd, &bn)?;
        let (di, dh) = (ch.core().dq_inserts, ch.core().dq_hits);
        let (bp, op, _ew, dqw) = match dcl::cic_finalize_base_checkpoint_with_witness::<_, _, S3, V6>(
            &Ops,
            &mut ch,
            &vids,
            all_ids.as_slice(),
            vids.len(),
            bn.len(),
            topo.len(),
            ct,
            cd,
            bmask,
            *l,
            &cl_b3,
            di,
            dh,
        ) {
            Ok(v) => v,
            Err(e) => return Err(Ne::from(e)),
        };
        let (lv, ex, lm, em, cc) = ch.into_core().into_frozen_parts();
        (lv, ex, lm, em, cc, bp, op, cl_b3, dqw)
    };
    match CicBdl::propagate_base_sccs(&Ops, &Ew(&bd), &topo, &vids, &mut bam) {
        Ok(()) => {}
        Err(e) => return Err(Ne::from(e)),
    }
    let mut sids: V3 = V::new();
    let mut vids_it = vids.iter();
    drain_copy(&mut vids_it, &mut sids);
    let am = dqw.permitted_axiom_mask();
    Ok(Bcp(
        cl_b3,
        bn,
        vids,
        sids,
        am,
        bam,
        xnm,
        bd,
        lv,
        ex,
        lm,
        em,
        cc,
        bp,
        op,
        ax_mask(am),
        dqw.checked_theorems(),
        dqw.checked_defs(),
        dqw.steps_used(),
    ))
}
mod delta_verify;
pub use delta_verify::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::ports::NoStdLeanKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn checkpoint_base_env(&self, n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> R<Bcp> {
        checkpoint_base_env_with_mode(n, r, m, l, self.eval_mode())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn checkpoint_base_dag(&self, d: Dag, r: Bcr<'_>, l: &Kl) -> R<Bcp> {
        checkpoint_base_dag_with_mode(d, r, l, self.eval_mode())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_binary_delta_export(&self, b: &Bcp, d: &[u8], p: &Dvp) -> R<Bdr> {
        verify_binary_delta_export_with_mode(b, d, p, self.eval_mode())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_binary_delta_export_with_observer<T: Uo>(
        &self,
        b: &Bcp,
        d: &[u8],
        p: &Dvp,
        o: &mut T,
    ) -> R<Bdr> {
        verify_binary_delta_export_with_observer(b, d, p, self.eval_mode(), o)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_binary_delta_export_with_code_binding(
        &self,
        b: &Bcp,
        d: &[u8],
        p: &Dvp,
        x: &DeltaCodeBinding,
        c: &[u8],
    ) -> R<Bdr> {
        verify_binary_delta_export_with_code_binding(b, d, p, self.eval_mode(), x, c)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_delta_against_base_checkpoint(&self, b: &Bcp, d: &[u8], p: &Dvp) -> R<Bdr> {
        self.verify_binary_delta_export(b, d, p)
    }
}
