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
    lean_kernel_level_core::{LeanKernelLevelError as KLE, LevelNode as LN},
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
type FLA = dce::CoreFrozenLevelArena<V<LN>, M<LN, L>>;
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
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(it),
            vstd::std_specs::iter::IteratorSpec::decrease(it) is Some,
    )
)]
pub(super) fn drain_copy<'a, T: Copy + 'a, I: core::iter::Iterator<Item = &'a T>>(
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
            Some(k) => out.push(*k),
            None => break,
        }
    }
}
fn concat_str_ops(a: &str, b: &str) -> String {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let mut buf: V<u8> = V::with_capacity(ab.len().saturating_add(bb.len()));
    buf.extend_from_slice(ab);
    buf.extend_from_slice(bb);
    match dce::CoreStrOps::s_from_utf8(&Ops, buf.as_slice()) {
        Some(s) => s,
        None => String::new(),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait UnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: Uc);
}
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
    im! {
        @v s;
        pub events() -> &[DeltaUnfoldEvent] => s.0.events_inner().as_slice();
        pub total_unfolds() -> u64 => s.0.total_unfolds();
        pub dropped_events() -> u64 => s.0.dropped_events();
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
define_coded_error!(@v NoStdKernelError, k);
impl_from_err!(Ne; OptionBNoStdError, BinaryDeltaError);
macro_rules! fke {
    ($($t:ty => $e:ident : $b:expr),+ $(,)?) => {
        $(
            #[cfg(verus_keep_ghost)]
            verus! {
                impl vstd::std_specs::convert::FromSpecImpl<$t> for Ne {
                    open spec fn obeys_from_spec() -> bool {
                        false
                    }
                    open spec fn from_spec(_v: $t) -> Self {
                        arbitrary()
                    }
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            impl From<$t> for Ne {
                #[cfg_attr(verus_keep_ghost, verus_verify)]
                fn from($e: $t) -> Self {
                    Self::ke($b)
                }
            }
        )+
    };
}
fke!(
    KLE => e: cic_map_level_err_code(e),
    Cce => e: e.error_code(),
    CicDeltaCheckError => e: e.error_code()
);
#[derive(Clone, Copy)]
enum KernelEnvSource<'a> {
    Full(&'a Dag),
    Delta(&'a Bcp, &'a Deo),
}
impl<'a> Kes<'a> {
    im! {
        val k;
        delta() -> O<(&'a Bcp, &'a Deo)> => match k {
            Self::Full(_) => None,
            Self::Delta(c, o) => Some((c, o)),
        };
        bd() -> &'a Dag => match k {
            Self::Full(d) => d,
            Self::Delta(c, _) => &c.7,
        };
        di(id: u64) -> O<(&'a Deo, U)> => match k {
            Self::Full(_) => None,
            Self::Delta(_, o) => match cic_decode_delta_id(id) {
                Some(i) => Some((o, i)),
                None => None,
            },
        };
        dname(n: u32) -> O<&'a str> => match k {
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
        };
        ge(id: u64) -> O<&'a Ex> => match k.di(id) {
            Some((o, i)) => {
                if i < o.3.len() {
                    Some(&o.3[i])
                } else {
                    None
                }
            }
            None => k.bd().get_expr(id),
        };
        gd(n: u32) -> O<&'a Ed> => match k {
            Self::Full(d) => d.get_decl(n),
            Self::Delta(cp, ov) => match ov.4.get(&n) {
                Some(d) => Some(d),
                None => {
                    if cp.2.contains(&n) {
                        cp.7.get_decl(n)
                    } else {
                        None
                    }
                }
            },
        };
        pin_nest(n: u32) -> B => {
            let base_ok = match k {
                Self::Full(_) => true,
                Self::Delta(c, o) => !o.4.contains_key(&n) && c.2.contains(&n),
            };
            base_ok && k.bd().is_pinned_lean435_nested_decl(n)
        };
        deps(r: u64, d: &mut S3) -> R => match cdeps(&k, r, false, d) {
            Ok(()) => Ok(()),
            Err(e) => Err(Ne::new(QU, e.message)),
        };
        tdig_id(id: u32) -> R<B3> => {
            let mut ctx = ExportDeclDigestCtx::new();
            match tdig_fresh(&k, id, &mut ctx, 0, false) {
                Ok((dig, _)) => Ok(dig),
                Err(e) => Err(Ne::new(QU, e.message)),
            }
        };
    }
}
impl EV for Kes<'_> {
    im! {
        k;
        lv(id: u64) -> O<El> => match k.di(id) {
            Some((o, i)) => {
                if i < o.2.len() {
                    Some(o.2[i])
                } else {
                    None
                }
            }
            None => k.bd().get_level(id),
        };
        ex(id: u64) -> O<&Ex> => k.ge(id);
        dc(n: u32) -> O<&Ed> => k.gd(n);
        sb(n: u32) -> O<&[u32]> => match *k {
            Kes::Full(d) => d.inductive_siblings(n),
            Kes::Delta(cp, ov) => match ov.6.get(&n) {
                Some(v) => Some(v.as_slice()),
                None => {
                    if cp.2.contains(&n) {
                        cp.7.inductive_siblings(n)
                    } else {
                        None
                    }
                }
            },
        };
        nm(n: u32, e: &str) -> B => match k.dname(n) {
            Some(s) => optb_bytes_eq(s.as_bytes(), e.as_bytes()),
            None => k.bd().nm(n, e),
        };
        lk(d: &str) -> O<u32> => match *k {
            Kes::Full(dag) => dag.lk(d),
            Kes::Delta(c, o) => match c.lk_disp(d) {
                Some(id) => Some(id),
                None => match o.1.get(d) {
                    Some(id) => Some(*id),
                    None => None,
                },
            },
        };
        dp(n: u32) -> String => match k.dname(n) {
            Some(s) => s.to_owned(),
            None => k.bd().dp(n),
        };
        ed(id: u64) -> O<B3> => {
            if k.delta().is_none() || dce::cic_env_id_is_base(id) {
                match k.bd().expr_merkle_digest(id) {
                    Ok(dig) => Some(dig),
                    Err(_) => None,
                }
            } else {
                None
            }
        };
    }
    fn hn(&self, n: u32, h: &mut H) {
        if let Some(d) = self.dname(n) {
            dcl::cic_hash_delta_name_ops::<V<_>, _, _>(&Ops, d, h);
        } else {
            self.bd().hn(n, h);
        }
    }
    fn cn(&self, a: u32, b: u32) -> Ord {
        if a == b {
            Ord::Equal
        } else if self.delta().is_none() || dce::cic_env_names_both_base(a, b) {
            self.bd().cn(a, b)
        } else {
            let (sa, sb) = (self.dp(a), self.dp(b));
            let cmp = dcl::cic_cmp_delta_names_ops::<V<_>, _>(&Ops, sa.as_str(), sb.as_str());
            if cmp < 0 {
                Ord::Less
            } else if cmp > 0 {
                Ord::Greater
            } else {
                Ord::Equal
            }
        }
    }
}
impl<'a> CoreCicEnvBridge<'a, H, String, V<LN>, M<LN, L>, V<CN>, V3, V<u8>> for Ew<Kes<'a>> {
    im! {
        w;
        cb_is_delta_mode() -> B => w.0.delta().is_some();
        cb_is_delta_decl(nm: u32) -> B => match w.0 {
            Kes::Full(_) => false,
            Kes::Delta(_, o) => o.4.contains_key(&nm),
        };
        cb_pin_nest(nm: u32) -> B => w.0.pin_nest(nm);
        cb_lps(nm: u32) -> &'a [u32] => match w.0.gd(nm) {
            Some(d) => lp(d),
            None => &[],
        };
        cb_ind_slices(nm: u32) -> (&'a [u32], &'a [u32]) => match w.0.gd(nm) {
            Some(d) => match d.detail.as_ind() {
                Some(i) => (i.1, i.2),
                None => (&[], &[]),
            },
            None => (&[], &[]),
        };
        cb_rec_all(nm: u32) -> &'a [u32] => match w.0.gd(nm) {
            Some(d) => match d.detail.as_rec() {
                Some(r) => r.0,
                None => &[],
            },
            None => &[],
        };
        cb_raw_expr(eid: u64) -> O<cw::CicRawExprView> => match w.0.ge(eid) {
            Some(e) => Some(dce::cic_env_raw_expr_view_core(e.as_ref())),
            None => None,
        };
        cb_raw_us(eid: u64) -> &'a [u64] => match w.0.ge(eid) {
            Some(Ex::Const { name: _, us }) => us.as_slice(),
            _ => &[],
        };
        cb_raw_lit(eid: u64) -> &'a [u8] => match w.0.ge(eid) {
            Some(Ex::Lit(Elit::NatVal(s) | Elit::StrVal(s))) => s.as_bytes(),
            _ => &[],
        };
        cb_tdig_id(nm: u32) -> O<B3> => match w.0.tdig_id(nm) {
            Ok(dig) => Some(dig),
            Err(_) => None,
        };
        cb_rec_sibling_name(inm: u32) -> O<u32> => {
            let base = w.0.dp(inm);
            let rec_name = concat_str_ops(base.as_str(), dce::DAG_CIC_ENV_REC_SUFFIX);
            w.0.lk(rec_name.as_str())
        };
        cb_base_lm_get(eid: u64) -> O<L> => match w.0 {
            Kes::Full(_) => None,
            Kes::Delta(b, _) => match b.10.get(&eid) {
                Some(v) => Some(*v),
                None => None,
            },
        };
        cb_base_em_get(eid: u64) -> O<E> => match w.0 {
            Kes::Full(_) => None,
            Kes::Delta(b, _) => match b.11.get(&eid) {
                Some(v) => Some(*v),
                None => None,
            },
        };
        cb_base_cc_get(slot: U, e: E) -> O<E> => match w.0 {
            Kes::Full(_) => None,
            Kes::Delta(b, _) => {
                if slot < 3 {
                    match b.12[slot].get(&e) {
                        Some(v) => Some(*v),
                        None => None,
                    }
                } else {
                    None
                }
            }
        };
        cb_base_hdr() -> O<(&'a B3, [B; 2], [B; 8])> => match w.0 {
            Kes::Full(_) => None,
            Kes::Delta(c, _) => Some((&c.0, c.13, c.14)),
        };
        cb_base_lv() -> O<&'a FLA> => match w.0 {
            Kes::Full(_) => None,
            Kes::Delta(c, _) => Some(&c.8),
        };
        cb_base_ex() -> O<&'a FEA> => match w.0 {
            Kes::Full(_) => None,
            Kes::Delta(c, _) => Some(&c.9),
        };
    }
    fn cb_lv_slices<'b>(&self, lv_b: &'b [LN], lv_d: &'b [LN]) -> dcl::CoreLvSlices<'b> {
        dcl::CoreLvSlices { lv_b, lv_d }
    }
}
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
    V<LN>,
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
struct KC<'a, O_: Uo = NoOp>(CoreKc<'a, O_>);
impl<'a, T: Uo> KC<'a, T> {
    fn new(g: Kes<'a>, l: Kl, em: Em, obs: T, _cp: O<&'a Bcp>, ov: U) -> Self {
        Self(CoreKc::new(Ops, Ew(g), l, em, ObsW(obs), ov))
    }
    fn dp(&self, n: u32) -> String {
        self.0.g.0.dp(n)
    }
    fn rwo_m(&mut self, e: E, is_i: B, s: &[E], fv: u32, d: U) -> RC<E> {
        let md = self.0.s.limits.max_depth.saturating_add(2);
        dcl::cic_kc_rwo_ops::<_, _, M<(E, u32), E>>(&Ops, self, e, is_i, s, fv, d, md)
    }
    fn cdecl_ctx(&mut self, d: &Ed) -> R<Vs> {
        let is_d = self.0.g.0.delta().is_some();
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
        self.0.kc_sync();
        r
    }
}
macro_rules! fwd0 {
    ($($f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)?);+ $(;)?) => {
        $(fn $f(&self, $($a: $t),*) $(-> $r)? { self.0.$f($($a),*) })+
    };
    (mut; $($f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)?);+ $(;)?) => {
        $(fn $f(&mut self, $($a: $t),*) $(-> $r)? { self.0.$f($($a),*) })+
    };
    (g; $($f:ident => $g:ident ($($a:ident : $t:ty),*) -> $r:ty);+ $(;)?) => {
        $(fn $f(&self, $($a: $t),*) -> $r { self.0.g.$g($($a),*) })+
    };
}
impl<'a, T: Uo> cw::CicKcAux<'a> for KC<'a, T> {
    fwd0!(g;
        kc_lps => cb_lps(nm: u32) -> &'a [u32];
        kc_ind_s => cb_ind_slices(nm: u32) -> (&'a [u32], &'a [u32]);
        kc_raw_expr => cb_raw_expr(eid: u64) -> O<cw::CicRawExprView>;
        kc_raw_us => cb_raw_us(eid: u64) -> &'a [u64];
        kc_raw_lit => cb_raw_lit(eid: u64) -> &'a [u8];
    );
    fwd0!(kc_ie_get(eid: u64) -> O<E>);
    fwd0!(mut; kc_ie_put(eid: u64, kid: E); kc_ab_rev(start: U); kc_sync());
    fn kc_il(&mut self, eid: u64, alw: O<&[u32]>, d: U) -> RC<L> {
        let md = self.0.s.limits.max_depth;
        cic_intern_level(self, eid, alw, d, md)
    }
}
impl<T: Uo> Ckh for KC<'_, T> {
    fwd0!(
        st() -> &KS; view() -> Cav<'_>; cache_get(e: E, k: Mk, cl_only: B) -> O<E>;
        raw_level(eid: u64) -> O<Crl>; decl_head(nm: u32) -> O<CicDeclHead>;
        ind_info(nm: u32) -> O<CicIndInfo>; ctor_info(nm: u32) -> O<CicCtorInfo>;
        rec_info(nm: u32) -> O<CicRecInfo>; rec_rule_at(nm: u32, idx: U) -> O<CicRecRuleInfo>;
        unfold_hint(h: E) -> O<Crh>; rec_target_idx(rnm: u32) -> O<U>;
    );
    fwd0!(g;
        decl_lps => cb_lps(nm: u32) -> &[u32];
        ind_slices => cb_ind_slices(nm: u32) -> (&[u32], &[u32]);
        rec_all => cb_rec_all(nm: u32) -> &[u32];
        decl_digest_opt => cb_tdig_id(nm: u32) -> O<B3>;
        rec_sibling_rec_name => cb_rec_sibling_name(inm: u32) -> O<u32>;
    );
    fwd0!(mut;
        split_mut() -> (&mut KS, Cav<'_>); lv_intern(nd: LN) -> RC<L>;
        lm_op(eid: u64, set: O<L>) -> O<L>; ex_alloc(nd: CN, us: &[u32], lit: &[u8]) -> RC<E>;
        ex_alloc_const_span(nm: u32, s: U, n: U) -> RC<E>; alloc_nat_u128(v: u128) -> RC<E>;
        local_push(ld: CicLocalDecl); arg_push(v: E); ib_push(fid: u32, fv: E, dom: E);
        lv_push(v: L); buf_trunc(w: Chb, n: U); clear_decl_caches();
        expand_nat_lit_node(e: E, pin: B) -> RC<O<O<E>>>; cache_put(k: E, v: E, kind: Mk);
    );
    im! {
        c;
        lookup_name_str(s: &str) -> O<u32> => c.0.g.0.lk(s);
        name_is_str(nm: u32, s: &str) -> B => c.0.g.0.nm(nm, s);
        prep_ctor_admit(cnm: u32, inm: u32) -> RC<(U, B)> => cw::cic_kc_prep_ctor(c, cnm, inm);
        prep_rec_admit(rnm: u32, tnm: u32, tm: u64, ipr: B, idnz: B, sub: B, c0: O<u64>) -> RC<B> => cw::cic_kc_prep_rec(c, rnm, tnm, tm, ipr, idnz, sub, c0);
        check_ind_pre(nm: u32) -> RC => cw::cic_kc_check_ind_pre(c, nm);
    }
    im! {
        mut c;
        intern_raw_expr(raw: u64, d: U) -> RC<E> => {
            let md = c.0.s.limits.max_depth.saturating_add(2);
            cw::cic_kc_ie(c, raw, d, md)
        };
        rwo_abs_1(e: E, fid: u32, d: U) -> RC<E> => c.rwo_m(e, false, &[], fid, d);
        dc_push(e: E) -> CicArgSpan => cw::cic_kc_dc_push(c, e);
        validate_lps_and_intern(nm: u32, rhs_opt: O<u64>) -> RC<E> => CicBdl::validate_lps(&Ops, c, nm, rhs_opt);
        finalize_icr(req: CicIcrFinish) -> RC<Vs> => cw::cic_kc_finalize_icr(c, req);
        finalize_axiom(nm: u32) -> RC<Vs> => {
            let anm = c.dp(nm);
            cw::cic_kc_finalize_axiom(c, nm, anm.as_bytes())
        };
        dq_op(t: E, s: E, rec: O<B>) -> B => {
            let (has, dlen) = (c.0.dq_contains(t, s), c.0.dq_len);
            let (p0, p1, hit, ins) = cw::cic_kc_dq_step(c, t, s, rec, has, dlen);
            c.0.dq_record_result(p0, p1, hit, ins)
        };
        unfold_guard_obs(nm: u32, ctx: Uc, ln: U) -> RC<O<u64>> => {
            let (v, n) = match cw::cic_kc_unfold_guard(c, nm, ln, T::IS_NOOP) {
                Ok(pair) => pair,
                Err(e) => return Err(e),
            };
            if n {
                c.0.notify_unfold(nm, ctx);
            }
            Ok(v)
        };
        rwo_inst(e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> => match sp {
            Some((s, n)) => {
                let sl = c.0.copy_ab_span(s, n);
                c.rwo_m(e, true, sl.as_slice(), 0, d)
            }
            None => {
                let one = [sv];
                c.rwo_m(e, true, &one, 0, d)
            }
        };
        mentions_ind_block(e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> => {
            let (tgts, ba) = match c.0.prepare_mentions_block(inm, mode, ex_c) {
                Ok(pair) => pair,
                Err(err) => return Err(err),
            };
            let g = c.0.g;
            dcl::cic_kc_mentions_ind_ops::<_, H, String, _, _, V<(E, U)>, S3>(
                &Ops, c, &g, &tgts, ba, e, d,
            )
        };
    }
}
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V3>> {
    match CicBdl::topo_multi(&Ops, &Ew(dag), dag.decl_order(), roots, l.max_decls) {
        Ok(v) => Ok(v),
        Err(e) => Err(Ne::from(e)),
    }
}
pub fn check_export_dag_kernel(dag: &Dag, r: &str, l: &Kl) -> R<Nkr> {
    check_export_dag_kernel_with_mode(dag, r, l, Em::Standard)
}
pub fn check_export_dag_kernel_with_mode(dag: &Dag, r: &str, l: &Kl, m: Em) -> R<Nkr> {
    let mut noop = NoOp;
    check_export_dag_kernel_with_observer(dag, r, l, m, &mut noop)
}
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
    let (di, dh) = (ch.0.dq_inserts, ch.0.dq_hits);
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
impl_getters!(BaseEnvCheckpoint {
    copy closure_blake3 at 0: B3, ref base_decl_names at 1: S<String>,
    ref axioms_used at 15: [String], copy checked_theorems at 16: U,
    copy checked_defs at 17: U, copy steps_used at 18: u64,
});
impl Bcp {
    im! {
        b;
        pub base_decl_count() -> U => b.1.len();
        pub expr_nodes_allocated() -> U => b.9.nodes.len();
        lk_disp(d: &str) -> O<u32> => {
            if d.is_empty() {
                Some(0)
            } else {
                match b.7.lk(d) {
                    Some(id) => Some(id),
                    None => match b.6.get(d) {
                        Some(id) => Some(*id),
                        None => None,
                    },
                }
            }
        };
    }
}
sealed_record! {
    @v pub struct BinaryDeltaKernelReport(
        0 copy base_closure_blake3: B3, 1 copy delta_payload_blake3: B3, 2 raw target_root: O<String>,
        3 copy base_decl_count: U, 4 copy delta_checked_decls: U, 5 copy delta_checked_theorems: U,
        6 copy delta_checked_defs: U, 7 ref axioms_used: V<String> => [String],
        8 raw target_axioms_used: O<V<String>>, 9 copy meaning_closure_blake3: O<B3>,
        10 copy steps_used: u64, 11 copy delta_expr_nodes_allocated: U,
        12 copy total_expr_nodes_in_env: U, 13 copy delta_wire_bytes: U,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bdr {
    im! {
        @v b;
        pub target_axioms_used() -> O<&[String]> => match &b.8 {
            Some(v) => Some(v.as_slice()),
            None => None,
        };
        pub target_root() -> O<&str> => match &b.2 {
            Some(s) => Some(s.as_str()),
            None => None,
        };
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
pub fn checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> R<Bcp> {
    checkpoint_base_env_with_mode(n, r, m, l, Em::Standard)
}
pub fn checkpoint_base_env_with_mode(n: &[u8], r: Bcr<'_>, m: U, l: &Kl, em: Em) -> R<Bcp> {
    let dag = match Dag::parse_ndjson(n, m) {
        Ok(d) => d,
        Err(e) => return Err(Ne::from(e)),
    };
    checkpoint_base_dag_with_mode(dag, r, l, em)
}
pub fn checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> R<Bcp> {
    checkpoint_base_dag_with_mode(d, r, l, Em::Standard)
}
struct BaseChk<'a, 'b>(&'a mut KC<'b, NoOp>, &'b Dag);
impl dce::CoreBaseCheckHost<Ne> for BaseChk<'_, '_> {
    fn bc_check_decl(&mut self, nm: u32) -> R<u8> {
        let decl = match self.1.get_decl(nm) {
            Some(d) => d,
            None => return Err(Ne::ke(QU)),
        };
        let vs = self.0.cdecl_ctx(decl)?;
        Ok(vs.permitted_axiom_bit)
    }
    fn bc_map_exec_err(&self, e: Cce) -> Ne {
        Ne::from(e)
    }
}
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
        let mut lm_keys = ch.0.lm.keys();
        drain_copy(&mut lm_keys, &mut all_ids);
        let mut em_keys = ch.0.emp.keys();
        drain_copy(&mut em_keys, &mut all_ids);
        let cl_b3 = compute_base_closure_blake3(&bd, &bn)?;
        let (di, dh) = (ch.0.dq_inserts, ch.0.dq_hits);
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
        let (lv, ex, lm, em, cc) = ch.0.into_frozen_parts();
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
macro_rules! fwd_k {
    (@t $m:ident) => { $m };
    (@t $m:ident $f:ident) => { $f };
    ($($m:ident $(<$g:ident: $b:path>)? ($($p:ident : $t:ty),* $(; $($q:ident : $qt:ty),*)?) -> $r:ty $(=> $f:ident)?);+ $(;)?) => {
        impl crate::ports::NoStdLeanKernel {
            $(pub fn $m$(<$g: $b>)?(&self, $($p: $t,)* $($($q: $qt),*)?) -> R<$r> {
                fwd_k!(@t $m $($f)?)($($p,)* self.eval_mode() $(, $($q),*)?)
            })+
        }
    };
}
fwd_k!(
    checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> Bcp => checkpoint_base_env_with_mode;
    checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> Bcp => checkpoint_base_dag_with_mode;
    verify_binary_delta_export(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr => verify_binary_delta_export_with_mode;
    verify_binary_delta_export_with_observer<T: Uo>(b: &Bcp, d: &[u8], p: &Dvp; o: &mut T) -> Bdr;
    verify_binary_delta_export_with_code_binding(b: &Bcp, d: &[u8], p: &Dvp; x: &DeltaCodeBinding, c: &[u8]) -> Bdr;
    verify_delta_against_base_checkpoint(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr => verify_binary_delta_export_with_mode;
);
