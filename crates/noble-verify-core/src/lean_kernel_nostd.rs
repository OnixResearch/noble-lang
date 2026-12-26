#![forbid(unsafe_code)]
use crate::{binary_delta_export::*, option_b_dag::*, recipe::*};
use core::{
    cmp::Ordering as Ord,
    ops::{Deref, DerefMut},
};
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
const QU: &str = E_KERNEL_UNKNOWN_CONST;
const QI: &str = E_KERNEL_INVALID_IND;
const QY: &str = E_KERNEL_CYCLIC_DECL;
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
fn lp(d: &Ed) -> &[u32] {
    &d.level_params
}
fn hv(d: &Ed) -> B {
    d.value_expr.is_some()
}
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
struct ObsW<T>(T);
impl<T: Uo> dcl::CoreUnfoldObserverBridge for ObsW<T> {
    fn uo_is_noop(&self) -> B {
        T::IS_NOOP
    }
    fn uo_on_delta_unfold(&mut self, dn: &str, ctx: Uc) {
        self.0.on_delta_unfold(dn, ctx);
    }
}
struct EvMk;
impl dcl::CoreUnfoldEventMaker<String, DeltaUnfoldEvent> for EvMk {
    fn mk_unfold_event(&self, decl_name: String, context: Uc) -> DeltaUnfoldEvent {
        DeltaUnfoldEvent { decl_name, context }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordingUnfoldObserver(dce::CoreRecordingUnfoldObserver<V<DeltaUnfoldEvent>>);
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: U) -> Self {
        Self(dce::CoreRecordingUnfoldObserver::from_empty(
            vec![],
            max_events,
        ))
    }
    im! {
        s;
        pub events() -> &[DeltaUnfoldEvent] => s.0.events_inner();
        pub total_unfolds() -> u64 => s.0.total_unfolds();
        pub dropped_events() -> u64 => s.0.dropped_events();
        pub unfolded_decl_names() -> S<String> => s.0.events_inner().iter().map(|e| e.decl_name.clone()).collect();
    }
}
impl Uo for RecordingUnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, dn: &str, context: Uc) {
        dcl::cic_record_unfold_event_ops(&Ops, &EvMk, &mut self.0, dn, context);
    }
}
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
define_coded_error!(NoStdKernelError, k);
impl_from_err!(Ne; OptionBNoStdError, BinaryDeltaError);
macro_rules! fke {
    ($($t:ty => $e:ident : $b:expr),+ $(,)?) => { $(impl From<$t> for Ne { fn from($e: $t) -> Self { Self::ke($b) } })+ };
}
fke!(KLE => e: cic_map_level_err_code(e), Cce => e: e.error_code(), CicDeltaCheckError => e: e.error_code());
#[derive(Clone, Copy)]
enum KernelEnvSource<'a> {
    Full(&'a Dag),
    Delta(&'a Bcp, &'a Deo),
}
impl<'a> Kes<'a> {
    im! {
        val k;
        delta() -> O<(&'a Bcp, &'a Deo)> => match k { Self::Full(_) => None, Self::Delta(c, o) => Some((c, o)) };
        cp() -> O<&'a Bcp> => k.delta().map(|x| x.0);
        bd() -> &'a Dag => match k { Self::Full(d) => d, Self::Delta(c, _) => &c.7 };
        di(id: u64) -> O<(&'a Deo, U)> => Some((k.delta()?.1, cic_decode_delta_id(id)?));
        dname(n: u32) -> O<&'a str> => Some(k.delta()?.1.0.get(cic_decode_delta_name(n)?).map_or("", String::as_str));
        ge(id: u64) -> O<&'a Ex> => k.di(id).map_or_else(|| k.bd().get_expr(id), |(o, i)| o.3.get(i));
        gd(n: u32) -> O<&'a Ed> => k.bo(n, |o| o.4.get(&n), |b| b.get_decl(n));
        pin_nest(n: u32) -> B => k.delta().is_none_or(|(c, o)| !o.4.contains_key(&n) && c.2.contains(&n)) && k.bd().is_pinned_lean435_nested_decl(n);
        deps(r: u64, d: &mut S3) -> R => cdeps(&k, r, false, d).map_err(|e| Ne::new(QU, e.message));
        tdig_id(id: u32) -> R<B3> => Ok(tdig_fresh(&k, id, &mut ExportDeclDigestCtx::new(), 0, false).map_err(|e| Ne::new(QU, e.message))?.0);
    }
    fn bo<T>(
        self,
        n: u32,
        f: impl FnOnce(&'a Deo) -> O<T>,
        g: impl FnOnce(&'a Dag) -> O<T>,
    ) -> O<T> {
        match self {
            Self::Full(d) => g(d),
            Self::Delta(cp, ov) => f(ov).or_else(|| cp.2.contains(&n).then(|| g(&cp.7)).flatten()),
        }
    }
}
impl EV for Kes<'_> {
    im! {
        k;
        lv(id: u64) -> O<El> => k.di(id).map_or_else(|| k.bd().get_level(id), |(o, i)| o.2.get(i).copied());
        ex(id: u64) -> O<&Ex> => k.ge(id);
        dc(n: u32) -> O<&Ed> => k.gd(n);
        sb(n: u32) -> O<&[u32]> => k.bo(n, |o| o.6.get(&n).map(V::as_slice), |b| b.inductive_siblings(n));
        nm(n: u32, e: &str) -> B => k.dname(n).map_or_else(|| k.bd().nm(n, e), |s| s == e);
        lk(d: &str) -> O<u32> => match k.delta() { None => k.bd().lk(d), Some((c, o)) => c.lk_disp(d).or_else(|| o.1.get(d).copied()) };
        dp(n: u32) -> String => k.dname(n).map_or_else(|| k.bd().dp(n), ToString::to_string);
        ed(id: u64) -> O<B3> => (k.delta().is_none() || dce::cic_env_id_is_base(id)).then(|| k.bd().expr_merkle_digest(id).ok()).flatten();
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
            dcl::cic_cmp_delta_names_ops::<V<_>, _>(&Ops, &sa, &sb).cmp(&0)
        }
    }
}
impl<'a> CoreCicEnvBridge<'a, H, String, V<LN>, M<LN, L>, V<CN>, V3, V<u8>> for Ew<Kes<'a>> {
    im! {
        w;
        cb_is_delta_mode() -> B => w.0.delta().is_some();
        cb_is_delta_decl(nm: u32) -> B => w.0.delta().is_some_and(|(_, o)| o.4.contains_key(&nm));
        cb_pin_nest(nm: u32) -> B => w.0.pin_nest(nm);
        cb_lps(nm: u32) -> &'a [u32] => w.0.gd(nm).map_or(&[], lp);
        cb_ind_slices(nm: u32) -> (&'a [u32], &'a [u32]) => w.0.gd(nm).and_then(|d| d.detail.as_ind()).map_or((&[], &[]), |i| (i.1, i.2));
        cb_rec_all(nm: u32) -> &'a [u32] => w.0.gd(nm).and_then(|d| d.detail.as_rec()).map_or(&[], |r| r.0);
        cb_raw_expr(eid: u64) -> O<cw::CicRawExprView> => w.0.ge(eid).map(|e| dce::cic_env_raw_expr_view_core(e.as_ref()));
        cb_raw_us(eid: u64) -> &'a [u64] => match w.0.ge(eid) { Some(Ex::Const { name: _, us }) => us, _ => &[] };
        cb_raw_lit(eid: u64) -> &'a [u8] => match w.0.ge(eid) { Some(Ex::Lit(Elit::NatVal(s) | Elit::StrVal(s))) => s.as_bytes(), _ => &[] };
        cb_tdig_id(nm: u32) -> O<B3> => w.0.tdig_id(nm).ok();
        cb_rec_sibling_name(inm: u32) -> O<u32> => w.0.lk(&(w.0.dp(inm) + dce::DAG_CIC_ENV_REC_SUFFIX));
        cb_base_lm_get(eid: u64) -> O<L> => w.0.cp().and_then(|b| b.10.get(&eid).copied());
        cb_base_em_get(eid: u64) -> O<E> => w.0.cp().and_then(|b| b.11.get(&eid).copied());
        cb_base_cc_get(slot: U, e: E) -> O<E> => w.0.cp().and_then(|b| b.12.get(slot)?.get(&e).copied());
        cb_base_hdr() -> O<(&'a B3, [B; 2], [B; 8])> => w.0.cp().map(|c| (&c.0, c.13, c.14));
        cb_base_lv() -> O<&'a FLA> => w.0.cp().map(|c| &c.8);
        cb_base_ex() -> O<&'a FEA> => w.0.cp().map(|c| &c.9);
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
impl<'a, T: Uo> Deref for KC<'a, T> {
    type Target = CoreKc<'a, T>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl<'a, T: Uo> DerefMut for KC<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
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
        let r = cic_check_decl_body(self, d.name).map_err(|e| {
            Ne::new(
                cic_map_exec_err_code_for_mode(e, is_d),
                self.dp(d.name) + ":",
            )
        });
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
        intern_raw_expr(raw: u64, d: U) -> RC<E> => { let md = c.0.s.limits.max_depth.saturating_add(2); cw::cic_kc_ie(c, raw, d, md) };
        rwo_abs_1(e: E, fid: u32, d: U) -> RC<E> => c.rwo_m(e, false, &[], fid, d);
        dc_push(e: E) -> CicArgSpan => cw::cic_kc_dc_push(c, e);
        validate_lps_and_intern(nm: u32, rhs_opt: O<u64>) -> RC<E> => CicBdl::validate_lps(&Ops, c, nm, rhs_opt);
        finalize_icr(req: CicIcrFinish) -> RC<Vs> => cw::cic_kc_finalize_icr(c, req);
        finalize_axiom(nm: u32) -> RC<Vs> => { let anm = c.dp(nm); cw::cic_kc_finalize_axiom(c, nm, anm.as_bytes()) };
        dq_op(t: E, s: E, rec: O<B>) -> B => {
            let (has, dlen) = (c.0.dq_contains(t, s), c.0.dq_len);
            let (p0, p1, hit, ins) = cw::cic_kc_dq_step(c, t, s, rec, has, dlen);
            c.0.dq_record_result(p0, p1, hit, ins)
        };
        unfold_guard_obs(nm: u32, ctx: Uc, ln: U) -> RC<O<u64>> => {
            let (v, n) = cw::cic_kc_unfold_guard(c, nm, ln, T::IS_NOOP)?;
            if n { c.0.notify_unfold(nm, ctx); }
            Ok(v)
        };
        rwo_inst(e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> => match sp {
            Some((s, n)) => { let sl = c.0.copy_ab_span(s, n); c.rwo_m(e, true, &sl, 0, d) }
            None => c.rwo_m(e, true, &[sv], 0, d),
        };
        mentions_ind_block(e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> => {
            let (tgts, ba) = c.0.prepare_mentions_block(inm, mode, ex_c)?;
            let g = c.0.g;
            dcl::cic_kc_mentions_ind_ops::<_, H, String, _, _, V<(E, U)>, S3>(&Ops, c, &g, &tgts, ba, e, d)
        };
    }
}
pub(super) fn push_dd(det: &DD, ds: &mut V3, es: &mut V6) {
    dce::cic_env_push_dd_view_ops(&Ops, det.as_core(), &RrView(det), ds, es);
}
struct SccF<S_, H_>(S_, H_);
impl<S_: Fn(u32) -> B, H_: Fn(u32) -> B> dce::CoreSccFilter for SccF<S_, H_> {
    fn scc_skip(&self, d: u32) -> B {
        (self.0)(d)
    }
    fn scc_has_local(&self, d: u32) -> B {
        (self.1)(d)
    }
}
pub(super) fn scc_deps<X: EV + ?Sized>(
    env: &X,
    rep: u32,
    rep_of: &M<u32, u32>,
    bm: &M<u32, V3>,
    skip: impl Fn(u32) -> B,
    has_l: impl Fn(u32) -> B,
    all_ind: B,
) -> R<V3> {
    Ok(CicBdl::scc_deps(
        &Ops,
        &Ew(env),
        &SccF(skip, has_l),
        rep,
        rep_of,
        bm,
        all_ind,
    )?)
}
struct TopoH<F>(F);
impl<F: FnMut(u32) -> R<V3>> dce::CoreTopoDepsHost<V3, Ne> for TopoH<F> {
    fn topo_deps(&mut self, r: u32) -> R<V3> {
        (self.0)(r)
    }
    fn map_exec_err(&self, e: Cce) -> Ne {
        e.into()
    }
}
pub(super) fn topo_dfs<F: FnMut(u32) -> R<V3>>(
    roots: &[u32],
    rep_of: &M<u32, u32>,
    bm: &M<u32, V3>,
    max_d: U,
    cdeps: F,
) -> R<V<V3>> {
    CicBdl::topo_dfs(&Ops, roots, rep_of, bm, max_d, &mut TopoH(cdeps))
}
pub(super) fn push_unique(v: &mut V3, x: u32) {
    dce::cic_env_push_unique_u32(&Ops, v, x);
}
pub(super) fn scc_kind_rank(k: O<Ek>) -> u8 {
    dce::cic_env_scc_rank(k)
}
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V3>> {
    Ok(CicBdl::topo_multi(
        &Ops,
        &Ew(dag),
        dag.decl_order(),
        roots,
        l.max_decls,
    )?)
}
pub fn check_export_dag_kernel(dag: &Dag, r: &str, l: &Kl) -> R<Nkr> {
    check_export_dag_kernel_with_mode(dag, r, l, Em::Standard)
}
pub fn check_export_dag_kernel_with_mode(dag: &Dag, r: &str, l: &Kl, m: Em) -> R<Nkr> {
    check_export_dag_kernel_with_observer(dag, r, l, m, &mut NoOp)
}
pub fn check_export_dag_kernel_with_observer<T: Uo>(
    dag: &Dag,
    root: &str,
    l: &Kl,
    m: Em,
    o: &mut T,
) -> R<Nkr> {
    vlim(l)?;
    let rn = dag.lk(root).k(QU)?;
    let topo = topo_multi(dag, &[rn], l)?;
    let mut ch = KC::new(Kes::Full(dag), *l, m, o, None, 0);
    let (di, dh) = (ch.0.dq_inserts, ch.0.dq_hits);
    let (_ew, dqw): (VerifiedCicEnvStateWitness, VerifiedCicDefEqCoreWitness) =
        dcl::cic_run_full_kernel_with_witness(&Ops, &mut ch, &topo, *l, di, dh).map_err(
            |(nm, e)| Ne::new(cic_map_exec_err_code_for_mode(e, false), ch.dp(nm) + ":"),
        )?;
    Ok(Nkr::from_verified_witness(
        Ops,
        &dqw,
        root.into(),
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
        lk_disp(d: &str) -> O<u32> => if d.is_empty() { Some(0) } else { b.7.lk(d).or_else(|| b.6.get(d).copied()) };
    }
}
sealed_record! {
    pub struct BinaryDeltaKernelReport(
        0 copy base_closure_blake3: B3, 1 copy delta_payload_blake3: B3, 2 raw target_root: O<String>,
        3 copy base_decl_count: U, 4 copy delta_checked_decls: U, 5 copy delta_checked_theorems: U,
        6 copy delta_checked_defs: U, 7 ref axioms_used: V<String> => [String],
        8 raw target_axioms_used: O<V<String>>, 9 copy meaning_closure_blake3: O<B3>,
        10 copy steps_used: u64, 11 copy delta_expr_nodes_allocated: U,
        12 copy total_expr_nodes_in_env: U, 13 copy delta_wire_bytes: U,
    )
}
impl Bdr {
    im!(b; pub target_axioms_used() -> O<&[String]> => b.8.as_deref(); pub target_root() -> O<&str> => b.2.as_deref());
}
pub(super) fn dlim(l: Kl) -> DriverLimits {
    l.to_driver_limits()
}
fn vlim(l: &Kl) -> R {
    check_arena_alloc_capacity(0, 0, l.max_expr_nodes).k(E_KERNEL_ALLOC_EXCEEDED)?;
    Ok(cic_validate_kernel_limits(*l)?)
}
fn ax_bit(nm: &str) -> O<u8> {
    cic_ax_bit_from_name(nm.as_bytes())
}
pub fn checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> R<Bcp> {
    checkpoint_base_env_with_mode(n, r, m, l, Em::Standard)
}
pub fn checkpoint_base_env_with_mode(n: &[u8], r: Bcr<'_>, m: U, l: &Kl, em: Em) -> R<Bcp> {
    checkpoint_base_dag_with_mode(Dag::parse_ndjson(n, m)?, r, l, em)
}
pub fn checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> R<Bcp> {
    checkpoint_base_dag_with_mode(d, r, l, Em::Standard)
}
struct BaseChk<'a, 'b>(&'a mut KC<'b, NoOp>, &'b Dag);
impl dce::CoreBaseCheckHost<Ne> for BaseChk<'_, '_> {
    fn bc_check_decl(&mut self, nm: u32) -> R<u8> {
        Ok(self
            .0
            .cdecl_ctx(self.1.get_decl(nm).k(QU)?)?
            .permitted_axiom_bit)
    }
    fn bc_map_exec_err(&self, e: Cce) -> Ne {
        e.into()
    }
}
pub fn checkpoint_base_dag_with_mode(bd: Dag, roots: Bcr<'_>, l: &Kl, mode: Em) -> R<Bcp> {
    vlim(l)?;
    let rids: V3 = match roots {
        Bcr::AllDeclsInDag => bd.decl_order().to_vec(),
        Bcr::ReachableFrom(rs) => rs.iter().map(|&r| bd.lk(r).k(QU)).collect::<R<_>>()?,
    };
    cic_checkpoint_require_nonempty_roots(rids.len())?;
    let topo = topo_multi(&bd, &rids, l)?;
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
        let all_ids: V6 = ch.0.lm.keys().chain(ch.0.emp.keys()).copied().collect();
        let cl_b3 = compute_base_closure_blake3(&bd, &bn)?;
        let (di, dh) = (ch.0.dq_inserts, ch.0.dq_hits);
        let (bp, op, _ew, dqw) = dcl::cic_finalize_base_checkpoint_with_witness::<_, _, S3, V6>(
            &Ops,
            &mut ch,
            &vids,
            &all_ids,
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
        )?;
        let (lv, ex, lm, em, cc) = ch.0.into_frozen_parts();
        (lv, ex, lm, em, cc, bp, op, cl_b3, dqw)
    };
    CicBdl::propagate_base_sccs(&Ops, &Ew(&bd), &topo, &vids, &mut bam)?;
    let (sids, am) = (vids.iter().copied().collect(), dqw.permitted_axiom_mask());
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
    ($($m:ident $(<$g:ident: $b:path>)? ($($a:ident : $t:ty),* $(; $($q:ident : $qt:ty),*)?) -> $r:ty $(=> $f:ident)?);+ $(;)?) => {
        impl crate::ports::NoStdLeanKernel {
            $(pub fn $m$(<$g: $b>)?(&self, $($a: $t,)* $($($q: $qt),*)?) -> R<$r> {
                fwd_k!(@t $m $($f)?)($($a,)* self.eval_mode() $(, $($q),*)?)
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
