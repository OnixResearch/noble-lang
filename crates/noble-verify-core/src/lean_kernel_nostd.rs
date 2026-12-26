#![forbid(unsafe_code)]
use crate::{binary_delta_export::*, option_b_dag::*, recipe::*};
use core::cmp::Ordering as Ord;
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core as cw;
pub use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{
    BaseCheckpointRoots, VerifiedCicWhnfStepWitness,
};
pub use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::*;
pub use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::*;
use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core as dce;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness;
use noble_pcc_elf_core::{
    lean_kernel_arena_core::*,
    lean_kernel_ind_core::{driver::*, *},
    lean_kernel_level_core::{LeanKernelLevelError as KLE, LevelNode as LN},
    lean_kernel_whnf_core::{CoreReducibilityHint as Crh, WhnfCoreError as WCE, *},
};
const QU: &str = E_KERNEL_UNKNOWN_CONST;
const QI: &str = E_KERNEL_INVALID_IND;
const QY: &str = E_KERNEL_CYCLIC_DECL;
pub type DeltaUnfoldEvent = cw::CoreDeltaUnfoldEvent<String>;
pub type DeltaVerifyPolicy = cw::CoreDeltaVerifyPolicy<String, OptionBNoStdExprAst>;
sealed_record! {
    pub struct NoStdKernelReport(
        0 ref target_root: String => str, 1 copy checked_decls: U, 2 copy checked_theorems: U,
        3 copy checked_defs: U, 4 ref axioms_used: V<String> => [String], 5 copy steps_used: u64,
        6 copy expr_nodes_allocated: U,
    )
}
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
struct LA<'b>(O<&'b FLA>, V<LN>, M<LN, L>, U);
impl<'b> LA<'b> {
    fn new(base: O<&'b FLA>, max: U) -> Self {
        let (ns, it) = dce::cic_env_la_new_core(&Ops, base.is_some());
        Self(base, ns, it, max)
    }
    fn base_slice(&self) -> &[LN] {
        self.0.map_or(&[], |b| b.nodes.as_slice())
    }
    fn alloc(&mut self, nd: LN) -> RC<L> {
        if self.0.is_none_or(|b| !b.intern.contains_key(&nd)) && !self.2.contains_key(&nd) {
            check_arena_alloc_capacity(self.base_slice().len(), self.1.len(), self.3)
                .map_err(|_| Cce::AllocExceeded)?;
        }
        dce::cic_env_la_alloc_core_ops(&Ops, self.0, &mut self.1, &mut self.2, self.3, nd)
    }
}
struct EA<'b>(O<&'b FEA>, V<CN>, V3, V3, V<u8>, U);
impl<'b> EA<'b> {
    fn new(base: O<&'b FEA>, max: U) -> Self {
        let (ns, hc, us, bs) = dce::cic_env_ea_new_core(&Ops, base.is_some());
        Self(base, ns, hc, us, bs, max)
    }
    im! {
        a;
        base_nodes() -> &[CN] => a.0.map_or(&[], |b| b.nodes.as_slice());
        base_len() -> U => a.base_nodes().len();
        node(id: E) -> CN => dce::cic_env_ea_node_core(a.base_nodes(), &a.1, id);
        meta(id: E) -> ExprMeta => a.node(id).meta;
        lit(id: E) -> &[u8] => cic_get_layered_lit_bytes(a.base_nodes(), &a.1, a.0.map_or(&[], |b| &b.bytes), &a.4, id);
    }
    fn alloc(&mut self, nd: CN, us: &[u32], lit: &[u8]) -> RC<E> {
        dce::cic_env_ea_alloc_core_ops(
            &Ops,
            self.0,
            &mut self.1,
            &mut self.2,
            &mut self.3,
            &mut self.4,
            self.5,
            nd,
            us,
            lit,
        )
    }
}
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
        let (nt, nd, p) = cic_observer_step(
            self.0.events_inner().len(),
            self.0.max_events(),
            self.0.total_unfolds(),
            self.0.dropped_events(),
        );
        self.0.set_counts(nt, nd);
        if p {
            self.0.events_mut().push(DeltaUnfoldEvent {
                decl_name: dn.into(),
                context,
            });
        }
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
    let sh = guard_delta_unfold(is_def, has_val, lps, us)?;
    if sh && !T::IS_NOOP {
        o.on_delta_unfold(dn, ctx);
    }
    Ok(sh)
}
define_coded_error!(NoStdKernelError, k);
impl_from_err!(Ne; OptionBNoStdError, BinaryDeltaError);
macro_rules! fke {
    ($($t:ty => $e:ident : $b:expr),+ $(,)?) => { $(impl From<$t> for Ne { fn from($e: $t) -> Self { Self::ke($b) } })+ };
}
fke!(KLE => e: cic_map_level_err_code(e), Cce => e: e.error_code(), CicDeltaCheckError => e: e.error_code());
fn split_dsegs(s: &str) -> V<(u8, &str, u64)> {
    s.split('.')
        .filter(|_| !s.is_empty())
        .map(|g| {
            let (k, v) = cic_classify_delta_name_segment(g.as_bytes());
            (k, if k == 2 { "" } else { g }, v)
        })
        .collect()
}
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
            seg_hash(&split_dsegs(d), h);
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
            seg_cmp(&split_dsegs(&self.dp(a)), &split_dsegs(&self.dp(b)))
        }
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
struct KC<'a, O_: Uo = NoOp> {
    g: Kes<'a>,
    s: KS,
    st: u64,
    obs: O_,
    lv: LA<'a>,
    ex: EA<'a>,
    lm: M<u64, L>,
    emp: M<u64, E>,
    lc: V<CicLocalDecl>,
    cc: Caches,
    dc: Caches,
    dq: S<(E, E)>,
    ab: V<E>,
    ib: V<(u32, E, E)>,
    lb: V<L>,
}
fn lk_ec<X: Copy>(b: O<&M<u64, X>>, d: &M<u64, X>, id: u64) -> O<X> {
    dce::cic_env_id_is_base(id)
        .then(|| b.and_then(|m| m.get(&id).copied()))
        .flatten()
        .or_else(|| d.get(&id).copied())
}
impl<'a, T: Uo> KC<'a, T> {
    fn new(g: Kes<'a>, l: Kl, em: Em, obs: T, cp: O<&'a Bcp>, ov: U) -> Self {
        Self {
            g,
            s: cw::cic_ks_from_base(
                l,
                em,
                cp.map(|c| (&c.0, c.13, c.14)),
                ov,
                CIC_BUILTIN_NAMES.map(|s| g.lk(s)),
            ),
            st: 0,
            obs,
            lv: LA::new(cp.map(|c| &c.8), l.max_expr_nodes),
            ex: EA::new(cp.map(|c| &c.9), l.max_expr_nodes),
            lm: M::new(),
            emp: M::new(),
            lc: V::with_capacity(64),
            cc: Default::default(),
            dc: Default::default(),
            dq: S::new(),
            ab: V::with_capacity(64),
            ib: V::with_capacity(64),
            lb: V::with_capacity(32),
        }
    }
    im! {
        c;
        dp(n: u32) -> String => c.g.dp(n);
        isd(n: u32) -> B => c.g.delta().is_some_and(|(_, o)| o.4.contains_key(&n));
    }
    fn il(&mut self, eid: u64, alw: O<&[u32]>, d: U) -> RC<L> {
        let md = self.s.limits.max_depth;
        cic_intern_level(self, eid, alw, d, md)
    }
    fn rwo_m(&mut self, e: E, is_i: B, s: &[E], fv: u32, d: U) -> RC<E> {
        let md = self.s.limits.max_depth.saturating_add(2);
        let (r, _w): (E, VerifiedCicWhnfStepWitness) =
            cw::cic_kc_rwo(self, e, is_i, s, fv, 0, d, md, &mut Wk(M::new()))?;
        Ok(r)
    }
    fn cdecl_ctx(&mut self, d: &Ed) -> R<Vs> {
        let is_d = self.g.delta().is_some();
        let r = cic_check_decl_body(self, d.name).map_err(|e| {
            Ne::new(
                cic_map_exec_err_code_for_mode(e, is_d),
                self.dp(d.name) + ":",
            )
        });
        self.st = self.s.steps;
        r
    }
}
impl<T: Uo> dce::CicEnvCacheHost for KC<'_, T> {
    im! {
        c;
        cc_state() -> &KS => &c.s;
        cc_expr_meta(e: E) -> ExprMeta => c.ex.meta(e);
        cc_closed_get(i: U, e: E) -> O<E> => c.cc[i].get(&e).copied();
        cc_base_closed_get(i: U, e: E) -> O<E> => c.g.cp().and_then(|b| b.12[i].get(&e).copied());
        cc_decl_get(i: U, e: E) -> O<E> => c.dc[i].get(&e).copied();
        cc_decl_lens() -> [U; 3] => [c.dc[0].len(), c.dc[1].len(), c.dc[2].len()];
    }
    im!(mut c; cc_put_slot(cl: B, i: U, k: E, v: E) => { (if cl { &mut c.cc[i] } else { &mut c.dc[i] }).insert(k, v); });
}
struct Wk<A>(A);
impl cw::CicRwoMemo for Wk<M<(E, u32), E>> {
    im!(m; rwo_get(e: E, o: u32) -> O<E> => m.0.get(&(e, o)).copied(); rwo_len() -> U => m.0.len());
    im!(mut m; rwo_put(e: E, o: u32, v: E) => { m.0.insert((e, o), v); });
}
impl cw::CicU64Work for Wk<(V6, S6)> {
    im!(mut w; u64_pop() -> O<u64> => w.0.0.pop(); u64_push(x: u64) => w.0.0.push(x); u64_visit(x: u64) -> B => w.0.1.insert(x));
}
impl cw::CicMntWork for Wk<(V<(E, U)>, S<E>)> {
    im!(mut w; mnt_pop() -> O<(E, U)> => w.0.0.pop(); mnt_push(e: E, d: U) => w.0.0.push((e, d)); mnt_visit(e: E) -> B => w.0.1.insert(e));
}
impl cw::CicMntHit for Wk<(&S3, O<&[u32]>, Kes<'_>)> {
    im! {
        t;
        mnt_const_hit(nm: u32) -> B => {
            t.0.0.contains(&nm) || t.0.1.is_some_and(|ba| {
                t.0.2.gd(nm).and_then(|d| d.detail.as_rec()).is_some_and(|(ra, _, _)| ra.iter().any(|r| ba.contains(r)))
            })
        };
        mnt_proj_hit(tn: u32) -> B => t.0.0.contains(&tn);
    }
}
impl cw::CicU32Set for Wk<&S3> {
    im!(s; has_u32(x: u32) -> B => s.0.contains(&x));
}
impl<'a, T: Uo> cw::CicKcAux<'a> for KC<'a, T> {
    im! {
        c;
        kc_lps(nm: u32) -> &'a [u32] => c.g.gd(nm).map_or(&[], lp);
        kc_ind_s(nm: u32) -> (&'a [u32], &'a [u32]) => c.g.gd(nm).and_then(|d| d.detail.as_ind()).map_or((&[], &[]), |i| (i.1, i.2));
        kc_ie_get(eid: u64) -> O<E> => lk_ec(c.g.cp().map(|b| &b.11), &c.emp, eid);
        kc_raw_expr(eid: u64) -> O<cw::CicRawExprView> => c.g.ge(eid).map(|e| dce::cic_env_raw_expr_view_core(e.as_ref()));
        kc_raw_us(eid: u64) -> &'a [u64] => match c.g.ge(eid) { Some(Ex::Const { name: _, us }) => us, _ => &[] };
        kc_raw_lit(eid: u64) -> &'a [u8] => match c.g.ge(eid) { Some(Ex::Lit(Elit::NatVal(s) | Elit::StrVal(s))) => s.as_bytes(), _ => &[] };
    }
    im! {
        mut c;
        kc_ie_put(eid: u64, kid: E) => { c.emp.insert(eid, kid); };
        kc_il(eid: u64, alw: O<&[u32]>, d: U) -> RC<L> => c.il(eid, alw, d);
        kc_ab_rev(start: U) => cw::cic_reverse_u32_slice(&mut c.ab[start..]);
        kc_sync() => { c.st = c.s.steps; };
    }
}
macro_rules! mk_view {
    ($c:expr) => {
        Cav {
            lv_b: $c.lv.base_slice(),
            lv_d: &$c.lv.1,
            ex_b: $c.ex.base_nodes(),
            ex_d: &$c.ex.1,
            us_b: $c.ex.0.map_or(&[], |b| &b.us),
            us_d: &$c.ex.3,
            bt_b: $c.ex.0.map_or(&[], |b| &b.bytes),
            bt_d: &$c.ex.4,
            lc: &$c.lc,
            ab: &$c.ab,
            ib: &$c.ib,
            lb: &$c.lb,
            max_nodes: $c.lv.3,
        }
    };
}
impl<T: Uo> Ckh for KC<'_, T> {
    im! {
        c;
        st() -> &KS => &c.s;
        view() -> Cav<'_> => mk_view!(c);
        cache_get(e: E, k: Mk, cl_only: B) -> O<E> => dce::cic_env_cache_get_core(c, e, k, cl_only);
        decl_lps(nm: u32) -> &[u32] => cw::CicKcAux::kc_lps(c, nm);
        ind_slices(nm: u32) -> (&[u32], &[u32]) => cw::CicKcAux::kc_ind_s(c, nm);
        rec_all(nm: u32) -> &[u32] => c.g.gd(nm).and_then(|d| d.detail.as_rec()).map_or(&[], |r| r.0);
        lookup_name_str(s: &str) -> O<u32> => c.g.lk(s);
        name_is_str(nm: u32, s: &str) -> B => c.g.nm(nm, s);
        decl_digest_opt(nm: u32) -> O<B3> => c.g.tdig_id(nm).ok();
        rec_sibling_rec_name(inm: u32) -> O<u32> => c.g.lk(&(c.dp(inm) + dce::DAG_CIC_ENV_REC_SUFFIX));
        raw_level(eid: u64) -> O<Crl> => c.g.lv(eid).map(dce::cic_env_map_raw_level);
        prep_ctor_admit(cnm: u32, inm: u32) -> RC<(U, B)> => cw::cic_kc_prep_ctor(c, cnm, inm);
        prep_rec_admit(rnm: u32, tnm: u32, tm: u64, ipr: B, idnz: B, sub: B, c0: O<u64>) -> RC<B> => cw::cic_kc_prep_rec(c, rnm, tnm, tm, ipr, idnz, sub, c0);
        decl_head(nm: u32) -> O<CicDeclHead> => dce::cic_env_decl_head_core(&Ew(&c.g), nm, c.isd(nm));
        ind_info(nm: u32) -> O<CicIndInfo> => dce::cic_env_ind_info_core(&Ew(&c.g), nm, c.isd(nm), c.g.pin_nest(nm));
        ctor_info(nm: u32) -> O<CicCtorInfo> => dce::cic_env_ctor_info_core(&Ew(&c.g), nm, c.isd(nm), c.g.pin_nest(nm));
        rec_info(nm: u32) -> O<CicRecInfo> => {
            let a0 = c.g.gd(nm).and_then(|d| d.detail.as_rec()).map_or(0, |r| dce::cic_env_rec_head(r.0).0);
            dce::cic_env_rec_info_core(&Ew(&c.g), nm, c.isd(nm), c.g.pin_nest(nm), c.g.pin_nest(a0))
        };
        rec_rule_at(nm: u32, idx: U) -> O<CicRecRuleInfo> => dce::cic_env_rec_rule_at_core(&Ew(&c.g), nm, idx);
        unfold_hint(h: E) -> O<Crh> => {
            let n = c.ex.node(h);
            dce::cic_env_unfold_hint_lookup_ops(&Ew(&c.g), n.tag, n.a)
        };
        rec_target_idx(rnm: u32) -> O<U> => dce::cic_env_rec_target_idx_core(&Ops, &Ew(&c.g), rnm);
        check_ind_pre(nm: u32) -> RC => cw::cic_kc_check_ind_pre(c, nm);
    }
    im! {
        mut c;
        split_mut() -> (&mut KS, Cav<'_>) => (&mut c.s, mk_view!(c));
        lv_intern(nd: LN) -> RC<L> => c.lv.alloc(nd);
        lm_op(eid: u64, set: O<L>) -> O<L> => match set {
            None => lk_ec(c.g.cp().map(|b| &b.10), &c.lm, eid),
            Some(k) => c.lm.insert(eid, k),
        };
        ex_alloc(nd: CN, us: &[u32], lit: &[u8]) -> RC<E> => c.ex.alloc(nd, us, lit);
        ex_alloc_const_span(nm: u32, s: U, n: U) -> RC<E> => {
            let us = c.lb[s..s + n].to_vec();
            c.ex.alloc(CN::const_ref(nm, 0, n as u32), &us, &[])
        };
        alloc_nat_u128(v: u128) -> RC<E> => { let s = v.to_string(); c.ex.alloc(CN::nat_ref(0, 0), &[], s.as_bytes()) };
        local_push(ld: CicLocalDecl) => c.lc.push(ld);
        arg_push(v: E) => c.ab.push(v);
        ib_push(fid: u32, fv: E, dom: E) => c.ib.push((fid, fv, dom));
        lv_push(v: L) => c.lb.push(v);
        buf_trunc(w: Chb, n: U) => match w {
            Chb::Locals => c.lc.truncate(n), Chb::Args => c.ab.truncate(n),
            Chb::Binders => c.ib.truncate(n), Chb::Levels => c.lb.truncate(n),
        };
        clear_decl_caches() => { for m in &mut c.dc { m.clear(); } c.dq.clear(); };
        intern_raw_expr(raw: u64, d: U) -> RC<E> => { let md = c.s.limits.max_depth.saturating_add(2); cw::cic_kc_ie(c, raw, d, md) };
        rwo_abs_1(e: E, fid: u32, d: U) -> RC<E> => c.rwo_m(e, false, &[], fid, d);
        dc_push(e: E) -> CicArgSpan => cw::cic_kc_dc_push(c, e);
        validate_lps_and_intern(nm: u32, rhs_opt: O<u64>) -> RC<E> => {
            cw::cic_kc_validate_lps_and_intern(
                c, nm, rhs_opt, &mut Wk((vec![], S::new())), &mut Wk((vec![], S::new())),
            )
        };
        finalize_icr(req: CicIcrFinish) -> RC<Vs> => cw::cic_kc_finalize_icr(c, req);
        finalize_axiom(nm: u32) -> RC<Vs> => { let anm = c.dp(nm); cw::cic_kc_finalize_axiom(c, nm, anm.as_bytes()) };
        dq_op(t: E, s: E, rec: O<B>) -> B => {
            let (p0, p1, hit, ins) = cw::cic_kc_dq_step(c, t, s, rec, c.dq.contains(&cic_deq_pair_key(t, s)), c.dq.len());
            if ins { c.dq.insert((p0, p1)); }
            hit
        };
        unfold_guard_obs(nm: u32, ctx: Uc, ln: U) -> RC<O<u64>> => {
            let (v, n) = cw::cic_kc_unfold_guard(c, nm, ln, T::IS_NOOP)?;
            if n { let dn = c.dp(nm); c.obs.on_delta_unfold(&dn, ctx); }
            Ok(v)
        };
        expand_nat_lit_node(e: E, pin: B) -> RC<O<O<E>>> => {
            let mut bs = c.ex.lit(e).to_vec();
            Ok(match c.s.nlit_step(&mut bs, pin)? {
                None => None, Some(None) => Some(None),
                Some(Some((st, en))) => Some(Some(c.ex.alloc(CN::nat_ref(0, 0), &[], &bs[st..en])?)),
            })
        };
        cache_put(k: E, v: E, kind: Mk) => dce::cic_env_cache_put_core(c, k, v, kind);
        rwo_inst(e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> => match sp {
            Some((s, n)) => { let sl = c.ab[s..s + n].to_vec(); c.rwo_m(e, true, &sl, 0, d) }
            None => c.rwo_m(e, true, &[sv], 0, d),
        };
    }
    fn mentions_ind_block(&mut self, e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> {
        let (_, all, _, _) = self
            .g
            .gd(inm)
            .and_then(|x| x.detail.as_ind())
            .ok_or(Cce::InvalidInd)?;
        let (tgts, has_sib) =
            dce::cic_env_mentions_collect_core(&Ops, &Ew(&self.g), all, mode, ex_c);
        let g = self.g;
        cw::cic_kc_mnt(
            self,
            &mut Wk((vec![(e, d)], S::new())),
            &Wk((&tgts, has_sib.then_some(all), g)),
        )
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
    Ok(dce::cic_env_scc_deps_core_ops::<
        H,
        String,
        _,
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
    dce::cic_env_topo_dfs_core_ops::<_, _, _, M<u32, u8>, V3, V<V3>, V<(u32, V3, U)>, _, _>(
        &Ops,
        roots,
        rep_of,
        bm,
        max_d,
        &mut TopoH(cdeps),
        10_000_000,
    )
}
pub(super) fn push_unique(v: &mut V3, x: u32) {
    dce::cic_env_push_unique_u32(&Ops, v, x);
}
pub(super) fn scc_kind_rank(k: O<Ek>) -> u8 {
    dce::cic_env_scc_rank(k)
}
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V3>> {
    let (rep, bm): (M<u32, u32>, M<u32, V3>) =
        dce::cic_env_build_ind_scc_maps_core(&Ops, &Ew(dag), dag.decl_order(), roots)?;
    topo_dfs(roots, &rep, &bm, l.max_decls, |r| {
        scc_deps(
            dag,
            r,
            &rep,
            &bm,
            |_| false,
            |d| dag.get_decl(d).is_some(),
            false,
        )
    })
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
    let sccs = topo.len();
    let ids: V3 = topo.into_iter().flatten().collect();
    let mut ch = KC::new(Kes::Full(dag), *l, m, o, None, 0);
    let ww = cw::cic_kc_run_export_decls(&mut ch, &ids, *l)
        .map_err(|(nm, e)| Ne::new(cic_map_exec_err_code_for_mode(e, false), ch.dp(nm) + ":"))?;
    let ew: VerifiedCicEnvStateWitness = dce::cic_env_verify_kernel_run(&ww, sccs, *l)?;
    Ok(Nkr(
        root.into(),
        ew.checked_decls(),
        ew.checked_theorems(),
        ew.checked_defs(),
        ax_mask(ew.permitted_axiom_mask()),
        ew.steps_used(),
        ew.expr_nodes_allocated(),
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
    let (lv, ex, lm, em, cc, bp, op, ww) = {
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
        let all_ids: V6 = ch.lm.keys().chain(ch.emp.keys()).copied().collect();
        let (bp, op, ww) = cw::cic_kc_probe_base_and_finish(
            &mut ch,
            &Wk(&vids),
            &all_ids,
            vids.len(),
            ct,
            cd,
            bmask,
            *l,
        )?;
        (
            FLA {
                nodes: ch.lv.1,
                intern: ch.lv.2,
            },
            FEA {
                nodes: ch.ex.1,
                hc: ch.ex.2,
                us: ch.ex.3,
                bytes: ch.ex.4,
            },
            ch.lm,
            ch.emp,
            ch.cc,
            bp,
            op,
            ww,
        )
    };
    dce::cic_env_propagate_base_sccs_core_ops::<H, String, _, _, _, V3, V6, S6, S3, V<U>, V<u8>, _>(
        &Ops,
        &Ew(&bd),
        &topo,
        &vids,
        &mut bam,
    )?;
    let cl_b3 = compute_base_closure_blake3(&bd, &bn)?;
    let ew: VerifiedCicEnvStateWitness =
        dce::cic_env_verify_base_checkpoint_witness(&ww, bn.len(), topo.len(), *l, &cl_b3)?;
    let sids = vids.iter().copied().collect();
    let am = ew.permitted_axiom_mask();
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
        ew.checked_theorems(),
        ew.checked_defs(),
        ew.steps_used(),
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
