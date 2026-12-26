#![forbid(unsafe_code)]
use crate::{binary_delta_export::*, option_b_dag::*, recipe::*};
use core::{cmp::Ordering as Ord, iter::once};
pub use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::*,
    lean_kernel_arena_core::{HASHCONS_EMPTY_SLOT as H_EMP, HASHCONS_MIN_TABLE_CAP as H_MIN, *},
    lean_kernel_ind_core::{
        driver::{DriverCoreError as DCE, DriverLimits as DL, *},
        *,
    },
    lean_kernel_level_core::{LeanKernelLevelError as KLE, LevelNode as LN, *},
    lean_kernel_whnf_core::{CoreReducibilityHint as Crh, WhnfCoreError as WCE, *},
};
macro_rules! rf {
    ($c:expr) => {
        if !($c) {
            return Ok(false);
        }
    };
}
macro_rules! on {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return Ok(None),
        }
    };
}
macro_rules! ca {
    ($($a:ident = $v:ident),* $(,)?) => { $(const $a: &str = $v;)* };
}
ca!(
    QU = E_KERNEL_UNKNOWN_CONST,
    QY = E_KERNEL_CYCLIC_DECL,
    QX = E_KERNEL_FORBIDDEN_AXIOM,
    QV = E_KERNEL_UNIVERSE_ARITY_MISMATCH,
    QT = E_KERNEL_TYPE_MISMATCH,
    QN = E_KERNEL_THEOREM_NOT_PROP,
    QS = E_KERNEL_NOT_A_TYPE,
    QJ = E_KERNEL_INVALID_PROJ,
    QZ = E_KERNEL_INVALID_NAT_LIT,
    QQ = E_KERNEL_INVALID_QUOT,
    QI = E_KERNEL_INVALID_IND,
    QC = E_KERNEL_INVALID_CTOR,
    QR = E_KERNEL_INVALID_REC,
    QB = E_KERNEL_UNBOUND_BVAR,
    QD = E_KERNEL_DEPTH_EXCEEDED,
    QA = E_KERNEL_ALLOC_EXCEEDED,
    QM = E_KERNEL_DECL_LIMIT_EXCEEDED,
);
const D_NBIT: u32 = CIC_DELTA_NAME_BIT;
const D_IBIT: u64 = CIC_DELTA_ID_BIT;
use {
    BaseCheckpointRoots as Bcr, BaseEnvCheckpoint as Bcp, BinaryDeltaKernelReport as Bdr,
    CicAeqVmStep as AeqSt, CicDefEqPairFull as Dpf, CicDeqStepOutcome as Dso,
    CicEnatAction as EnAct, CicExecCoreError as Cce, CicExprNodeCore as CN, CicExprTag as CT,
    CicIlvStep as IlvSt, CicKernelState as KS, CicLevelVm as LVm, CicLevelVmStep as LVs,
    CicLevelVmVal as LVv, CicLocalDecl as LD, CicMntNodeAction as MntAct, CicQuotAllocPlan as Qap,
    CicRwoStep as RwoSt, CicWcAction as WcAct, CicWcaPlan as WcaP, DeltaEnvOverlay as Deo,
    DeltaUnfoldContext as Uc, DeltaVerifyPolicy as Dvp, ExprMeta as EM, KernelCheckLimits as Kl,
    KernelEnvSource as Kes, KernelEvalMode as Em, MemoCacheKind as Mk, NoOpUnfoldObserver as NoOp,
    NoStdKernelError as Ne, NoStdKernelReport as Nkr, OffsetRewrite as Or, UnfoldObserver as Uo,
    VerifiedDeclSummary as Vs,
};
type R<T = ()> = Result<T, Ne>;
type L = u32;
type E = u32;
type VE = V<E>;
type IB = (u32, E, E);
type Caches = [M<E, E>; 3];
fn lp(d: &Ed) -> &[u32] {
    &d.level_params
}
fn hv(d: &Ed) -> B {
    d.value_expr.is_some()
}
pub_structs! {
    pub struct DeltaUnfoldEvent { decl_name: String, context: Uc }
    pub struct DeltaVerifyPolicy {
        target_root: O<String>,
        expected_statement: O<OptionBNoStdExprAst>,
        max_wire_bytes: U,
        limits: Kl,
    }
}
der_c! {
    pub enum BaseCheckpointRoots<'a> { AllDeclsInDag, ReachableFrom(&'a [&'a str]) }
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
sealed_record! {
    pub struct RecordingUnfoldObserver(
        0 ref events: V<DeltaUnfoldEvent> => [DeltaUnfoldEvent],
        1 copy max_events: U,
        2 copy total_unfolds: u64,
        3 copy dropped_events: u64,
    )
}
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: U) -> Self {
        Self(vec![], max_events, 0, 0)
    }
    im!(s; pub unfolded_decl_names() -> S<String> => s.0.iter().map(|e| e.decl_name.clone()).collect());
}
impl Uo for RecordingUnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, dn: &str, context: Uc) {
        let (nt, nd, push) = cic_observer_step(self.0.len(), self.1, self.2, self.3);
        (self.2, self.3) = (nt, nd);
        if push {
            self.0.push(DeltaUnfoldEvent {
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
fn kf<T>(c: &'static str) -> R<T> {
    Err(Ne::ke(c))
}
fn tu(v: u64, c: &'static str) -> R<U> {
    to_u(v, c)
}
sealed_record! {
    pub struct NoStdKernelReport(
        0 ref target_root: String => str,
        1 copy checked_decls: U,
        2 copy checked_theorems: U,
        3 copy checked_defs: U,
        4 ref axioms_used: V<String> => [String],
        5 copy steps_used: u64,
        6 copy expr_nodes_allocated: U,
    )
}
impl_from_err!(Ne; OptionBNoStdError, BinaryDeltaError);
impl From<KLE> for Ne {
    fn from(err: KLE) -> Self {
        Self::ke(cic_map_level_err_code(err))
    }
}
impl From<Cce> for Ne {
    fn from(err: Cce) -> Self {
        Self::ke(err.error_code())
    }
}
struct FLA(V<LN>, M<LN, L>);
struct LA<'b>(O<&'b FLA>, V<LN>, M<LN, L>, U);
impl<'b> LA<'b> {
    fn new(b: O<&'b FLA>, m: U) -> Self {
        let z = level_node_zero();
        let (n, i) = if b.is_some() {
            (vec![], M::new())
        } else {
            (vec![z], M::from([(z, 0)]))
        };
        Self(b, n, i, m)
    }
    im! {
        l;
        bs() -> &[LN] => l.0.map_or(&[], |b| &b.0);
        nz(id: L, d: U) -> B => cic_level_is_nonzero(l.bs(), &l.1, id, d);
    }
    fn al(&mut self, nd: LN) -> R<L> {
        if let Some(&id) = self
            .0
            .and_then(|b| b.1.get(&nd))
            .or_else(|| self.2.get(&nd))
        {
            return Ok(id);
        }
        let id = check_arena_alloc_capacity(self.bs().len(), self.1.len(), self.3).k(QA)?;
        self.1.push(nd);
        self.2.insert(nd, id);
        Ok(id)
    }
    im! {
        mut l;
        run(vm: LVm, ps: &[u32], args: &[L]) -> R<LVv> => {
            let mut vm = vm;
            loop {
                match vm.step(l.bs(), &l.1, ps, args)? {
                    LVs::NeedIntern(nd) => { let id = l.al(nd)?; vm.supply(id)?; }
                    LVs::Done(v) => return Ok(v),
                }
            }
        };
        rl(vm: LVm, ps: &[u32], args: &[L]) -> R<L> => match l.run(vm, ps, args)? { LVv::Level(v) => Ok(v), _ => kf(QD) };
        rb(vm: LVm) -> R<B> => match l.run(vm, &[], &[])? { LVv::Bool(v) => Ok(v), _ => kf(QD) };
        sc(a: L) -> R<L> => l.al(level_node_succ(a));
        ss(a: L) -> R<L> => {
            let nx = cic_verify_sort_typing(a, l.bs().len(), l.1.len(), l.3)?;
            let su = l.sc(a)?;
            cic_verify_sort_succ_post(a, su, l.1.len(), nx)?;
            Ok(su)
        };
        pm(p: u32) -> R<L> => l.al(level_node_param(p));
        max(a: L, b: L) -> R<L> => l.rl(LVm::new_max(a, b), &[], &[]);
        imax(a: L, b: L) -> R<L> => l.rl(LVm::new_imax(a, b), &[], &[]);
        inst(id: L, ps: &[u32], args: &[L]) -> R<L> => l.rl(LVm::new_inst(id, 0), ps, args);
        leq(a: L, b: L) -> R<B> => l.rb(LVm::new_leq(a, b, 0, 0));
        eq(a: L, b: L) -> R<B> => l.rb(LVm::new_eq(a, b));
        z(a: L) -> R<B> => match cic_level_zero_fast(l.bs(), &l.1, a)? {
            Some(v) => Ok(v),
            None => l.eq(a, 0),
        };
        pi_im(s: &KS, u: L, v: L) -> R<L> => {
            let im = l.imax(u, v)?;
            let (dp, cp, rp) = (l.z(u)?, l.z(v)?, l.z(im)?);
            let rm = l.leq(v, im)? && (!l.nz(v, 0) || l.leq(u, im)?);
            s.chk_pi(true, true, dp, cp, rp, rm)?;
            Ok(im)
        };
    }
}
struct FEA(V<CN>, V3, V<u32>, V<u8>);
struct EA<'b>(O<&'b FEA>, V<CN>, V3, V<u32>, V<u8>, U);
impl<'b> EA<'b> {
    fn new(b: O<&'b FEA>, m: U) -> Self {
        Self(
            b,
            V::with_capacity(if b.is_some() { 128 } else { 256 }),
            vec![H_EMP; H_MIN],
            vec![],
            vec![],
            m,
        )
    }
    im! {
        e;
        bs() -> &[CN] => e.0.map_or(&[], |b| &b.0);
        bb() -> &[u8] => e.0.map_or(&[], |b| &b.3);
        blv() -> &[u32] => e.0.map_or(&[], |b| &b.2);
        base_len() -> U => e.bs().len();
        sl(id: E) -> ArenaSlotLocation => cic_resolve_layered_slot(e.base_len(), e.1.len(), id);
        nd(id: E) -> CN => match e.sl(id) { ArenaSlotLocation::Base(i) => e.bs()[i], ArenaSlotLocation::Delta(i) => e.1[i] };
        mt(id: E) -> EM => e.nd(id).meta;
        lit(id: E) -> &[u8] => cic_get_layered_lit_bytes(e.bs(), &e.1, e.bb(), &e.4, id);
        us(id: E) -> &[u32] => match e.sl(id) {
            ArenaSlotLocation::Base(i) => cic_node_us(e.bs()[i], e.blv()),
            ArenaSlotLocation::Delta(i) => cic_node_us(e.1[i], &e.3),
        };
        len() -> U => { let (bl, nl) = (e.base_len(), e.1.len()); check_checkpoint_base_le_total(bl, nl).unwrap_or_else(|_| bl.saturating_add(nl)) };
    }
    fn al(&mut self, nd: CN, us: &[u32], lit: &[u8]) -> R<E> {
        let (h, bl, max) = (cic_hash_expr_core(nd, us, lit), self.base_len(), self.5);
        if let Some(b) = self.0 {
            if let Some(x) = cic_hashcons_lookup(&b.1, &b.0, &b.2, &b.3, 0, nd, us, lit, h)? {
                return Ok(x);
            }
        }
        if let Some(x) =
            cic_hashcons_lookup(&self.2, &self.1, &self.3, &self.4, bl, nd, us, lit, h)?
        {
            return Ok(x);
        }
        let nd = cic_set_node_pool_offsets(nd, self.3.len(), us.len(), self.4.len(), lit.len())?;
        let (id, li, full) = cic_alloc_expr_core(nd, self.bs(), &self.1, max)?;
        if let Some(nc) = cic_compute_hashcons_grow_cap(self.1.len(), self.2.len(), max)? {
            let mut nxt = vec![H_EMP; nc];
            cic_rehash_arena_table(&mut nxt, &self.1, &self.3, &self.4)?;
            self.2 = nxt;
        }
        let sl = cic_find_empty_hashcons_slot(&self.2, h)?;
        if nd.tag == CT::Const {
            self.3.extend_from_slice(us);
        } else if matches!(nd.tag, CT::Nat | CT::Str) {
            self.4.extend_from_slice(lit);
        }
        self.1.push(full);
        self.2[sl] = li;
        Ok(id)
    }
}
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
        deps(r: u64, d: &mut S3) -> R => cdeps_k(&k, [r], false, d);
        tdig_id(id: u32) -> R<B3> => Ok(
            tdig_fresh(&k, id, &mut ExportDeclDigestCtx::new(), 0, false)
                .map_err(|e| Ne::new(QU, e.message))?
                .0,
        );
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
        ed(id: u64) -> O<B3> => (k.delta().is_none() || (id & D_IBIT) == 0).then(|| k.bd().expr_merkle_digest(id).ok()).flatten();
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
        } else if self.delta().is_none() || ((a | b) & D_NBIT) == 0 {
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
    lc: V<LD>,
    cc: Caches,
    dc: Caches,
    dq: S<(E, E)>,
}
#[derive(Clone, Copy)]
enum OffsetRewrite<'s> {
    I(&'s [E]),
    A(u32),
}
#[derive(Clone, Copy)]
struct IR<'a>(&'a Ed, u64, u64, &'a [u32], &'a [u32], B, B, u64);
struct CR<'a>(&'a Ed, u32, u64, u64, u64);
fn reco(d: &Ed) -> O<(&[u32], u64, u64, u64, u64, &[Rr], B)> {
    match d.detail {
        DD::Rec {
            ref all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            ref rules,
            k,
        } => Some((
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        )),
        _ => None,
    }
}
fn lk_ec<X: Copy>(b: O<&M<u64, X>>, d: &M<u64, X>, id: u64) -> O<X> {
    ((id & D_IBIT) == 0)
        .then(|| b.and_then(|m| m.get(&id).copied()))
        .flatten()
        .or_else(|| d.get(&id).copied())
}
fn is_st(i: &IR<'_>) -> B {
    is_valid_struct_proj_target(i.5, i.2, i.4.len(), i.3.len(), i.7)
}
macro_rules! kme {
    ($c:ident; $($f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $(fn $f(&mut self $(, $a: $t)*) -> kme!(@r $($r)?) { let $c = self; $b })+
    };
    (@r $r:ty) => { $r };
    (@r) => { R<E> };
}
macro_rules! de {
    ($c:expr, $e:expr) => {{
        let r = $e;
        $c.de(r)?
    }};
}
impl<'a, T: Uo> KC<'a, T> {
    fn new(g: Kes<'a>, l: Kl, em: Em, obs: T, cp: O<&'a Bcp>, ov: U) -> Self {
        Self {
            g,
            s: KS::new(
                l,
                em,
                cp.map(|c| &c.0),
                ov,
                CIC_BUILTIN_NAMES.map(|s| g.lk(s)),
                cp.map_or([None; 2], |c| c.13.map(|v| v.then_some(true))),
                cp.map_or([None; 8], |c| c.14.map(|v| v.then_some(true))),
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
        }
    }
    im! {
        c;
        nd(id: E) -> CN => c.ex.nd(id);
        us(id: E) -> V<L> => c.ex.us(id).to_vec();
        lit(id: E) -> &[u8] => c.ex.lit(id);
        cnst(id: E) -> O<(u32, V<L>)> => cic_extract_const_name(c.nd(id)).map(|a| (a, c.us(id)));
        dp(n: u32) -> String => c.g.dp(n);
        dc(e: E) -> (E, VE) => {
            let (mut e, mut a) = (e, vec![]);
            loop { let n = c.nd(e); if n.tag != CT::App { break; } a.push(n.b); e = n.a; }
            a.reverse();
            (e, a)
        };
        indo(n: u32) -> O<IR<'a>> => {
            let d = c.g.gd(n)?;
            match d.detail {
                DD::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested } => {
                    Some(IR(d, num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested))
                }
                _ => None,
            }
        };
        ctoro(n: u32) -> O<CR<'a>> => { let d = c.g.gd(n)?; let (i, ci, np, nf) = d.detail.as_ctor()?; Some(CR(d, i, ci, np, nf)) };
        ind(n: u32, k: &'static str) -> R<IR<'a>> => c.indo(n).k(k);
        axc() -> &'static str => if c.g.delta().is_some() { E_DELTA_FORBIDDEN_AXIOM } else { QX };
        isd(n: u32) -> B => c.g.delta().is_some_and(|(_, o)| o.4.contains_key(&n));
        pnest(n: u32, nn: u64) -> B => nn != 0 && c.g.pin_nest(n);
        pdig(dot: &str) -> O<B3> => c.g.lk(dot).and_then(|id| c.g.tdig_id(id).ok());
        uhint(h: E) -> O<Crh> => {
            let n = c.nd(h);
            let DD::Def { hints } = (n.tag == CT::Const).then(|| c.g.gd(n.a)).flatten()?.detail else { return None };
            Some(cic_hint_to_core(hints))
        };
        cbs(sib: u32, excl: O<&S3>, out: &mut S3) => {
            if let Some(s) = c.indo(sib) { out.extend(s.4); }
            if let Some(ms) = c.g.sb(sib) { out.extend(ms.iter().copied().filter(|m| excl.is_none_or(|x| !x.contains(m)))); }
        };
        lcm(e: E, k: Mk) -> O<E> => {
            if !c.s.fast() { return None; }
            let (m, ix) = (c.ex.mt(e), cic_memo_kind_idx(k));
            [(Some(&c.cc[ix]), c.s.epoch, false), (c.g.cp().map(|b| &b.12[ix]), c.s.base_epoch, true)]
                .into_iter()
                .find_map(|(mp, ep, ab)| mp.and_then(|t| t.get(&e).copied()).filter(|_| c.s.memo_ok(e, k, ep, m, ab)))
        };
        ldc(e: E, i: U) -> O<E> => (c.s.fast() && c.ex.mt(e).loose_bvar_range == 0).then(|| c.dc[i].get(&e).copied()).flatten();
    }
    kme! {
        c;
        an(n: CN) => c.ex.al(n, &[], &[]);
        ap(f: E, a: E) => c.an(CN::app(f, a));
        aps(f: E, a: &[E]) => a.iter().try_fold(f, |o, &x| c.ap(o, x));
        ap1(f: E, a: &[E], l: E) => { let r = c.aps(f, a)?; c.ap(r, l) };
        cn(n: u32, us: &[L]) => c.ex.al(CN::const_ref(n, 0, us.len() as u32), us, &[]);
        cna(n: u32, us: &[L], a: &[E]) => { let k = c.cn(n, us)?; c.aps(k, a) };
        cna2(n: u32, us: &[L], a: &[E], b: &[E]) => { let k = c.cna(n, us, a)?; c.aps(k, b) };
        cueq(a: E, b: E) -> R<B> => { let (u1, u2) = (c.us(a), c.us(b)); c.lleq(&u1, &u2) };
        sr(l: L) => c.an(CN::sort(l));
        pj(tn: u32, i: u64, s: E) => c.an(CN::proj(tn, i, s));
        nat(s: &[u8]) => c.ex.al(CN::nat_ref(0, 0), &[], s);
        i1(e: E, v: E) => c.rwo(e, Or::I(&[v]), 0, 0, &mut M::new());
        a1(e: E, f: u32, d: U) => c.rwo(e, Or::A(f), 0, d, &mut M::new());
        pl(ty: E) -> R<(u32, E)> => c.ploc(ty, None);
        ie0(id: u64) => c.ie(id, 0);
        wh0(e: E) => c.wh(e, 0);
        es0(e: E) -> R<L> => c.esort(e, 0);
        m0(e: E, t: &S3) -> R<B> => c.mnt(e, t, None, 0);
        dq0(a: E, b: E) -> R<B> => c.deq(a, b, 0);
        alps(lps: &[u32]) -> R<V<L>> => lps.iter().map(|&lp| c.lv.pm(lp)).collect();
        wa(e: E, d: U) -> R<(E, VE)> => { let w = c.wh(e, d)?; Ok(c.dc(w)) };
        iw(e: E, ch: B, d: U) => { let t = c.inf(e, ch, d)?; c.wh(t, d) };
        esort(ty: E, d: U) -> R<L> => c.iws(ty, true, d)?.k(QS);
        lleq(a: &[L], b: &[L]) -> R<B> => c.zeq(a, b, |c, x, y| c.lv.eq(x, y));
        adeq(a: &[E], b: &[E], d: U) -> R<B> => c.zeq(a, b, |c, x, y| c.deq(x, y, d));
        lmlps(us: &[L], lps: &[u32]) -> R<B> => { let e = c.alps(lps)?; c.lleq(us, &e) };
        cppf(sp: B, fty: E, d: U) -> R => { let ip = !sp || c.iprop(fty, d)?; Ok(c.s.proj_pf(sp, ip)?) };
        rd(d: &Ed, p: DeclCheckPayload<'_>) -> R<Vs> => Ok(de!(c, c.s.rd(c.lv.bs(), &c.lv.1, d.name, lp(d).len(), p)));
        ploc(ty: E, val: O<E>) -> R<(u32, E)> => {
            let id = c.s.alloc_fvar()?;
            c.lc.push(LD { id, ty, val });
            Ok((id, c.an(CN::fvar(id))?))
        };
        opi(cur: E, k: &'static str, d: U) -> R<(E, E)> => { let w = c.wh(cur, d)?; cic_extract_pi(c.nd(w)).k(k) };
        arr(rd: &'a Ed, rhs: u64, us: &[L], sl: [&[E]; 3], d: U) => {
            let r = c.ie(rhs, d)?;
            let r = c.ilv(r, lp(rd), us, d)?;
            sl.into_iter().try_fold(r, |o, xs| c.aps(o, xs))
        };
        iws(ty: E, ch: B, d: U) -> R<O<L>> => { let w = c.iw(ty, ch, d + 1)?; Ok(cic_extract_sort(c.nd(w))) };
        iprop(ty: E, d: U) -> R<B> => match c.iws(ty, false, d)? { Some(u) => c.lv.z(u), None => Ok(false) };
        iba(ty: E, val: O<E>, body: E, ch: B, nd: U) => c.wop(ty, val, body, |c, fid, _, op| {
            let bt = c.inf(op, ch, nd)?;
            c.a1(bt, fid, nd)
        });
        mkb(bs: &[IB], body: E, lam: B) => bs.iter().rev().try_fold(body, |b, &(fid, _, dom)| {
            let abs = c.a1(b, fid, 0)?;
            c.an(if lam { CN::lam(dom, abs) } else { CN::pi(dom, abs) })
        });
        cpt(cur: E, ps: &[IB], cs: B, k: &'static str) => ps.iter().try_fold(cur, |cur, &(_, pfv, pdom)| {
            let (dom, body) = c.opi(cur, k, 0)?;
            if cs { c.es0(dom)?; }
            ck!(c.dq0(dom, pdom)?, k);
            c.i1(body, pfv)
        });
        ppis(cur: E, a: &[E], k: &'static str, d: U) => a.iter().try_fold(cur, |cur, &x| {
            let (_, body) = c.opi(cur, k, d)?;
            c.i1(body, x)
        });
        pb(ty: E, bs: &mut V<IB>, fvs: &mut VE) => { let (fid, fv) = c.pl(ty)?; bs.push((fid, fv, ty)); fvs.push(fv); Ok(fv) };
        orcf(cnm: u32, pf: &[E]) -> R<(V<IB>, VE, E)> => {
            let ct = c.ctoro(cnm).k(QR)?;
            let cc = c.ie0(ct.0.type_expr)?;
            let cc = c.ppis(cc, pf, QR, 0)?;
            c.opis(cc, tu(ct.4, QR)?, false, QR)
        };
        pirr(t: E, s: E, d: U) -> R<O<B>> => {
            if c.nd(t).is_sort_or_pi() || c.nd(s).is_sort_or_pi() { return Ok(None); }
            let tt = c.inf(t, false, d + 1)?;
            let u = on!(c.iws(tt, false, d)?);
            match de!(c, c.s.deq_pirr(d, c.lv.bs(), &c.lv.1, t, s, u)) {
                Dso::Decided(v) => Ok(Some(v)),
                Dso::CheckProofIrrelTypes => { let st = c.inf(s, false, d + 1)?; Ok(Some(c.deq(tt, st, d + 1)?)) }
                _ => Ok(None),
            }
        };
        deq(t: E, s: E, d: U) -> R<B> => {
            let p = cic_deq_pair_key(t, s);
            if c.s.fast() && c.dq.contains(&p) { return Ok(true); }
            let eq = c.dequ(t, s, d)?;
            if c.s.deq_c(eq, c.dq.len(), c.ex.mt(t), c.ex.mt(s)) { c.dq.insert(p); }
            Ok(eq)
        };
        opis(cur: E, n: U, es: B, k: &'static str) -> R<(V<IB>, VE, E)> => {
            let (mut cur, mut bs, mut fvs) = (cur, V::with_capacity(n), V::with_capacity(n));
            for _ in 0..n {
                let (dom, body) = c.opi(cur, k, 0)?;
                if es { c.es0(dom)?; }
                let fv = c.pb(dom, &mut bs, &mut fvs)?;
                cur = c.i1(body, fv)?;
            }
            Ok((bs, fvs, cur))
        };
        osort(cur: E, ni: U, es: B, k: &'static str) -> R<L> => c.svd(|ch| {
            let (_, _, t) = ch.opis(cur, ni, es, k)?;
            let w = ch.wh0(t)?;
            cic_extract_sort(ch.nd(w)).k(k)
        });
        oipl(ind: IR<'_>, k: &'static str) -> R<(V<IB>, VE, L)> => {
            let (np, ni) = (tu(ind.1, k)?, tu(ind.2, k)?);
            ck!(c.s.opi_d(np, ni), k);
            let rt = c.ie0(ind.0.type_expr)?;
            let (ps, pfvs, cur) = c.opis(rt, np, true, k)?;
            Ok((ps, pfvs, c.osort(cur, ni, true, k)?))
        };
        rqc(nm: &str, ek: Qk, u: L) => {
            let q = c.g.lk(nm).k(QQ)?;
            ck!(c.g.gd(q).is_some_and(|qd| matches!(qd.detail, DD::Quot { quot_kind } if quot_kind == ek)), QQ);
            c.cn(q, &[u])
        };
        enat(e: E, d: U) -> R<O<u128>> => {
            let w = c.wh(e, d + 1)?;
            match c.s.enat_st(c.ex.bs(), &c.ex.1, c.ex.bb(), &c.ex.4, w) {
                EnAct::Val(v) => Ok(Some(v)),
                EnAct::SuccArg(a) => Ok(c.enat(a, d + 1)?.and_then(|v| v.checked_add(1))),
                EnAct::NotNat => Ok(None),
            }
        };
        vlps(r: u64, alw: &S3) -> R => {
            let (mut st, mut vis) = (vec![r], S::new());
            while let Some(id) = st.pop() {
                if !vis.insert(id) { continue; }
                c.s.stp()?;
                let e = c.g.ge(id).k(QU)?;
                match e {
                    Ex::Sort(l) => { c.il(*l, Some(alw), 0)?; }
                    Ex::Const { name: _, us } => us.iter().try_for_each(|&u| c.il(u, Some(alw), 0).map(|_| ()))?,
                    Ex::Lit(Elit::NatVal(s)) if !is_canonical_decimal_nat_bytes(s.as_bytes()) => return kf(QZ),
                    _ => push_ekids(e, &mut st),
                }
            }
            Ok(())
        };
        isse(ind: IR<'a>) -> R<B> => {
            let c0 = ind.4.first().copied();
            let ct = c0.and_then(|id| c.ctoro(id));
            if let Some(v) = c.s.sub_fast(ind.3.len(), ind.7, ind.4.len(), ct.is_some(), ct.as_ref().map_or(0, |x| x.4)) {
                return Ok(v);
            }
            c.svd(|ch| {
                let (ip, pf, _) = ch.oipl(ind, QR)?;
                let Ok((fs, _, cur)) = ch.orcf(c0.k(QR)?, &pf) else { return Ok(false) };
                let (_, ra) = ch.wa(cur, 0)?;
                let ri = ra.get(ip.len()..).unwrap_or(&[]);
                for &(fid, _, ft) in &fs { rf!(ch.iprop(ft, 0)? || ri.iter().any(|&a| cic_is_fvar_id(ch.nd(a), fid))); }
                Ok(true)
            })
        };
        aeq(a: E, b: E, d: U) -> R<B> => {
            let mut vm = CicAeqVm::new(a, b, d);
            loop {
                match vm.step(&mut c.s, c.ex.bs(), &c.ex.1, c.ex.bb(), &c.ex.4)? {
                    AeqSt::Done(v) => return Ok(v),
                    AeqSt::CheckSort(x, y) => rf!(c.lv.eq(x, y)?),
                    AeqSt::CheckConst(x, y) => rf!(c.cueq(x, y)?),
                }
            }
        };
        mnt(r: E, tgts: &S3, iall: O<&[u32]>, depth: U) -> R<B> => {
            let (mut vis, mut wl) = (S::new(), vec![(r, depth)]);
            while let Some((e, d)) = wl.pop() {
                if !vis.insert(e) { continue; }
                match c.s.mnt_st(c.ex.bs(), &c.ex.1, e, d)? {
                    MntAct::CheckConst(nm) => {
                        if tgts.contains(&nm) || iall.is_some_and(|ba| {
                            c.g.gd(nm).and_then(|d| d.detail.as_rec()).is_some_and(|(ra, _, _)| ra.iter().any(|r| ba.contains(r)))
                        }) { return Ok(true); }
                    }
                    MntAct::CheckProj(tn, se) => { if tgts.contains(&tn) { return Ok(true); } wl.push((se, d + 1)); }
                    MntAct::PushKids(ks, kn) => { for &k in ks[..kn].iter().rev() { wl.push((k, d + 1)); } }
                }
            }
            Ok(false)
        };
        il(eid: u64, alw: O<&S3>, d: U) -> R<L> => {
            use El::*;
            c.s.sd(d)?;
            if alw.is_none() {
                if let Some(k) = lk_ec(c.g.cp().map(|b| &b.10), &c.lm, eid) { return Ok(k); }
            }
            let raw = c.g.lv(eid).k(QU)?;
            let kid = match raw {
                Zero => 0,
                Succ(a) => { let ka = c.il(a, alw, d + 1)?; c.lv.sc(ka)? }
                Max(a, b) | IMax(a, b) => {
                    let (ka, kb) = (c.il(a, alw, d + 1)?, c.il(b, alw, d + 1)?);
                    if matches!(raw, Max(_, _)) { c.lv.max(ka, kb)? } else { c.lv.imax(ka, kb)? }
                }
                Param(nm) => { ck!(alw.is_none_or(|a| a.contains(&nm)), E_KERNEL_UNBOUND_LEVEL_PARAM); c.lv.pm(nm)? }
            };
            if alw.is_none() { c.lm.insert(eid, kid); }
            Ok(kid)
        };
        ie(eid: u64, d: U) => {
            c.s.sd(d)?;
            if let Some(k) = lk_ec(c.g.cp().map(|b| &b.11), &c.emp, eid) { return Ok(k); }
            let expr = c.g.ge(eid).k(QU)?;
            let kid = if let Some((k, a, b)) = expr.bin() {
                let (x, y) = (c.ie(a, d + 1)?, c.ie(b, d + 1)?);
                c.an(match k { 0 => CN::app(x, y), 1 => CN::lam(x, y), _ => CN::pi(x, y) })?
            } else if let Some((ty, val, body)) = expr.as_let() {
                let (t, v, b) = (c.ie(ty, d + 1)?, c.ie(val, d + 1)?, c.ie(body, d + 1)?);
                c.an(CN::let_expr(t, v, b))?
            } else {
                match expr {
                    Ex::MData { inner } => c.ie(*inner, d + 1)?,
                    Ex::BVar(i) => c.an(CN::bvar(u32::try_from(*i).k(QB)?))?,
                    Ex::Sort(l) => { let kl = c.il(*l, None, d + 1)?; c.sr(kl)? }
                    Ex::Const { name, us } => { let kus = us.iter().map(|&u| c.il(u, None, d + 1)).collect::<R<V<_>>>()?; c.cn(*name, &kus)? }
                    Ex::Lit(Elit::NatVal(s)) => { ck!(is_canonical_decimal_nat_bytes(s.as_bytes()), QZ); c.nat(s.as_bytes())? }
                    Ex::Lit(Elit::StrVal(s)) => c.ex.al(CN::str_ref(0, 0), &[], s.as_bytes())?,
                    Ex::Proj { type_name: tn, idx, struct_expr: se } => { let ks = c.ie(*se, d + 1)?; c.pj(*tn, *idx, ks)? }
                    _ => unreachable!(),
                }
            };
            c.emp.insert(eid, kid);
            Ok(kid)
        };
        ilv(e: E, ps: &[u32], args: &[L], d: U) => match c.s.ilv_st(c.ex.bs(), &c.ex.1, e, ps.len(), args.len(), d)? {
            IlvSt::ReturnSelf => Ok(e),
            IlvSt::Sort(u) => { let nl = c.lv.inst(u, ps, args)?; if nl == u { Ok(e) } else { c.sr(nl) } }
            IlvSt::Const(nm) => {
                let us = c.us(e);
                let nus: V<L> = us.iter().map(|&u| c.lv.inst(u, ps, args)).collect::<R<_>>()?;
                if nus == us { Ok(e) } else { c.cn(nm, &nus) }
            }
            IlvSt::Kids { nd, ks, kn } => {
                let mut nk = ks;
                for i in 0..kn { nk[i] = c.ilv(ks[i], ps, args, d + 1)?; }
                if nk == ks { Ok(e) } else { c.an(cic_rebuild_expr_children(nd, nk)) }
            }
        };
        pbi(s: B) -> B => {
            if let Some(x) = c.s.bp[U::from(s)] { return x; }
            let Some(i) = c.s.ns[if s { 3 } else { 0 }].and_then(|id| c.indo(id)) else {
                c.s.bp[U::from(s)] = Some(false);
                return false;
            };
            let dig = c.pdig(if s { "String" } else { "Nat" });
            c.s.chk_pbi(s, true, lp(i.0).is_empty(), i.1, i.2, i.6, i.7, i.4.len(), i.5, dig.as_ref())
        };
        pno(oi: U) -> B => {
            if !c.pbi(false) { return false; }
            if let Some(x) = c.s.op[oi] { return x; }
            let dig = c.pdig(CIC_NAT_OP_NAMES[oi]);
            c.s.chk_pno(oi, dig.as_ref())
        };
        rnop(nm: u32, a: &[E], d: U) -> R<O<E>> => {
            use NatBuiltinOutcome::*;
            let oi = on!((a.len() == 2).then(|| CIC_NAT_OP_NAMES.iter().position(|&x| c.g.nm(nm, x))).flatten());
            if !c.pno(oi) { return Ok(None); }
            let (x, y) = (on!(c.enat(a[0], d + 1)?), on!(c.enat(a[1], d + 1)?));
            match c.s.nat_op(oi, x, y) {
                BoolVal(fl) => c.s.ns[if fl { 4 } else { 5 }].map(|n| c.cn(n, &[])).transpose(),
                NatVal(v) => Ok(Some(c.nat(v.to_string().as_bytes())?)),
                FallbackToCic => Ok(None),
            }
        };
        enlit(e: E) -> R<O<E>> => {
            if c.nd(e).tag != CT::Nat { return Ok(None); }
            let mut bs = c.lit(e).to_vec();
            let pin = c.pbi(false);
            match c.s.nlit_step(&mut bs, pin)? {
                None => Ok(None),
                Some(None) => c.s.ns[1].map(|z| c.cn(z, &[])).transpose(),
                Some(Some((st, en))) => {
                    let sc = on!(c.s.ns[2]);
                    let (se, pe) = (c.cn(sc, &[])?, c.nat(&bs[st..en])?);
                    Ok(Some(c.ap(se, pe)?))
                }
            }
        };
        esct(inm: u32, maj: E, d: U) -> R<O<E>> => {
            let ind = on!(c.indo(inm));
            let st = is_st(&ind);
            let ct = on!(st.then(|| c.ctoro(ind.4[0])).flatten());
            let mw = c.iw(maj, false, d + 1)?;
            let (mp, (th, ta)) = (c.iprop(mw, d)?, c.dc(mw));
            let (ti, tus) = on!(c.cnst(th));
            if !guard_struct_eta_expand(st, mp, ti == inm, ta.len(), ind.1) { return Ok(None); }
            let mut r = c.cna(ind.4[0], &tus, &ta)?;
            for i in 0..ct.4 { let p = c.pj(inm, i, maj)?; r = c.ap(r, p)?; }
            Ok(Some(r))
        };
        rrec(rd: &'a Ed, us: &[L], a: &[E], d: U) -> R<O<E>> => {
            let (all, np, ni, nm, nmin, rules, k) = on!(reco(rd));
            let l = on!(c.s.rprep(np, nm, nmin, ni, a.len(), lp(rd).len(), us.len())?);
            let mraw = a[l.major_idx];
            if c.s.k_elig(k, rules.len(), rules[0].nfields, all.len()) {
                let (r0, mw) = (&rules[0], c.iw(mraw, false, d + 1)?);
                if let Some((inm, ius)) = c.cnst(c.dc(mw).0) {
                    if c.s.k_head(inm, all[0], c.g.gd(r0.ctor).map(|cd| lp(cd).len()), ius.len()) {
                        let ca = c.cna(r0.ctor, &ius, &a[..np as U])?;
                        let ct = c.inf(ca, false, d + 1)?;
                        let eq = c.deq(ct, mw, d + 1)?;
                        if c.s.k_fire(k, eq) {
                            return Ok(Some(c.arr(rd, r0.rhs, us, [&a[..l.pm_end], &[], &a[l.tail_start..]], d + 1)?));
                        }
                    }
                }
            }
            let maj = c.wh(mraw, d + 1)?;
            let maj = c.enlit(maj)?.unwrap_or(maj);
            let (mut mh, mut ma) = c.dc(maj);
            let mhn = c.nd(mh);
            if c.s.r_eta(mhn, rules.iter().any(|r| r.ctor == mhn.a), all.len()) {
                if let Some(et) = c.esct(all[0], maj, d + 1)? { (mh, ma) = c.dc(et); }
            }
            let cnm = on!(cic_extract_const_name(c.nd(mh)));
            let rule = on!(rules.iter().find(|r| r.ctor == cnm));
            let (fs, fe) = on!(validate_iota_ctor_args(np, rule.nfields, ma.len()));
            Ok(Some(c.arr(rd, rule.rhs, us, [&a[..l.pm_end], &ma[fs..fe], &a[l.tail_start..]], d + 1)?))
        };
        rq(qk: Qk, a: &[E], d: U) -> R<O<E>> => {
            let l1 = on!(c.s.qstep(qk, a.len(), true, 3));
            let (mh, ma) = c.wa(a[l1.major_idx], d + 1)?;
            let mhn = c.nd(mh);
            let iqc = mhn.tag == CT::Const && c.g.gd(mhn.a).is_some_and(|d| matches!(d.detail, DD::Quot { quot_kind: Qk::Ctor }));
            let l2 = on!(c.s.qstep(qk, a.len(), iqc, ma.len()));
            let o = c.ap(a[l2.f_idx], ma[2])?;
            Ok(Some(c.aps(o, &a[l2.tail_start..])?))
        };
        wca(e: E, d: U) -> R<(E, B)> => {
            let (hd, a) = c.dc(e);
            let hw = c.wc(hd, d + 1)?;
            let ch = c.cnst(hw);
            let cd = ch.as_ref().and_then(|(n, _)| c.g.gd(*n));
            let dd = cd.map(|d| &d.detail);
            let pl = de!(c, c.s.plan_wca(
                d, c.ex.bs(), &c.ex.1, hw, hd, a.len(),
                dd.is_some_and(|d| d.as_rec().is_some()),
                matches!(dd, Some(DD::Quot { quot_kind: _ })),
                matches!(dd, Some(DD::Def { hints: _ })) && ch.as_ref().is_some_and(|(_, u)| u.is_empty()),
            ));
            let red = match (pl, ch, cd) {
                (WcaP::BetaBatch { body, applied }, _, _) => {
                    let i = c.rwo(body, Or::I(&a[..applied]), 0, d + 1, &mut M::new())?;
                    return Ok((c.aps(i, &a[applied..])?, true));
                }
                (WcaP::TryRec, Some((_, us)), Some(decl)) => c.rrec(decl, &us, &a, d + 1)?,
                (WcaP::TryQuot, _, Some(decl)) => match decl.detail { DD::Quot { quot_kind } => c.rq(quot_kind, &a, d + 1)?, _ => None },
                (WcaP::TryNatOp, Some((n, _)), _) => c.rnop(n, &a, d + 1)?,
                _ => None,
            };
            Ok(match red { Some(r) => (r, true), None => (if hw != hd { c.aps(hw, &a)? } else { e }, false) })
        };
        wc(orig: E, d: U) -> R<E> => {
            c.s.chkd(d)?;
            let mut e = orig;
            loop {
                match de!(c, c.s.wc_st(c.ex.bs(), &c.ex.1, &c.lc, e, d)) {
                    WcAct::Done(v) => return Ok(v),
                    WcAct::StepTo(v) => e = v,
                    WcAct::ReduceLet(b, v) => e = c.i1(b, v)?,
                    WcAct::NeedProj(tn, idx, se) => {
                        let (h, a) = c.wa(se, d + 1)?;
                        let hn = c.nd(h);
                        let rv = (hn.tag == CT::Const)
                            .then(|| c.ctoro(hn.a).and_then(|ct| guard_proj_reduction(ct.1, tn, idx, ct.3, ct.4, a.len())).map(|p| a[p]))
                            .flatten();
                        let ok = de!(c, c.s.wc_proj(d, rv.is_some()));
                        match rv.filter(|_| ok) { Some(v) => e = v, None => return Ok(e) }
                    }
                    WcAct::NeedApp(ae) => { let (nx, ct) = c.wca(ae, d)?; if !ct { return Ok(nx); } e = nx; }
                }
            }
        };
        udef(e: E, ctx: Uc, d: U) -> R<O<E>> => {
            let (h, a) = c.dc(e);
            let (nm, us) = on!(c.cnst(h));
            let decl = on!(c.g.gd(nm));
            let (id, hv_, el, au) = (decl.kind == Ek::Def, hv(decl), lp(decl).len(), us.len());
            let ok = if T::IS_NOOP {
                guard_delta_unfold(id, hv_, el, au)
            } else {
                let dn = c.dp(nm);
                guard_delta_unfold_observed(&mut c.obs, &dn, ctx, id, hv_, el, au)
            }
            .k(QV)?;
            let vid = on!(ok.then_some(decl.value_expr).flatten());
            let vk = c.ie(vid, d + 1)?;
            let vi = c.ilv(vk, lp(decl), &us, d + 1)?;
            Ok(Some(c.aps(vi, &a)?))
        };
        rmem(k: E, m: EM, v: E, kind: Mk) -> () => {
            if let Some((cl, sm, val)) = c.s.memo_ins(kind, m, v) {
                let cs = if cl { &mut c.cc } else { &mut c.dc };
                for i in 0..3 { if (sm & (1 << i)) != 0 && (cl || cs[i].len() < CIC_MAX_DECL_CACHE_LEN) { cs[i].insert(k, val); } }
            }
        };
        wh(orig: E, d: U) => {
            let nd = c.s.wh_budget(d)?;
            if let Some(x) = c.lcm(orig, Mk::ClosedWhnf).or_else(|| c.ldc(orig, 0)) { return Ok(x); }
            let mut e = c.wc(orig, nd)?;
            while let Some(u) = c.udef(e, Uc::Whnf, nd)? { e = c.wc(u, nd)?; }
            c.rmem(orig, c.ex.mt(orig), e, Mk::ClosedWhnf);
            Ok(e)
        };
        ilit(s: B, ns: O<&[u8]>) => {
            let nm = c.s.ns[if s { 3 } else { 0 }];
            let pr = nm.is_some_and(|n| c.g.gd(n).is_some());
            let pin = pr && c.pbi(s);
            c.s.chk_lit(ns, pr, pin)?;
            c.cn(nm.k(QU)?, &[])
        };
        iproj(tn: u32, idx: u64, se: E, ch: B, d: U) => {
            let stw = c.iw(se, ch, d + 1)?;
            let (hd, ta) = c.dc(stw);
            let (inm, ius) = c.cnst(hd).k(QJ)?;
            let ind = c.ind(inm, QJ)?;
            let ct = ind.4.first().and_then(|&x| c.ctoro(x)).k(QJ)?;
            c.s.chk_proj(inm == tn, ind.5, ind.2, ind.4.len(), ind.3.len(), ind.7, ta.len(), ind.1, idx, ct.4, ius.len(), lp(ct.0).len())?;
            let raw = c.ie(ct.0.type_expr, d + 1)?;
            let cur = c.ilv(raw, lp(ct.0), &ius, d + 1)?;
            let (mut cur, sp) = (c.ppis(cur, &ta, QJ, d + 1)?, c.iprop(stw, d + 1)?);
            for pi in 0..idx {
                let (pt, body) = c.opi(cur, QJ, d + 1)?;
                c.cppf(sp, pt, d + 1)?;
                let pp = c.pj(tn, pi, se)?;
                cur = c.i1(body, pp)?;
            }
            let (ft, _) = c.opi(cur, QJ, d + 1)?;
            c.cppf(sp, ft, d + 1)?;
            Ok(ft)
        };
        inf(e: E, ch: B, d: U) => {
            let (mk, m) = (if ch { Mk::CheckedType } else { Mk::InferredType }, c.ex.mt(e));
            let (lcm, ldc) = (c.lcm(e, mk), if ch { c.ldc(e, 1) } else { c.ldc(e, 2).or_else(|| c.ldc(e, 1)) });
            if let Some(id) = de!(c, c.s.inf_chk(d, lcm, ldc, e, ch, m)) { return Ok(id); }
            let n = c.nd(e);
            let res = match n.tag {
                CT::BVar => return kf(QB),
                CT::FVar => cic_lookup_local(&c.lc, n.a).k(QB)?.ty,
                CT::Sort => { let su = c.lv.ss(n.a)?; c.sr(su)? }
                CT::Nat => { let bs = c.lit(e).to_vec(); c.ilit(false, Some(&bs))? }
                CT::Str => c.ilit(true, None)?,
                CT::Const => {
                    let (dcl, us) = (c.g.gd(n.a).k(QU)?, c.us(e));
                    c.s.chk_ca(lp(dcl).len(), us.len())?;
                    let tk = c.ie(dcl.type_expr, d + 1)?;
                    c.ilv(tk, lp(dcl), &us, d + 1)?
                }
                CT::App => {
                    let fid = c.iw(n.a, ch, d + 1)?;
                    let (fa, fb) = cic_inf_extract_pi(c.nd(fid))?;
                    let aok = !ch || { let at = c.inf(n.b, true, d + 1)?; c.deq(at, fa, d + 1)? };
                    c.s.chk_app(ch, aok)?;
                    c.i1(fb, n.b)?
                }
                CT::Lam => {
                    if ch { c.esort(n.a, d + 1)?; }
                    let abs = c.iba(n.a, None, n.b, ch, d + 1)?;
                    c.an(CN::pi(n.a, abs))?
                }
                CT::Pi => {
                    let u = c.iws(n.a, ch, d)?;
                    let v = if u.is_some() { c.wop(n.a, None, n.b, |c, _, _, op| c.iws(op, ch, d))? } else { None };
                    let (Some(u), Some(v)) = (u, v) else {
                        c.s.chk_pi(u.is_some(), v.is_some(), false, false, false, false)?;
                        return kf(QS);
                    };
                    let im = c.lv.pi_im(&c.s, u, v)?;
                    c.sr(im)?
                }
                CT::Let => {
                    if ch {
                        c.esort(n.a, d + 1)?;
                        let vt = c.inf(n.b, true, d + 1)?;
                        let eq = c.deq(vt, n.a, d + 1)?;
                        c.s.chk_let(eq)?;
                    }
                    let abs = c.iba(n.a, Some(n.b), n.c, ch, d + 1)?;
                    c.i1(abs, n.b)?
                }
                CT::Proj => c.iproj(n.a, n.aux, n.b, ch, d)?,
            };
            c.rmem(e, m, res, mk);
            Ok(res)
        };
        etas(cs: E, os: E, d: U) -> R<B> => {
            let (h, a) = c.dc(cs);
            let Some(nm) = cic_extract_const_name(c.nd(h)) else { return Ok(false) };
            let Some((ct, ind)) = c.ctoro(nm).and_then(|x| c.indo(x.1).map(|i| (x, i))) else { return Ok(false) };
            let st = is_st(&ind);
            rf!(c.s.eta_eq(st, a.len(), ct.3, ct.4, true).is_some());
            let (t1, t2) = (c.inf(cs, false, d + 1)?, c.inf(os, false, d + 1)?);
            let eq = c.deq(t1, t2, d + 1)?;
            let Some(ps) = c.s.eta_eq(st, a.len(), ct.3, ct.4, eq) else { return Ok(false) };
            for i in 0..ct.4 { let p = c.pj(ct.1, i, os)?; rf!(c.deq(a[ps + i as U], p, d + 1)?); }
            Ok(true)
        };
        dequ(ti: E, si: E, d: U) -> R<B> => {
            use CicDefEqHeadAction as H;
            let nd = d + 1;
            if let Dso::Decided(v) = de!(c, c.s.deq_fast(d, c.lv.bs(), &c.lv.1, ti, si)) { return Ok(v); }
            let (mut t, mut s, mut red) = (ti, si, false);
            loop {
                if red && c.s.dfuel(d, t, s, 0, 0, false)? { return Ok(true); }
                if let Some(ir) = c.pirr(t, s, nd)? { return Ok(ir); }
                if !red { (t, s, red) = (c.wc(t, nd)?, c.wc(s, nd)?, true); continue; }
                match c.s.dpair(c.ex.bs(), &c.ex.1, c.ex.bb(), &c.ex.4, t, s) {
                    Dpf::Decided(v) => return Ok(v),
                    Dpf::CheckSortLevels(u1, u2) => return c.lv.eq(u1, u2),
                    Dpf::ExpandNatLeft => if let Some(ex) = c.enlit(t)? { t = ex; continue; },
                    Dpf::ExpandNatRight => if let Some(ex) = c.enlit(s)? { s = ex; continue; },
                    Dpf::CompareBinders { t1, b1, t2, b2 } => {
                        return Ok(c.deq(t1, t2, nd)? && c.wop(t1, None, b1, |c, _, fv, o1| { let o2 = c.i1(b2, fv)?; c.deq(o1, o2, nd) })?);
                    }
                    Dpf::FunEta { lam_is_left: ll, ty, body } => {
                        let (oth, ord) = (if ll { s } else { t }, |x, y| if ll { (x, y) } else { (y, x) });
                        let oid = c.iw(oth, false, nd)?;
                        let Some((oa, _)) = cic_extract_pi(c.nd(oid)) else { return Ok(false) };
                        let (d1, d2) = ord(ty, oa);
                        rf!(c.deq(d1, d2, nd)?);
                        return c.wop(ty, None, body, |c, _, fv, ob| { let (x, y) = ord(ob, c.ap(oth, fv)?); c.deq(x, y, nd) });
                    }
                    Dpf::LazyDelta => {}
                }
                let ((th, ta), (sh, sa), mut shd, mut eqa) = (c.dc(t), c.dc(s), false, false);
                let (lh, rh) = (c.uhint(th), c.uhint(sh));
                if c.s.dsame_c(lh.is_none(), ta.len(), sa.len(), c.nd(th), c.nd(sh)) {
                    shd = true;
                    eqa = c.cueq(th, sh)? && c.adeq(&ta, &sa, nd + 1)?;
                }
                match de!(c, c.s.deq_lazy(d, c.lv.bs(), &c.lv.1, shd, eqa, lh, rh)) {
                    Dso::Decided(v) => return Ok(v),
                    Dso::UnfoldLeft => if let Some(u) = c.udef(t, Uc::DefEqLeft, nd)? { t = c.wc(u, nd)?; continue; },
                    Dso::UnfoldRight => if let Some(u) = c.udef(s, Uc::DefEqRight, nd)? { s = c.wc(u, nd)?; continue; },
                    _ => {}
                }
                break;
            }
            let (tw, sw) = (c.wh(t, nd)?, c.wh(s, nd)?);
            if de!(c, c.s.deq_retry(d, c.lv.bs(), &c.lv.1, tw != t, sw != s)) { return c.deq(tw, sw, nd); }
            let ((th, ta), (sh, sa)) = (c.dc(t), c.dc(s));
            let heq = match c.s.dheads(ta.len(), sa.len(), c.nd(th), c.nd(sh)) {
                H::Decided(v) => v,
                H::CheckConstLevels => c.cueq(th, sh)?,
                H::CheckProjStruct(e1, e2) => c.deq(e1, e2, nd)?,
            };
            Ok((c.s.dfuel(d, t, s, ta.len(), sa.len(), heq)? && c.adeq(&ta, &sa, nd + 1)?) || c.etas(t, s, nd)? || c.etas(s, t, nd)?)
        };
        eqr(tk: E, ops: &[CicQuotOp], len: U, u: L, v: O<L>, qc: O<E>, qmc: O<E>, en: O<u32>) -> R => {
            let mut n = [0; CIC_MAX_QUOT_RECIPE_LEN];
            for i in 0..len {
                n[i] = match c.s.qop(ops[i], &n[..i], u, v, qc, qmc, en)? {
                    Qap::Reuse(x) => x,
                    Qap::Node(nd) => c.an(nd)?,
                    Qap::Const1(e, lv) => c.cn(e, &[lv])?,
                };
            }
            ck!(c.aeq(tk, n[len - 1], 0)?, QQ);
            Ok(())
        };
        cquot(d: &Ed, qk: Qk, tk: E) -> R => {
            c.s.chk_qhdr(qk, c.g.nm(d.name, qk.expected_name()), lp(d).len(), hv(d))?;
            c.es0(tk)?;
            let u = c.lv.pm(lp(d)[0])?;
            let qc = (qk != Qk::Type).then(|| c.rqc("Quot", Qk::Type, u)).transpose()?;
            let qmc = (qk == Qk::Ind).then(|| c.rqc("Quot.mk", Qk::Ctor, u)).transpose()?;
            let (mut vl, mut eq_nm) = (None, None);
            if qk == Qk::Lift {
                let en = c.g.lk("Eq").k(QQ)?;
                let eq = c.ind(en, QQ)?;
                let rnm = eq.4.first().copied().k(QQ)?;
                let rf = c.ctoro(rnm).k(QQ)?;
                c.s.chk_qeq(
                    en, hv(eq.0), lp(eq.0).len(), eq.1, eq.2, eq.3, eq.4, eq.5, eq.6, eq.7,
                    c.g.nm(rnm, "Eq.refl"), hv(rf.0), lp(rf.0).len(), rf.1, rf.2, rf.3, rf.4,
                )?;
                for (decl, is_refl) in [(eq.0, false), (rf.0, true)] {
                    let (dtk, dl, (ops, len)) = (c.ie0(decl.type_expr)?, c.lv.pm(lp(decl)[0])?, cic_eq_expected_recipe(is_refl));
                    c.eqr(dtk, &ops, len, dl, None, None, None, Some(en))?;
                }
                (vl, eq_nm) = (Some(c.lv.pm(lp(d)[1])?), Some(en));
            }
            let (ops, len) = cic_quot_expected_recipe(qk);
            c.eqr(tk, &ops, len, u, vl, qc, qmc, eq_nm)
        };
        cind(d: &Ed, tk: E) -> R<Vs> => {
            let e = QI;
            let ind = c.ind(d.name, e)?;
            let (np, all, cs, is_rec, nn) = (ind.1, ind.3, ind.4, ind.5, ind.7);
            let (isd, pin) = (c.isd(d.name), c.pnest(d.name, nn));
            c.s.chk_iall(d.name, all, hv(d), nn, is_rec, isd, pin)?;
            let (mut bn, mut sm, mut seen, mut hrec) = (S::new(), true, S::new(), false);
            for &sib in all {
                bn.insert(sib);
                let s = c.ind(sib, e)?;
                sm &= s.5 == is_rec;
                c.s.chk_isib(lp(s.0) == lp(d), s.1, np, s.3 == all, s.7, nn, s.5, c.isd(sib), c.pnest(sib, s.7))?;
                c.cbs(sib, None, &mut bn);
            }
            let nsm = !c.mnt(tk, &bn, Some(all), 0)?;
            ck!(nsm, e);
            c.es0(tk)?;
            c.svd(|ch| {
                let (ps, _, il) = ch.oipl(ind, e)?;
                for &sib in all.iter().filter(|&&s| s != d.name) {
                    let s = ch.ind(sib, e)?;
                    let sr = ch.ie0(s.0.type_expr)?;
                    let sc = ch.cpt(sr, &ps, false, e)?;
                    let su = ch.osort(sc, tu(s.2, e)?, false, e)?;
                    ck!(ch.lv.eq(su, il)?, e);
                }
                Ok(())
            })?;
            for (i, &cn) in cs.iter().enumerate() {
                let ct = c.ctoro(cn).k(e)?;
                c.s.chk_ict(seen.insert(cn), ct.1, d.name, ct.2, i, ct.3, np, lp(ct.0) == lp(d))?;
            }
            if sm && is_rec && nn == 0 {
                let ia: S3 = all.iter().copied().collect();
                'scan: for &sib in all {
                    for &cn in c.ind(sib, e)?.4 {
                        let Some(ct) = c.ctoro(cn) else { continue };
                        if c.svd(|ch| {
                            let cur = ch.ie0(ct.0.type_expr)?;
                            let Ok((fs, _, _)) = ch
                                .opis(cur, ch.s.clamp_d(ct.3), false, QR)
                                .and_then(|(_, _, x)| ch.opis(x, ch.s.clamp_d(ct.4), false, QR))
                            else {
                                return Ok(false);
                            };
                            for &(_, _, ft) in &fs { let wf = ch.wh0(ft)?; if ch.m0(wf, &ia)? { return Ok(true); } }
                            Ok(false)
                        })? { hrec = true; break 'scan; }
                    }
                }
            }
            let pay = c.s.admit_ind_payload(d.name, np, all, cs.len(), hv(d), nn, is_rec, isd, pin, nsm, sm, hrec)?;
            c.rd(d, pay)
        };
        any_m(xs: &[E], ib: &S3) -> R<B> => { for &x in xs { if c.m0(x, ib)? { return Ok(true); } } Ok(false) };
        iapp(us: &[L], a: &[E], pf: &[E], ilps: &[u32], ib: &S3, d: U) -> R<(B, B, B)> => Ok((
            c.lmlps(us, ilps)?,
            a.len() >= pf.len() && c.adeq(&a[..pf.len()], pf, d)?,
            c.any_m(a.get(pf.len()..).unwrap_or(&[]), ib)?,
        ));
        csp(ft: E, ib: &S3, pf: &[E], ilps: &[u32], d: U) -> R<B> => {
            de!(c, c.s.cbud(d));
            let Some(w) = (if c.m0(ft, ib)? { let w = c.wh(ft, d + 1)?; c.m0(w, ib)?.then_some(w) } else { None }) else {
                return Ok(c.s.sp_none());
            };
            let wn = c.nd(w);
            if wn.tag == CT::Pi {
                let dm = c.m0(wn.a, ib)?;
                c.s.sp_arr(dm)?;
                return c.wop(wn.a, None, wn.b, |c, _, _, op| c.csp(op, ib, pf, ilps, d + 1));
            }
            let (hd, a) = c.dc(w);
            let (inm, us) = c.cnst(hd).k(QC)?;
            ck!(ib.contains(&inm), QC);
            let tgt = c.ind(inm, QC)?;
            let (au, ap, im) = c.iapp(&us, &a, pf, ilps, ib, d + 1)?;
            Ok(c.s.sp_app(us.len(), ilps.len(), au, a.len(), tgt.1, tgt.2, pf.len(), (pf.len() as u64) == tgt.1 && ap, im)?)
        };
        cctor(d: &Ed, tk: E) -> R<Vs> => {
            let e = QC;
            let (inm, cidx, np, nf0) = d.detail.as_ctor().k(e)?;
            let ind = c.ind(inm, e)?;
            let (cpin, ipin, isd) = (c.pnest(d.name, ind.7), c.pnest(inm, ind.7), c.isd(d.name));
            let (nf, ipn, pay) = c.s.admit_ctor_payload(hv(d), d.name, cidx, np, nf0, lp(d), ind.1, ind.4, lp(ind.0), ind.5, ind.7, isd, cpin, ipin)?;
            let (ib, mut fb): (S3, S3) = (ind.3.iter().copied().collect(), S::from([d.name]));
            for &sib in ind.3 { c.cbs(sib, Some(&ib), &mut fb); }
            ck!(!c.mnt(tk, &fb, Some(ind.3), 0)?, e);
            c.es0(tk)?;
            c.svd(|ch| {
                let (ip, pf, il) = ch.oipl(ind, e)?;
                let (ipr, mut cur) = (ch.lv.z(il)?, ch.cpt(tk, &ip, true, e)?);
                for _ in 0..nf {
                    let (ft, body) = ch.opi(cur, e, 0)?;
                    let fs = ch.es0(ft)?;
                    let fle = ipr || ch.lv.leq(fs, il)?;
                    let frec = !ipn && ch.csp(ft, &ib, &pf, lp(ind.0), 0)?;
                    ch.s.chk_cf(ipr, fle, ipn, frec, ind.5)?;
                    let (_, fv) = ch.pl(ft)?;
                    cur = ch.i1(body, fv)?;
                }
                let (rh, ra) = ch.wa(cur, 0)?;
                let (rnm, rus) = ch.cnst(rh).k(e)?;
                let (au, ap, im) = ch.iapp(&rus, &ra, &pf, lp(ind.0), &ib, 0)?;
                Ok(ch.s.chk_cr(rnm == inm, au, ra.len(), pf.len(), ind.2, ap, im)?)
            })?;
            c.rd(d, pay)
        };
        crhs(rhs: u64, alps: &S3) => { c.vlps(rhs, alps)?; let x = c.ie0(rhs)?; c.inf(x, true, 0)?; Ok(x) };
        crec(d: &Ed, tk: E, alps: &S3) -> R<Vs> => {
            let e = QR;
            ck!(!hv(d), e);
            let (all, np, ni, nm, nmin, rules, k) = reco(d).k(e)?;
            ck!(!all.is_empty(), e);
            if c.s.nrec_ok(c.isd(d.name), c.g.pin_nest(d.name), c.g.pin_nest(all[0])) {
                c.es0(tk)?;
                for r in rules { c.crhs(r.rhs, alps)?; }
                de!(c, c.s.cbud(0));
                return Ok(c.s.nrec_sum(d.name, lp(d).is_empty()));
            }
            let rns = c.dp(d.name);
            let pre = &rns[..cic_strip_rec_suffix(rns.as_bytes()).k(e)?];
            let ti = all.iter().position(|&x| c.dp(x) == pre).k(e)?;
            let (tn, tgt) = (all[ti], c.ind(all[ti], e)?);
            c.s.chk_rtgt(tgt.7, tgt.3, all)?;
            let tm = all.iter().try_fold(0u64, |t, &sn| { let s = c.ind(sn, e)?; R::Ok(c.s.rec_acc(t, s.4.len(), s.1, tgt.1, s.7)?) })?;
            let il = c.svd(|ch| Ok(ch.oipl(tgt, e)?.2))?;
            let (ipr, idnz, sub) = (c.lv.z(il)?, c.lv.nz(il, 0), c.isse(tgt)?);
            let c0_nf = tgt.4.first().and_then(|&x| c.ctoro(x)).map(|x| x.4);
            let (po, pay) = c.s.admit_rec_payload(
                all.len(), np, tgt.1, ni, tgt.2, nm, nmin, tm, rules.len(),
                tgt.4.len(), ipr, idnz, sub, k, c0_nf, lp(d), lp(tgt.0),
            )?;
            let el = if po { 0 } else { c.lv.pm(lp(d)[0])? };
            for (&ec, r) in tgt.4.iter().zip(rules) { c.s.chk_rr(r.ctor, ec, c.ctoro(r.ctor).map(|x| x.4), r.nfields)?; }
            c.es0(tk)?;
            let (ilp, rlp, ib) = (c.alps(lp(tgt.0))?, c.alps(lp(d))?, all.iter().copied().collect::<S3>());
            let (ety, ers) = c.svd(|ch| {
                let (mut pr, pf, _) = ch.oipl(tgt, e)?;
                let (mut mf, es, mut nf, mut tsp) = (vec![], ch.sr(el)?, vec![], vec![]);
                for &sn in all {
                    let s = ch.ind(sn, e)?;
                    let mt = ch.bimp(s, &ilp, &pf, |_, _, _| Ok(es))?;
                    ch.pb(mt, &mut pr, &mut mf)?;
                }
                for (si, &sn) in all.iter().enumerate() {
                    for &cn in ch.ind(sn, e)?.4 {
                        let mty = ch.carm(cn, &pf, &ib, false, |c3, ex, rin, rix, af| {
                            let mi = all.iter().position(|&a| a == rin).k(e)?;
                            let b = c3.ap1(mf[mi], rix, af)?;
                            c3.mkb(ex, b, false)
                        }, |c2, ff, cc, ihs| {
                            let ih: V<_> = ihs.into_iter().map(|t| c2.pl(t).map(|(i, f)| (i, f, t))).collect::<R<_>>()?;
                            let (_, ra) = c2.wa(cc, 0)?;
                            let ca = c2.cna2(cn, &ilp, &pf, ff)?;
                            let mr = c2.ap1(mf[si], ra.get(pf.len()..).k(e)?, ca)?;
                            c2.mkb(&ih, mr, false)
                        })?;
                        let fv = ch.pb(mty, &mut pr, &mut nf)?;
                        if si == ti { tsp.push((fv, cn)); }
                    }
                }
                let suf = ch.bimp(tgt, &ilp, &pf, |c2, ix, f| c2.ap1(mf[ti], ix, f))?;
                let ety = ch.mkb(&pr, suf, false)?;
                let er = tsp.iter().map(|&(mfv, cn)| {
                    let inn = ch.carm(cn, &pf, &ib, true, |c3, ex, rin, rix, af| {
                        let rn = if rin == tn { d.name } else { c3.g.lk(&(c3.dp(rin) + ".rec")).k(e)? };
                        let rc = [&pf[..], &mf[..], &nf[..], rix, &[af]].into_iter().try_fold(c3.cn(rn, &rlp)?, |a, s| c3.aps(a, s))?;
                        c3.mkb(ex, rc, true)
                    }, |c2, ff, _, iht| {
                        let ba = c2.aps(mfv, ff)?;
                        c2.aps(ba, &iht)
                    })?;
                    ch.mkb(&pr, inn, true)
                }).collect::<R<VE>>()?;
                Ok((ety, er))
            })?;
            ck!(c.dq0(tk, ety)?, e);
            for (rule, &er) in rules.iter().zip(&ers) {
                let x = c.crhs(rule.rhs, alps)?;
                ck!(c.dq0(x, er)?, e);
                let lams = c.s.rec_lams(np, nm, nmin, rule.nfields);
                ck!(c.svd(|ch| {
                    let (mut ca, mut ce) = (x, er);
                    for _ in 0..lams {
                        let Some((aa, ea, ab, eb)) = ch.s.rlam_st(ch.ex.bs(), &ch.ex.1, ca, ce) else { return Ok(false) };
                        rf!(ch.dq0(aa, ea)?);
                        let (_, fv) = ch.pl(aa)?;
                        (ca, ce) = (ch.i1(ab, fv)?, ch.i1(eb, fv)?);
                    }
                    ch.aeq(ca, ce, 0)
                })?, e);
            }
            c.rd(d, pay)
        };
        cdecl(d: &Ed) -> R<Vs> => {
            use Ek::*;
            for m in &mut c.dc { m.clear(); }
            c.dq.clear();
            let lpc = c.s.chk_lps(lp(d))?;
            let alw: S3 = lp(d)[..lpc].iter().copied().collect();
            for v in once(d.type_expr).chain(d.value_expr) { c.vlps(v, &alw)?; }
            let tk = c.ie0(d.type_expr)?;
            match d.kind {
                Axiom => {
                    let (den, anm) = (c.axc(), c.dp(d.name));
                    let dig = c.g.tdig_id(d.name).map_err(|e| Ne::new(den, e.message))?;
                    c.es0(tk)?;
                    let (kn, ok) = cic_axiom_admission_flags(anm.as_bytes(), &dig);
                    let vax = VerifiedPinnedAxiom::verify(anm, dig, kn, ok).k(den)?;
                    let pay = c.s.ax_pay(vax.name().as_bytes(), vax.digest());
                    c.rd(d, pay)
                }
                Thm | Def | Opaque => {
                    let tl = c.es0(tk)?;
                    if d.kind == Thm { ck!(c.lv.z(tl)?, QN); }
                    let vk = c.ie0(d.value_expr.k(QT)?)?;
                    let vt = c.inf(vk, true, 0)?;
                    let eq = c.dq0(vt, tk)?;
                    let pay = c.s.val_pay(d.kind, tl, eq);
                    c.rd(d, pay)
                }
                Quot => {
                    let DD::Quot { quot_kind: qk } = d.detail else { return kf(QQ) };
                    c.cquot(d, qk, tk)?;
                    let pay = c.s.q_pay(qk);
                    c.rd(d, pay)
                }
                Ind => c.cind(d, tk),
                Ctor => c.cctor(d, tk),
                Rec => c.crec(d, tk, &alw),
            }
        };
        cdecl_ctx(d: &Ed) -> R<Vs> => {
            let r = c.cdecl(d).map_err(|mut e| { e.message = c.dp(d.name) + ":" + &e.message; e });
            c.st = c.s.steps;
            r
        };
    }
    fn de<X>(&mut self, r: Result<X, DCE>) -> R<X> {
        self.st = self.s.steps;
        r.map_err(|e| mdrv_err(e, self.axc(), false))
    }
    fn rwo(&mut self, e: E, m: Or<'_>, off: u32, d: U, memo: &mut M<(E, u32), E>) -> R<E> {
        let (is_i, sl, fv) = match m {
            Or::I(s) => (true, s.len(), 0),
            Or::A(f) => (false, 0, f),
        };
        let mut mc = false;
        let res = loop {
            match de!(
                self,
                self.s
                    .rwo_st(self.ex.bs(), &self.ex.1, e, is_i, sl, fv, off, d, mc)
            ) {
                RwoSt::ReturnSelf => return Ok(e),
                RwoSt::CheckMemo => {
                    if let Some(&x) = memo.get(&(e, off)) {
                        return Ok(x);
                    }
                    mc = true;
                }
                RwoSt::ReplaceSubst(p) => {
                    break match m {
                        Or::I(s) => s[p],
                        Or::A(_) => e,
                    }
                }
                RwoSt::AllocNode(nd) => break self.an(nd)?,
                RwoSt::Recurse { nd, kids, offs, n } => {
                    let mut nk = kids;
                    for i in 0..n {
                        nk[i] = self.rwo(kids[i], m, offs[i], d + 1, memo)?;
                    }
                    break if nk == kids {
                        e
                    } else {
                        self.an(cic_rebuild_expr_children(nd, nk))?
                    };
                }
            }
        };
        if self.s.rwo_c(memo.len()) {
            memo.insert((e, off), res);
        }
        Ok(res)
    }
    fn svd<X>(&mut self, f: impl FnOnce(&mut Self) -> R<X>) -> R<X> {
        let n = self.lc.len();
        let r = f(self);
        self.lc.truncate(n);
        r
    }
    fn wop<X>(
        &mut self,
        ty: E,
        val: O<E>,
        b: E,
        f: impl FnOnce(&mut Self, u32, E, E) -> R<X>,
    ) -> R<X> {
        self.svd(|c| {
            let (id, fv) = c.ploc(ty, val)?;
            let op = c.i1(b, fv)?;
            f(c, id, fv, op)
        })
    }
    fn zeq<X: Copy>(
        &mut self,
        a: &[X],
        b: &[X],
        mut f: impl FnMut(&mut Self, X, X) -> R<B>,
    ) -> R<B> {
        rf!(a.len() == b.len());
        for (&x, &y) in a.iter().zip(b) {
            rf!(f(self, x, y)?);
        }
        Ok(true)
    }
    fn crihs<X>(
        &mut self,
        fb: &[IB],
        ib: &S3,
        pl: U,
        mut bld: impl FnMut(&mut Self, &[IB], u32, &[E], E) -> R<X>,
    ) -> R<V<X>> {
        let mut out = vec![];
        for &(_, fv, ft) in fb {
            if !self.m0(ft, ib)? {
                continue;
            }
            out.push(self.svd(|c3| {
                let (mut ex, mut ef, mut cur) = (vec![], vec![], ft);
                while let Some((da, db)) = {
                    cur = c3.wh0(cur)?;
                    cic_extract_pi(c3.nd(cur))
                } {
                    let lf = c3.pb(da, &mut ex, &mut ef)?;
                    cur = c3.i1(db, lf)?;
                }
                let (fh, fa) = c3.dc(cur);
                let nm = cic_extract_const_name(c3.nd(fh)).k(QR)?;
                let af = c3.aps(fv, &ef)?;
                bld(c3, &ex, nm, fa.get(pl..).k(QR)?, af)
            })?);
        }
        Ok(out)
    }
    fn carm(
        &mut self,
        cn: u32,
        pf: &[E],
        ib: &S3,
        lam: B,
        bih: impl FnMut(&mut Self, &[IB], u32, &[E], E) -> R<E>,
        fin: impl FnOnce(&mut Self, &[E], E, VE) -> R<E>,
    ) -> R<E> {
        self.svd(|c2| {
            let (fb, ff, cc) = c2.orcf(cn, pf)?;
            let ihs = c2.crihs(&fb, ib, pf.len(), bih)?;
            let b = fin(c2, &ff, cc, ihs)?;
            c2.mkb(&fb, b, lam)
        })
    }
    fn bimp(
        &mut self,
        ind: IR<'_>,
        il: &[L],
        pf: &[E],
        rf: impl FnOnce(&mut Self, &[E], E) -> R<E>,
    ) -> R<E> {
        self.svd(|c2| {
            let cur = c2.ie0(ind.0.type_expr)?;
            let cur = c2.ppis(cur, pf, QR, 0)?;
            let (mut tl, ifv, _) = c2.opis(cur, tu(ind.2, QR)?, false, QR)?;
            let mt = c2.cna2(ind.0.name, il, pf, &ifv)?;
            let (mi, mf) = c2.pl(mt)?;
            let rt = rf(c2, &ifv, mf)?;
            tl.push((mi, mf, mt));
            c2.mkb(&tl, rt, false)
        })
    }
}
fn cdeps_k<X: EV + ?Sized>(env: &X, es: impl IntoIterator<Item = u64>, lt: B, raw: &mut S3) -> R {
    for e in es {
        cdeps(env, e, lt, raw).map_err(|err| Ne::new(QU, err.message))?;
    }
    Ok(())
}
pub(super) fn push_dd(det: &DD, ds: &mut V3, es: &mut V<u64>) {
    if let Some((_, all, cs, _)) = det.as_ind() {
        ds.extend(all.iter().chain(cs).copied());
    } else if let Some((ind, _, _, _)) = det.as_ctor() {
        ds.push(ind);
    } else if let Some((all, _, rs)) = det.as_rec() {
        ds.extend(all.iter().copied());
        for r in rs {
            ds.push(r.ctor);
            es.push(r.rhs);
        }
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
    let ms = bm
        .get(&rep)
        .map_or(core::slice::from_ref(&rep), V::as_slice);
    let ic = ms
        .iter()
        .filter(|&&m| env.dc(m).is_some_and(|d| cic_is_ind_family_kind(d.kind)))
        .count();
    let is_ind = cic_scc_is_ind_block(all_ind, ms.len(), ic);
    let (mut raw, mut xd, mut xe) = (S::new(), vec![], vec![]);
    for &m in ms {
        let d = env.dc(m).k(QU)?;
        xe.push(d.type_expr);
        xe.extend(d.value_expr);
        push_dd(&d.detail, &mut xd, &mut xe);
    }
    raw.extend(xd);
    cdeps_k(env, xe, true, &mut raw)?;
    let (mut dr, mut seen) = (V::with_capacity(raw.len()), S::new());
    for dep in raw {
        if skip(dep) {
            continue;
        }
        let drep = *rep_of.get(&dep).unwrap_or(&dep);
        if let Some(r) = cic_scc_emit_dep(has_l(dep), drep, rep, is_ind)? {
            if seen.insert(r) {
                dr.push(r);
            }
        }
    }
    Ok(dr)
}
pub(super) fn topo_dfs<F: FnMut(u32) -> R<V3>>(
    roots: &[u32],
    rep_of: &M<u32, u32>,
    bm: &M<u32, V3>,
    max_d: U,
    mut cdeps: F,
) -> R<V<V3>> {
    let (mut st, mut out, mut tot) = (M::new(), vec![], 0usize);
    for &rn in roots {
        let rr = *rep_of.get(&rn).unwrap_or(&rn);
        if st.get(&rr) == Some(&2u8) {
            continue;
        }
        let mut stk = vec![(rr, cdeps(rr)?, 0)];
        st.insert(rr, 1u8);
        while let Some((rep, deps, nx)) = stk.last_mut() {
            if *nx < deps.len() {
                let nr = deps[*nx];
                *nx += 1;
                if cic_topo_need_push(st.get(&nr).copied())? {
                    stk.push((nr, cdeps(nr)?, 0));
                    st.insert(nr, 1u8);
                }
            } else {
                let done = *rep;
                stk.pop();
                st.insert(done, 2u8);
                let ms = bm.get(&done).cloned().unwrap_or_else(|| vec![done]);
                tot = cic_topo_accumulate_decls(tot, ms.len(), max_d)?;
                out.push(ms);
            }
        }
    }
    Ok(out)
}
pub(super) fn push_unique(v: &mut V3, x: u32) {
    if !v.contains(&x) {
        v.push(x);
    }
}
pub(super) fn scc_kind_rank(k: O<Ek>) -> u8 {
    cic_scc_kind_rank(k)
}
pub(super) fn mdrv_err(err: DCE, ax: &'static str, dm: B) -> Ne {
    Ne::ke(cic_map_driver_err_code(err, ax, dm))
}
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V3>> {
    let (g, ord) = (|x| dag.get_decl(x), dag.decl_order());
    let dt = |x| g(x).map(|d| &d.detail);
    let ind = |x| dt(x).and_then(DD::as_ind);
    let sa = |x, all: &[u32]| ind(x).is_some_and(|(_, b, _, _)| b == all);
    cic_check_topo_roots(roots.len(), roots.iter().all(|&r| g(r).is_some()))?;
    let (mut rep, mut bm, mut ibp) = (M::new(), M::new(), M::<u32, V3>::new());
    for &nm in ord {
        let Some((_, all, cs, _)) = ind(nm) else {
            continue;
        };
        let Some(p) = cic_ind_block_root(all, nm, all.iter().all(|&s| sa(s, all))) else {
            continue;
        };
        let ms = ibp.entry(p).or_default();
        for x in all.iter().copied().chain(cs.iter().copied().filter(|&c| {
            dt(c)
                .and_then(DD::as_ctor)
                .is_some_and(|(i, _, _, _)| i == nm)
        })) {
            push_unique(ms, x);
        }
    }
    for &nm in ord {
        if let Some(ms) = dt(nm).and_then(DD::as_rec).and_then(|(a, _, _)| {
            a.first()
                .filter(|&&p| sa(p, a))
                .and_then(|p| ibp.get_mut(p))
        }) {
            push_unique(ms, nm);
        }
    }
    for (p, mut ms) in ibp {
        ms.sort_by_key(|&m| scc_kind_rank(g(m).map(|d| d.kind)));
        for &m in &ms {
            ck!(g(m).is_some() && rep.insert(m, p).is_none(), QI);
        }
        bm.insert(p, ms);
    }
    topo_dfs(roots, &rep, &bm, l.max_decls, |r| {
        scc_deps(dag, r, &rep, &bm, |_| false, |d| g(d).is_some(), false)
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
    let mut ch = KC::new(Kes::Full(dag), *l, m, o, None, 0);
    let (mut cd, mut ct, mut cdf, mut am) = (0, 0, 0, 0u8);
    for &nm in topo.iter().flatten() {
        let d = dag.get_decl(nm).k(QU)?;
        am |= ch.cdecl_ctx(d)?.permitted_axiom_bit;
        cd += 1;
        (ct, cdf) = cic_count_decl_kind(d.kind, ct, cdf);
    }
    let ew = ch.s.verify_env(cd, ct, cdf, am, ch.ex.len())?;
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
    copy closure_blake3 at 0: B3,
    ref base_decl_names at 1: S<String>,
    ref axioms_used at 15: [String],
    copy checked_theorems at 16: U,
    copy checked_defs at 17: U,
    copy steps_used at 18: u64,
});
impl Bcp {
    im! {
        b;
        pub base_decl_count() -> U => b.1.len();
        pub expr_nodes_allocated() -> U => b.9.0.len();
        lk_disp(d: &str) -> O<u32> => if d.is_empty() { Some(0) } else { b.7.lk(d).or_else(|| b.6.get(d).copied()) };
    }
}
impl Dvp {
    pub const fn default_nostd() -> Self {
        Self {
            target_root: None,
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: Kl::default_nostd(),
        }
    }
    pub fn for_target_root(r: impl Into<String>) -> Self {
        let mut p = Self::default_nostd();
        p.target_root = Some(r.into());
        p
    }
}
sealed_record! {
    pub struct BinaryDeltaKernelReport(
        0 copy base_closure_blake3: B3,
        1 copy delta_payload_blake3: B3,
        2 raw target_root: O<String>,
        3 copy base_decl_count: U,
        4 copy delta_checked_decls: U,
        5 copy delta_checked_theorems: U,
        6 copy delta_checked_defs: U,
        7 ref axioms_used: V<String> => [String],
        8 raw target_axioms_used: O<V<String>>,
        9 copy meaning_closure_blake3: O<B3>,
        10 copy steps_used: u64,
        11 copy delta_expr_nodes_allocated: U,
        12 copy total_expr_nodes_in_env: U,
        13 copy delta_wire_bytes: U,
    )
}
impl Bdr {
    im! {
        b;
        pub target_axioms_used() -> O<&[String]> => b.8.as_deref();
        pub target_root() -> O<&str> => b.2.as_deref();
    }
}
pub(super) fn dlim(l: Kl) -> DL {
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
pub fn checkpoint_base_dag_with_mode(bd: Dag, roots: Bcr<'_>, l: &Kl, mode: Em) -> R<Bcp> {
    vlim(l)?;
    let rids: V3 = match roots {
        Bcr::AllDeclsInDag => bd.decl_order().to_vec(),
        Bcr::ReachableFrom(rs) => rs.iter().map(|&r| bd.lk(r).k(QU)).collect::<R<_>>()?,
    };
    ck!(!rids.is_empty(), QU);
    let topo = topo_multi(&bd, &rids, l)?;
    let (mut vids, mut bn, mut xnm, mut bam, mut bmask, mut ct, mut cd) =
        (S::new(), S::new(), M::new(), M::new(), 0u8, 0, 0);
    let (lv, ex, lm, em, cc, bp, op, ew) = {
        let mut ch = KC::new(Kes::Full(&bd), *l, mode, NoOp, None, 0);
        for &nm in topo.iter().flatten() {
            let d = bd.get_decl(nm).k(QU)?;
            (ct, cd) = cic_check_base_decl_ids_and_count(
                nm,
                lp(d),
                d.type_expr,
                d.value_expr,
                d.kind,
                ct,
                cd,
            )?;
            let ab = ch.cdecl_ctx(d)?.permitted_axiom_bit;
            bmask |= ab;
            bam.insert(nm, ab);
            vids.insert(nm);
            for &id in once(&nm).chain(lp(d)) {
                let s = bd.dp(id);
                if bd.lk(&s).is_none() {
                    xnm.insert(s, id);
                }
            }
            bn.insert(bd.dp(nm));
        }
        for &eid in ch.lm.keys().chain(ch.emp.keys()) {
            cic_check_base_id_no_delta_bit(eid)?;
        }
        let bp = [(0, false), (3, true)]
            .map(|(i, s)| ch.s.ns[i].is_some_and(|n| vids.contains(&n)) && ch.pbi(s));
        let op = core::array::from_fn(|i| {
            bp[0]
                && bd
                    .lk(CIC_NAT_OP_NAMES[i])
                    .is_some_and(|n| vids.contains(&n))
                && ch.pno(i)
        });
        let w = ch.s.verify_env(vids.len(), ct, cd, bmask, ch.ex.1.len())?;
        (
            FLA(ch.lv.1, ch.lv.2),
            FEA(ch.ex.1, ch.ex.2, ch.ex.3, ch.ex.4),
            ch.lm,
            ch.emp,
            ch.cc,
            bp,
            op,
            w,
        )
    };
    let gm = |m: &M<_, u8>, k| m.get(&k).copied().unwrap_or(0);
    for blk in &topo {
        let (mut mks, mut es, mut ed) = (V::with_capacity(blk.len()), vec![], vec![]);
        for (di, &d) in blk.iter().enumerate() {
            let dl = bd.get_decl(d).k(QU)?;
            let mut raw = S::new();
            cdeps_k(
                &bd,
                once(dl.type_expr).chain(dl.value_expr),
                false,
                &mut raw,
            )?;
            let mut m = gm(&bam, d);
            for x in raw.into_iter().filter(|x| *x != d && vids.contains(x)) {
                m |= gm(&bam, x);
                if let Some(si) = cic_find_u32_in_multi(blk, x) {
                    es.push(si);
                    ed.push(di);
                }
            }
            bam.insert(d, m);
            mks.push(m);
        }
        if blk.len() > 1 {
            cic_propagate_scc_axiom_masks(&mut mks, &es, &ed);
            for (&d, m) in blk.iter().zip(mks) {
                bam.insert(d, m);
            }
        }
    }
    let sids = vids.iter().copied().collect();
    let am = ew.permitted_axiom_mask();
    Ok(Bcp(
        compute_base_closure_blake3(&bd, &bn)?,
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
