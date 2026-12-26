#![forbid(unsafe_code)]
use crate::{binary_delta_export::*, option_b_dag::*, recipe::*};
use core::{cmp::Ordering as Ord, iter::once};
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core as cw;
pub use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{
    BaseCheckpointRoots, VerifiedCicWhnfStepWitness,
};
pub use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::*;
pub use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::*;
use noble_pcc_elf_core::{
    lean_kernel_arena_core::{HASHCONS_EMPTY_SLOT as H_EMP, HASHCONS_MIN_TABLE_CAP as H_MIN, *},
    lean_kernel_ind_core::{driver::*, *},
    lean_kernel_level_core::{LeanKernelLevelError as KLE, LevelNode as LN, *},
    lean_kernel_whnf_core::{CoreReducibilityHint as Crh, WhnfCoreError as WCE, *},
};
const QU: &str = E_KERNEL_UNKNOWN_CONST;
const QI: &str = E_KERNEL_INVALID_IND;
const QY: &str = E_KERNEL_CYCLIC_DECL;
pub type DeltaUnfoldEvent = cw::CoreDeltaUnfoldEvent<String>;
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
fn lp(d: &Ed) -> &[u32] {
    &d.level_params
}
fn hv(d: &Ed) -> B {
    d.value_expr.is_some()
}
pub type DeltaVerifyPolicy = cw::CoreDeltaVerifyPolicy<String, OptionBNoStdExprAst>;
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
        let (nt, nd, p) = cic_observer_step(self.0.len(), self.1, self.2, self.3);
        (self.2, self.3) = (nt, nd);
        if p {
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
macro_rules! fke {
    ($($t:ty => $e:ident : $b:expr),+ $(,)?) => { $(impl From<$t> for Ne { fn from($e: $t) -> Self { Self::ke($b) } })+ };
}
fke!(KLE => e: cic_map_level_err_code(e), Cce => e: e.error_code(), CicDeltaCheckError => e: e.error_code());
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
    fn bs(&self) -> &[LN] {
        self.0.map_or(&[], |b| &b.0)
    }
    fn al(&mut self, nd: LN) -> RC<L> {
        if let Some(&id) = self
            .0
            .and_then(|b| b.1.get(&nd))
            .or_else(|| self.2.get(&nd))
        {
            return Ok(id);
        }
        let id = check_arena_alloc_capacity(self.bs().len(), self.1.len(), self.3)
            .map_err(|_| Cce::AllocExceeded)?;
        self.1.push(nd);
        self.2.insert(nd, id);
        Ok(id)
    }
}
struct FEA(V<CN>, V3, V<u32>, V<u8>);
struct EA<'b>(O<&'b FEA>, V<CN>, V3, V<u32>, V<u8>, U);
impl<'b> EA<'b> {
    fn new(b: O<&'b FEA>, m: U) -> Self {
        Self(
            b,
            V::with_capacity(cw::cic_ea_init_capacity(b.is_some())),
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
        nd(id: E) -> CN => cw::cic_resolve_layered_node(e.bs(), &e.1, id);
        mt(id: E) -> ExprMeta => e.nd(id).meta;
        lit(id: E) -> &[u8] => cic_get_layered_lit_bytes(e.bs(), &e.1, e.bb(), &e.4, id);
    }
    fn al(&mut self, nd: CN, us: &[u32], lit: &[u8]) -> RC<E> {
        use CicEaAllocPlan::*;
        match cic_ea_plan_alloc(
            self.0.map(|b| b.1.as_slice()),
            self.bs(),
            self.blv(),
            self.bb(),
            &self.2,
            &self.1,
            &self.3,
            &self.4,
            self.5,
            nd,
            us,
            lit,
        )? {
            Hit(x) => Ok(x),
            Insert {
                id,
                li,
                full,
                grow_cap,
                hash,
                copy_us,
                copy_lit,
            } => {
                if let Some(nc) = grow_cap {
                    let mut nxt = vec![H_EMP; nc];
                    cic_rehash_arena_table(&mut nxt, &self.1, &self.3, &self.4)?;
                    self.2 = nxt;
                }
                cw::cic_ea_write_hashcons_slot(&mut self.2, hash, li)?;
                if copy_us {
                    self.3.extend_from_slice(us);
                } else if copy_lit {
                    self.4.extend_from_slice(lit);
                }
                self.1.push(full);
                Ok(id)
            }
        }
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
        ed(id: u64) -> O<B3> => (k.delta().is_none() || cic_id_is_base_export(id)).then(|| k.bd().expr_merkle_digest(id).ok()).flatten();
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
        } else if self.delta().is_none() || cic_names_both_base(a, b) {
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
#[derive(Clone, Copy)]
struct IR<'a>(&'a Ed, u64, u64, &'a [u32], &'a [u32], B, B, u64);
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
    cic_id_is_base_export(id)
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
        indo(n: u32) -> O<IR<'a>> => {
            let d = c.g.gd(n)?;
            match d.detail {
                DD::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested } => {
                    Some(IR(d, num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested))
                }
                _ => None,
            }
        };
        isd(n: u32) -> B => c.g.delta().is_some_and(|(_, o)| o.4.contains_key(&n));
        pnest(n: u32, nn: u64) -> B => nn != 0 && c.g.pin_nest(n);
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
struct Wk<A>(A);
impl cw::CicRwoMemo for Wk<M<(E, u32), E>> {
    im!(m; rwo_get(e: E, o: u32) -> O<E> => m.0.get(&(e, o)).copied(); rwo_len() -> U => m.0.len());
    im!(mut m; rwo_put(e: E, o: u32, v: E) => { m.0.insert((e, o), v); });
}
impl cw::CicU64Work for Wk<(V<u64>, S<u64>)> {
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
        kc_ind_s(nm: u32) -> (&'a [u32], &'a [u32]) => c.indo(nm).map_or((&[], &[]), |i| (i.3, i.4));
        kc_ie_get(eid: u64) -> O<E> => lk_ec(c.g.cp().map(|b| &b.11), &c.emp, eid);
        kc_raw_expr(eid: u64) -> O<cw::CicRawExprView> => {
            use cw::CicRawExprView as W;
            let ex = c.g.ge(eid)?;
            if let Some((k, a, b)) = ex.bin() { return Some(W::Bin(k, a, b)); }
            if let Some((t, v, b)) = ex.as_let() { return Some(W::Let(t, v, b)); }
            Some(match ex {
                Ex::MData { inner } => W::MData(*inner),
                Ex::BVar(i) => W::BVar(*i),
                Ex::Sort(l) => W::Sort(*l),
                Ex::Const { name, us } => W::Const(*name, us.len()),
                Ex::Lit(Elit::NatVal(_)) => W::NatLit,
                Ex::Lit(Elit::StrVal(_)) => W::StrLit,
                Ex::Proj { type_name, idx, struct_expr } => W::Proj(*type_name, *idx, *struct_expr),
                _ => unreachable!(),
            })
        };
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
            lv_b: $c.lv.bs(),
            lv_d: &$c.lv.1,
            ex_b: $c.ex.bs(),
            ex_d: &$c.ex.1,
            us_b: $c.ex.blv(),
            us_d: &$c.ex.3,
            bt_b: $c.ex.bb(),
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
        cache_get(e: E, k: Mk, cl_only: B) -> O<E> => {
            let (ul, a, b) = cw::cic_cache_get_mode(k, cl_only);
            let hit = if ul { c.lcm(e, k) } else { None };
            hit.or_else(|| (a < 3).then(|| c.ldc(e, a as U)).flatten())
                .or_else(|| (b < 3).then(|| c.ldc(e, b as U)).flatten())
        };
        decl_lps(nm: u32) -> &[u32] => cw::CicKcAux::kc_lps(c, nm);
        ind_slices(nm: u32) -> (&[u32], &[u32]) => cw::CicKcAux::kc_ind_s(c, nm);
        rec_all(nm: u32) -> &[u32] => c.g.gd(nm).and_then(reco).map_or(&[], |r| r.0);
        lookup_name_str(s: &str) -> O<u32> => c.g.lk(s);
        name_is_str(nm: u32, s: &str) -> B => c.g.nm(nm, s);
        decl_digest_opt(nm: u32) -> O<B3> => c.g.tdig_id(nm).ok();
        rec_sibling_rec_name(inm: u32) -> O<u32> => c.g.lk(&(c.dp(inm) + ".rec"));
        raw_level(eid: u64) -> O<Crl> => Some(match c.g.lv(eid)? {
            El::Zero => Crl::Zero, El::Succ(a) => Crl::Succ(a), El::Max(a, b) => Crl::Max(a, b),
            El::IMax(a, b) => Crl::IMax(a, b), El::Param(p) => Crl::Param(p),
        });
        prep_ctor_admit(cnm: u32, inm: u32) -> RC<(U, B)> => cw::cic_kc_prep_ctor(c, cnm, inm);
        prep_rec_admit(rnm: u32, tnm: u32, tm: u64, ipr: B, idnz: B, sub: B, c0: O<u64>) -> RC<B> => cw::cic_kc_prep_rec(c, rnm, tnm, tm, ipr, idnz, sub, c0);
        decl_head(nm: u32) -> O<CicDeclHead> => {
            let d = c.g.gd(nm)?;
            let qk = if let DD::Quot { quot_kind } = d.detail { Some(quot_kind) } else { None };
            Some(CicDeclHead::new(
                d.name, d.kind, lp(d).len(), d.type_expr, d.value_expr, qk,
                c.isd(nm), d.detail.as_rec().is_some(), matches!(d.detail, DD::Def { hints: _ }),
            ))
        };
        ind_info(nm: u32) -> O<CicIndInfo> => {
            let i = c.indo(nm)?;
            Some(CicIndInfo::new(
                i.0.name, i.0.type_expr, i.1, i.2, i.3.len(), i.4.len(), lp(i.0).len(),
                i.5, i.6, i.7, hv(i.0), c.isd(nm), c.pnest(nm, i.7),
            ))
        };
        ctor_info(nm: u32) -> O<CicCtorInfo> => {
            let d = c.g.gd(nm)?;
            let (i, ci, np, nf) = d.detail.as_ctor()?;
            let pn = c.indo(i).is_some_and(|x| c.pnest(nm, x.7));
            Some(CicCtorInfo::new(d.name, d.type_expr, i, ci, np, nf, lp(d).len(), hv(d), c.isd(nm), pn))
        };
        rec_info(nm: u32) -> O<CicRecInfo> => {
            let d = c.g.gd(nm)?;
            let (all, np, ni, nmo, nmi, rs, k) = reco(d)?;
            let (a0, has) = cw::cic_rec_first_all(all);
            Some(CicRecInfo::new(
                d.name, all.len(), a0, np, ni, nmo, nmi, rs.len(), lp(d).len(),
                k, hv(d), c.isd(nm), c.g.pin_nest(nm), has && c.g.pin_nest(a0),
            ))
        };
        rec_rule_at(nm: u32, idx: U) -> O<CicRecRuleInfo> => { let r = reco(c.g.gd(nm)?)?.5.get(idx)?; Some(CicRecRuleInfo::new(r.ctor, r.nfields, r.rhs)) };
        unfold_hint(h: E) -> O<Crh> => {
            let n = c.ex.nd(h);
            let DD::Def { hints } = (n.tag == CicExprTag::Const).then(|| c.g.gd(n.a)).flatten()?.detail else { return None };
            Some(cic_hint_to_core(hints))
        };
        rec_target_idx(rnm: u32) -> O<U> => {
            let rns = c.dp(rnm);
            let pre = &rns[..cic_strip_rec_suffix(rns.as_bytes())?];
            reco(c.g.gd(rnm)?)?.0.iter().position(|&x| c.dp(x) == pre)
        };
        check_ind_pre(nm: u32) -> RC => cw::cic_kc_check_ind_pre(c, nm);
    }
    im! {
        mut c;
        split_mut() -> (&mut KS, Cav<'_>) => (&mut c.s, mk_view!(c));
        lv_intern(nd: LN) -> RC<L> => c.lv.al(nd);
        lm_op(eid: u64, set: O<L>) -> O<L> => match set {
            None => lk_ec(c.g.cp().map(|b| &b.10), &c.lm, eid),
            Some(k) => c.lm.insert(eid, k),
        };
        ex_alloc(nd: CN, us: &[u32], lit: &[u8]) -> RC<E> => c.ex.al(nd, us, lit);
        ex_alloc_const_span(nm: u32, s: U, n: U) -> RC<E> => {
            let us = c.lb[s..s + n].to_vec();
            c.ex.al(CN::const_ref(nm, 0, n as u32), &us, &[])
        };
        alloc_nat_u128(v: u128) -> RC<E> => { let s = v.to_string(); c.ex.al(CN::nat_ref(0, 0), &[], s.as_bytes()) };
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
            cw::cic_kc_validate_lps_and_intern(c, nm, rhs_opt, &mut Wk((vec![], S::new())), &mut Wk((vec![], S::new())))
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
                None => None,
                Some(None) => Some(None),
                Some(Some((st, en))) => Some(Some(c.ex.al(CN::nat_ref(0, 0), &[], &bs[st..en])?)),
            })
        };
        cache_put(k: E, v: E, kind: Mk) => {
            if let Some((cl, mk, val)) = cw::cic_cache_put_plan(&c.s, kind, c.ex.mt(k), v, [c.dc[0].len(), c.dc[1].len(), c.dc[2].len()]) {
                let cs = if cl { &mut c.cc } else { &mut c.dc };
                for i in 0..3 { if mk[i] { cs[i].insert(k, val); } }
            }
        };
        rwo_inst(e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> => match sp {
            Some((s, n)) => { let sl = c.ab[s..s + n].to_vec(); c.rwo_m(e, true, &sl, 0, d) }
            None => c.rwo_m(e, true, &[sv], 0, d),
        };
    }
    fn mentions_ind_block(&mut self, e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> {
        let ind = self.indo(inm).ok_or(Cce::InvalidInd)?;
        let ib: S3 = ind.3.iter().copied().collect();
        let (inc_ib, add_sib, excl_ib) = cw::cic_mentions_mode_flags(mode);
        let (tgts, iall) = if !add_sib {
            (ib, None)
        } else {
            let mut b = if inc_ib { ib.clone() } else { S::from([ex_c]) };
            let ex = excl_ib.then_some(&ib);
            for &sib in ind.3 {
                self.cbs(sib, ex, &mut b);
            }
            (b, Some(ind.3))
        };
        let g = self.g;
        cw::cic_kc_mnt(
            self,
            &mut Wk((vec![(e, d)], S::new())),
            &Wk((&tgts, iall, g)),
        )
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
        if cw::cic_topo_root_done(st.get(&rr).copied()) {
            continue;
        }
        let mut stk = vec![(rr, cdeps(rr)?, 0)];
        st.insert(rr, 1u8);
        while let Some((rep, deps, nx)) = stk.last_mut() {
            if *nx < deps.len() {
                let nr = deps[*nx];
                *nx += 1;
                if cw::cic_topo_dfs_classify_edge(st.get(&nr).copied())?
                    == cw::CicTopoDfsStep::PushNode
                {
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
            cw::cic_check_ind_member_unique(g(m).is_some(), rep.insert(m, p).is_none())
                .map_err(Ne::ke)?;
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
    let ids: V3 = topo_multi(dag, &[rn], l)?.into_iter().flatten().collect();
    let mut ch = KC::new(Kes::Full(dag), *l, m, o, None, 0);
    let ww = cw::cic_kc_run_export_decls(&mut ch, &ids, *l)
        .map_err(|(nm, e)| Ne::new(cic_map_exec_err_code_for_mode(e, false), ch.dp(nm) + ":"))?;
    Ok(Nkr(
        root.into(),
        ww.checked_decls(),
        ww.checked_theorems(),
        ww.checked_defs(),
        ax_mask(ww.permitted_axiom_mask()),
        ww.steps_used(),
        ww.expr_nodes(),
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
        pub expr_nodes_allocated() -> U => b.9.0.len();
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
    im! {
        b;
        pub target_axioms_used() -> O<&[String]> => b.8.as_deref();
        pub target_root() -> O<&str> => b.2.as_deref();
    }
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
pub fn checkpoint_base_dag_with_mode(bd: Dag, roots: Bcr<'_>, l: &Kl, mode: Em) -> R<Bcp> {
    vlim(l)?;
    let rids: V3 = match roots {
        Bcr::AllDeclsInDag => bd.decl_order().to_vec(),
        Bcr::ReachableFrom(rs) => rs.iter().map(|&r| bd.lk(r).k(QU)).collect::<R<_>>()?,
    };
    cic_checkpoint_require_nonempty_roots(rids.len())?;
    let topo = topo_multi(&bd, &rids, l)?;
    let (mut vids, mut bn, mut xnm, mut bam, mut bmask, mut ct, mut cd) =
        (S::new(), S::new(), M::new(), M::new(), 0u8, 0, 0);
    let (lv, ex, lm, em, cc, bp, op, ww) = {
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
        let all_ids: V<u64> = ch.lm.keys().chain(ch.emp.keys()).copied().collect();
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
            FLA(ch.lv.1, ch.lv.2),
            FEA(ch.ex.1, ch.ex.2, ch.ex.3, ch.ex.4),
            ch.lm,
            ch.emp,
            ch.cc,
            bp,
            op,
            ww,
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
    let am = ww.permitted_axiom_mask();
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
        ww.checked_theorems(),
        ww.checked_defs(),
        ww.steps_used(),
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
