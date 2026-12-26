#![forbid(unsafe_code)]
use crate::{binary_delta_export::*, option_b_dag::*, recipe::*};
use core::{cmp::Ordering as Ord, iter::once};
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
use {
    BaseCheckpointRoots as Bcr, BaseEnvCheckpoint as Bcp, BinaryDeltaKernelReport as Bdr,
    CicArenaView as Cav, CicArgSpan as Asp, CicCtorInfo as Cci, CicDeclHead as Cdh,
    CicEaAllocPlan as Eap, CicExecCoreError as Cce, CicExprNodeCore as CN, CicExprTag as CT,
    CicHostBuf as Chb, CicIcrFinish as Cif, CicIndInfo as Cii, CicKernelHost as Ckh,
    CicKernelState as KS, CicLocalDecl as LD, CicMntNodeAction as MntAct, CicRawLevel as Crl,
    CicRecInfo as Cri, CicRecRuleInfo as Crri, CicRwoStep as RwoSt, DeltaEnvOverlay as Deo,
    DeltaUnfoldContext as Uc, DeltaVerifyPolicy as Dvp, ExprMeta as EM, KernelCheckLimits as Kl,
    KernelEnvSource as Kes, KernelEvalMode as Em, MemoCacheKind as Mk, NoOpUnfoldObserver as NoOp,
    NoStdKernelError as Ne, NoStdKernelReport as Nkr, OffsetRewrite as Or, UnfoldObserver as Uo,
    VerifiedDeclSummary as Vs,
};
type R<T = ()> = Result<T, Ne>;
type RC<T = ()> = Result<T, Cce>;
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
impl From<CicDeltaCheckError> for Ne {
    fn from(err: CicDeltaCheckError) -> Self {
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
        nd(id: E) -> CN => match cic_resolve_layered_slot(e.base_len(), e.1.len(), id) {
            ArenaSlotLocation::Base(i) => e.bs()[i],
            ArenaSlotLocation::Delta(i) => e.1[i],
        };
        mt(id: E) -> EM => e.nd(id).meta;
        lit(id: E) -> &[u8] => cic_get_layered_lit_bytes(e.bs(), &e.1, e.bb(), &e.4, id);
        len() -> U => cic_ea_total_len(e.base_len(), e.1.len());
    }
    fn al(&mut self, nd: CN, us: &[u32], lit: &[u8]) -> RC<E> {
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
            Eap::Hit(x) => Ok(x),
            Eap::Insert {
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
                let sl = cic_find_empty_hashcons_slot(&self.2, hash)?;
                if copy_us {
                    self.3.extend_from_slice(us);
                } else if copy_lit {
                    self.4.extend_from_slice(lit);
                }
                self.1.push(full);
                self.2[sl] = li;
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
    lc: V<LD>,
    cc: Caches,
    dc: Caches,
    dq: S<(E, E)>,
    ab: VE,
    ib: V<IB>,
    lb: V<L>,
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
    cic_id_is_base_export(id)
        .then(|| b.and_then(|m| m.get(&id).copied()))
        .flatten()
        .or_else(|| d.get(&id).copied())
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
        ctoro(n: u32) -> O<CR<'a>> => { let d = c.g.gd(n)?; let (i, ci, np, nf) = d.detail.as_ctor()?; Some(CR(d, i, ci, np, nf)) };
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
        ctor_admit(cnm: u32, inm: u32) -> RC<(U, B, DeclCheckPayload<'a>)> => {
            let (ct, ind) = (c.ctoro(cnm).ok_or(Cce::InvalidCtor)?, c.indo(inm).ok_or(Cce::InvalidCtor)?);
            c.s.admit_ctor_payload(
                hv(ct.0), cnm, ct.2, ct.3, ct.4, lp(ct.0), ind.1, ind.4, lp(ind.0),
                ind.5, ind.7, c.isd(cnm), c.pnest(cnm, ind.7), c.pnest(inm, ind.7),
            )
        };
        rec_admit(rnm: u32, tnm: u32, tm: u64, ipr: B, idnz: B, sub: B, c0: O<u64>) -> RC<(B, DeclCheckPayload<'a>)> => {
            let d = c.g.gd(rnm).ok_or(Cce::InvalidRec)?;
            let (all, np, ni, nm, nmin, rs, k) = reco(d).ok_or(Cce::InvalidRec)?;
            let tgt = c.indo(tnm).ok_or(Cce::InvalidRec)?;
            c.s.admit_rec_payload(
                all.len(), np, tgt.1, ni, tgt.2, nm, nmin, tm, rs.len(), tgt.4.len(),
                ipr, idnz, sub, k, c0, lp(d), lp(tgt.0),
            )
        };
    }
    fn rd(&mut self, d: &Ed, p: DeclCheckPayload<'_>) -> RC<Vs> {
        let r = self.s.rd(self.lv.bs(), &self.lv.1, d.name, lp(d).len(), p);
        self.st = self.s.steps;
        r.map_err(cic_map_driver_err_to_exec)
    }
    fn il(&mut self, eid: u64, alw: O<&[u32]>, d: U) -> RC<L> {
        let md = self.s.limits.max_depth;
        cic_intern_level(self, eid, alw, d, md)
    }
    fn vlps(&mut self, r: u64, alw: &[u32]) -> RC {
        let (mut st, mut vis) = (vec![r], S::new());
        while let Some(id) = st.pop() {
            if !vis.insert(id) {
                continue;
            }
            self.s.stp()?;
            let e = self.g.ge(id).ok_or(Cce::UnknownConst)?;
            match e {
                Ex::Sort(l) => {
                    self.il(*l, Some(alw), 0)?;
                }
                Ex::Const { name: _, us } => {
                    for &u in us {
                        self.il(u, Some(alw), 0)?;
                    }
                }
                Ex::Lit(Elit::NatVal(s)) if !is_canonical_decimal_nat_bytes(s.as_bytes()) => {
                    return Err(Cce::InvalidNatLit);
                }
                _ => push_ekids(e, &mut st),
            }
        }
        Ok(())
    }
    fn ie(&mut self, eid: u64, d: U) -> RC<E> {
        self.s.sd(d)?;
        if let Some(k) = lk_ec(self.g.cp().map(|b| &b.11), &self.emp, eid) {
            return Ok(k);
        }
        let expr = self.g.ge(eid).ok_or(Cce::UnknownConst)?;
        let kid = if let Some((k, a, b)) = expr.bin() {
            let (x, y) = (self.ie(a, d + 1)?, self.ie(b, d + 1)?);
            let nd = match k {
                0 => CN::app(x, y),
                1 => CN::lam(x, y),
                _ => CN::pi(x, y),
            };
            self.ex.al(nd, &[], &[])?
        } else if let Some((ty, val, body)) = expr.as_let() {
            let (t, v, b) = (
                self.ie(ty, d + 1)?,
                self.ie(val, d + 1)?,
                self.ie(body, d + 1)?,
            );
            self.ex.al(CN::let_expr(t, v, b), &[], &[])?
        } else {
            match expr {
                Ex::MData { inner } => self.ie(*inner, d + 1)?,
                Ex::BVar(i) => {
                    let bi = u32::try_from(*i).map_err(|_| Cce::UnboundBVar)?;
                    self.ex.al(CN::bvar(bi), &[], &[])?
                }
                Ex::Sort(l) => {
                    let kl = self.il(*l, None, d + 1)?;
                    self.ex.al(CN::sort(kl), &[], &[])?
                }
                Ex::Const { name, us } => {
                    let kus: V<L> = us
                        .iter()
                        .map(|&u| self.il(u, None, d + 1))
                        .collect::<RC<_>>()?;
                    self.ex
                        .al(CN::const_ref(*name, 0, kus.len() as u32), &kus, &[])?
                }
                Ex::Lit(Elit::NatVal(s)) => {
                    if !is_canonical_decimal_nat_bytes(s.as_bytes()) {
                        return Err(Cce::InvalidNatLit);
                    }
                    self.ex.al(CN::nat_ref(0, 0), &[], s.as_bytes())?
                }
                Ex::Lit(Elit::StrVal(s)) => self.ex.al(CN::str_ref(0, 0), &[], s.as_bytes())?,
                Ex::Proj {
                    type_name: tn,
                    idx,
                    struct_expr: se,
                } => {
                    let ks = self.ie(*se, d + 1)?;
                    self.ex.al(CN::proj(*tn, *idx, ks), &[], &[])?
                }
                _ => unreachable!(),
            }
        };
        self.emp.insert(eid, kid);
        Ok(kid)
    }
    fn rwo(&mut self, e: E, m: Or<'_>, off: u32, d: U, memo: &mut M<(E, u32), E>) -> RC<E> {
        let (is_i, sl, fv) = match m {
            Or::I(s) => (true, s.len(), 0),
            Or::A(f) => (false, 0, f),
        };
        let mut mc = false;
        let res = loop {
            let step = self
                .s
                .rwo_st(self.ex.bs(), &self.ex.1, e, is_i, sl, fv, off, d, mc);
            self.st = self.s.steps;
            match step.map_err(cic_map_driver_err_to_exec)? {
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
                    };
                }
                RwoSt::AllocNode(nd) => break self.ex.al(nd, &[], &[])?,
                RwoSt::Recurse { nd, kids, offs, n } => {
                    let mut nk = kids;
                    for i in 0..n {
                        nk[i] = self.rwo(kids[i], m, offs[i], d + 1, memo)?;
                    }
                    break if nk == kids {
                        e
                    } else {
                        self.ex.al(cic_rebuild_expr_children(nd, nk), &[], &[])?
                    };
                }
            }
        };
        if self.s.rwo_c(memo.len()) {
            memo.insert((e, off), res);
        }
        Ok(res)
    }
    fn mnt(&mut self, r: E, tgts: &S3, iall: O<&[u32]>, depth: U) -> RC<B> {
        let (mut vis, mut wl) = (S::new(), vec![(r, depth)]);
        while let Some((e, d)) = wl.pop() {
            if !vis.insert(e) {
                continue;
            }
            match self.s.mnt_st(self.ex.bs(), &self.ex.1, e, d)? {
                MntAct::CheckConst(nm) => {
                    if tgts.contains(&nm)
                        || iall.is_some_and(|ba| {
                            self.g
                                .gd(nm)
                                .and_then(|d| d.detail.as_rec())
                                .is_some_and(|(ra, _, _)| ra.iter().any(|r| ba.contains(r)))
                        })
                    {
                        return Ok(true);
                    }
                }
                MntAct::CheckProj(tn, se) => {
                    if tgts.contains(&tn) {
                        return Ok(true);
                    }
                    wl.push((se, d + 1));
                }
                MntAct::PushKids(ks, kn) => {
                    for &k in ks[..kn].iter().rev() {
                        wl.push((k, d + 1));
                    }
                }
            }
        }
        Ok(false)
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
        cache_get(e: E, k: Mk, cl_only: B) -> O<E> => if cl_only {
            c.lcm(e, k)
        } else {
            match k {
                Mk::ClosedWhnf => c.lcm(e, k).or_else(|| c.ldc(e, 0)),
                Mk::CheckedType => c.ldc(e, 1),
                Mk::InferredType => c.ldc(e, 2).or_else(|| c.ldc(e, 1)),
            }
        };
        decl_lps(nm: u32) -> &[u32] => c.g.gd(nm).map_or(&[], lp);
        ind_slices(nm: u32) -> (&[u32], &[u32]) => c.indo(nm).map_or((&[], &[]), |i| (i.3, i.4));
        rec_all(nm: u32) -> &[u32] => c.g.gd(nm).and_then(reco).map_or(&[], |r| r.0);
        lookup_name_str(s: &str) -> O<u32> => c.g.lk(s);
        name_is_str(nm: u32, s: &str) -> B => c.g.nm(nm, s);
        decl_digest_opt(nm: u32) -> O<B3> => c.g.tdig_id(nm).ok();
        rec_sibling_rec_name(inm: u32) -> O<u32> => c.g.lk(&(c.dp(inm) + ".rec"));
        raw_level(eid: u64) -> O<Crl> => Some(match c.g.lv(eid)? {
            El::Zero => Crl::Zero,
            El::Succ(a) => Crl::Succ(a),
            El::Max(a, b) => Crl::Max(a, b),
            El::IMax(a, b) => Crl::IMax(a, b),
            El::Param(p) => Crl::Param(p),
        });
        prep_ctor_admit(cnm: u32, inm: u32) -> RC<(U, B)> => { let (nf, ipn, _) = c.ctor_admit(cnm, inm)?; Ok((nf, ipn)) };
        prep_rec_admit(rnm: u32, tnm: u32, tm: u64, ipr: B, idnz: B, sub: B, c0: O<u64>) -> RC<B> => {
            Ok(c.rec_admit(rnm, tnm, tm, ipr, idnz, sub, c0)?.0)
        };
        decl_head(nm: u32) -> O<Cdh> => {
            let d = c.g.gd(nm)?;
            let qk = if let DD::Quot { quot_kind } = d.detail { Some(quot_kind) } else { None };
            let (ir, id) = (d.detail.as_rec().is_some(), matches!(d.detail, DD::Def { hints: _ }));
            Some(Cdh::new(d.name, d.kind, lp(d).len(), d.type_expr, d.value_expr, qk, c.isd(nm), ir, id))
        };
        ind_info(nm: u32) -> O<Cii> => {
            let i = c.indo(nm)?;
            Some(Cii::new(i.0.name, i.0.type_expr, i.1, i.2, i.3.len(), i.4.len(), lp(i.0).len(), i.5, i.6, i.7, hv(i.0), c.isd(nm), c.pnest(nm, i.7)))
        };
        ctor_info(nm: u32) -> O<Cci> => {
            let x = c.ctoro(nm)?;
            let pn = c.indo(x.1).is_some_and(|i| c.pnest(nm, i.7));
            Some(Cci::new(x.0.name, x.0.type_expr, x.1, x.2, x.3, x.4, lp(x.0).len(), hv(x.0), c.isd(nm), pn))
        };
        rec_info(nm: u32) -> O<Cri> => {
            let d = c.g.gd(nm)?;
            let (all, np, ni, nmo, nmi, rs, k) = reco(d)?;
            let a0 = all.first().copied().unwrap_or(0);
            let a0p = !all.is_empty() && c.g.pin_nest(a0);
            Some(Cri::new(d.name, all.len(), a0, np, ni, nmo, nmi, rs.len(), lp(d).len(), k, hv(d), c.isd(nm), c.g.pin_nest(nm), a0p))
        };
        rec_rule_at(nm: u32, idx: U) -> O<Crri> => { let r = reco(c.g.gd(nm)?)?.5.get(idx)?; Some(Crri::new(r.ctor, r.nfields, r.rhs)) };
        unfold_hint(h: E) -> O<Crh> => {
            let n = c.ex.nd(h);
            let DD::Def { hints } = (n.tag == CT::Const).then(|| c.g.gd(n.a)).flatten()?.detail else { return None };
            Some(cic_hint_to_core(hints))
        };
        rec_target_idx(rnm: u32) -> O<U> => {
            let rns = c.dp(rnm);
            let pre = &rns[..cic_strip_rec_suffix(rns.as_bytes())?];
            reco(c.g.gd(rnm)?)?.0.iter().position(|&x| c.dp(x) == pre)
        };
        check_ind_pre(nm: u32) -> RC => {
            let i = c.indo(nm).ok_or(Cce::InvalidInd)?;
            c.s.chk_iall(nm, i.3, hv(i.0), i.7, i.5, c.isd(nm), c.pnest(nm, i.7))
        };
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
        local_push(ld: LD) => c.lc.push(ld);
        arg_push(v: E) => c.ab.push(v);
        ib_push(fid: u32, fv: E, dom: E) => c.ib.push((fid, fv, dom));
        lv_push(v: L) => c.lb.push(v);
        buf_trunc(w: Chb, n: U) => match w {
            Chb::Locals => c.lc.truncate(n),
            Chb::Args => c.ab.truncate(n),
            Chb::Binders => c.ib.truncate(n),
            Chb::Levels => c.lb.truncate(n),
        };
        clear_decl_caches() => { for m in &mut c.dc { m.clear(); } c.dq.clear(); };
        intern_raw_expr(raw: u64, d: U) -> RC<E> => c.ie(raw, d);
        rwo_abs_1(e: E, fid: u32, d: U) -> RC<E> => c.rwo(e, Or::A(fid), 0, d, &mut M::new());
    }
    fn expand_nat_lit_node(&mut self, e: E, pin: B) -> RC<O<O<E>>> {
        let mut bs = self.ex.lit(e).to_vec();
        match self.s.nlit_step(&mut bs, pin)? {
            None => Ok(None),
            Some(None) => Ok(Some(None)),
            Some(Some((st, en))) => Ok(Some(Some(self.ex.al(
                CN::nat_ref(0, 0),
                &[],
                &bs[st..en],
            )?))),
        }
    }
    fn dc_push(&mut self, mut e: E) -> Asp {
        let start = self.ab.len();
        loop {
            let n = self.ex.nd(e);
            if n.tag != CT::App {
                break;
            }
            self.ab.push(n.b);
            e = n.a;
        }
        self.ab[start..].reverse();
        Asp {
            head: e,
            start,
            len: self.ab.len() - start,
        }
    }
    fn cache_put(&mut self, k: E, v: E, kind: Mk) {
        if let Some((cl, sm, val)) = self.s.memo_ins(kind, self.ex.mt(k), v) {
            let cs = if cl { &mut self.cc } else { &mut self.dc };
            for i in 0..3 {
                if (sm & (1 << i)) != 0 && (cl || cs[i].len() < CIC_MAX_DECL_CACHE_LEN) {
                    cs[i].insert(k, val);
                }
            }
        }
    }
    fn dq_op(&mut self, t: E, s: E, rec: O<B>) -> B {
        let p = cic_deq_pair_key(t, s);
        match rec {
            None => self.s.fast() && self.dq.contains(&p),
            Some(eq) => {
                if self
                    .s
                    .deq_c(eq, self.dq.len(), self.ex.mt(t), self.ex.mt(s))
                {
                    self.dq.insert(p);
                }
                eq
            }
        }
    }
    fn unfold_guard_obs(&mut self, nm: u32, ctx: Uc, ln: U) -> RC<O<u64>> {
        let Some(decl) = self.g.gd(nm) else {
            return Ok(None);
        };
        let (id, hv_, el) = (decl.kind == Ek::Def, hv(decl), lp(decl).len());
        let ok = if T::IS_NOOP {
            guard_delta_unfold(id, hv_, el, ln)
        } else {
            let dn = self.dp(nm);
            guard_delta_unfold_observed(&mut self.obs, &dn, ctx, id, hv_, el, ln)
        }
        .map_err(|_| Cce::UniverseArityMismatch)?;
        Ok(ok.then_some(decl.value_expr).flatten())
    }
    fn validate_lps_and_intern(&mut self, nm: u32, rhs_opt: O<u64>) -> RC<E> {
        let d = self.g.gd(nm).ok_or(Cce::UnknownConst)?;
        let lpc = self.s.chk_lps(lp(d))?;
        let alw = &lp(d)[..lpc];
        if let Some(rhs) = rhs_opt {
            self.vlps(rhs, alw)?;
            self.ie(rhs, 0)
        } else {
            for v in once(d.type_expr).chain(d.value_expr) {
                self.vlps(v, alw)?;
            }
            self.ie(d.type_expr, 0)
        }
    }
    fn rwo_inst(&mut self, e: E, sp: O<(U, U)>, sv: E, d: U) -> RC<E> {
        match sp {
            Some((s, n)) => {
                let sl = self.ab[s..s + n].to_vec();
                self.rwo(e, Or::I(&sl), 0, d, &mut M::new())
            }
            None => self.rwo(e, Or::I(&[sv]), 0, d, &mut M::new()),
        }
    }
    fn mentions_ind_block(&mut self, e: E, inm: u32, mode: u8, ex_c: u32, d: U) -> RC<B> {
        let ind = self.indo(inm).ok_or(Cce::InvalidInd)?;
        let ib: S3 = ind.3.iter().copied().collect();
        let (tgts, iall) = if mode == 0 {
            (ib, None)
        } else {
            let mut b = if mode == 1 {
                ib.clone()
            } else {
                S::from([ex_c])
            };
            let ex = (mode == 2).then_some(&ib);
            for &sib in ind.3 {
                self.cbs(sib, ex, &mut b);
            }
            (b, Some(ind.3))
        };
        self.mnt(e, &tgts, iall, d)
    }
    fn finalize_axiom(&mut self, nm: u32) -> RC<Vs> {
        let d = self.g.gd(nm).ok_or(Cce::UnknownConst)?;
        let anm = self.dp(nm);
        let dig = self.g.tdig_id(nm).map_err(|_| Cce::ForbiddenAxiom)?;
        let (kn, ok) = cic_axiom_admission_flags(anm.as_bytes(), &dig);
        let vax = VerifiedPinnedAxiom::verify(anm, dig, kn, ok).map_err(|_| Cce::ForbiddenAxiom)?;
        let pay = self.s.ax_pay(vax.name().as_bytes(), vax.digest());
        self.rd(d, pay)
    }
    fn finalize_icr(&mut self, req: Cif) -> RC<Vs> {
        match req {
            Cif::Ind { nm, nsm, sm, hrec } => {
                let ind = self.indo(nm).ok_or(Cce::InvalidInd)?;
                let pay = self.s.admit_ind_payload(
                    nm,
                    ind.1,
                    ind.3,
                    ind.4.len(),
                    hv(ind.0),
                    ind.7,
                    ind.5,
                    self.isd(nm),
                    self.pnest(nm, ind.7),
                    nsm,
                    sm,
                    hrec,
                )?;
                self.rd(ind.0, pay)
            }
            Cif::Ctor { cnm, inm } => {
                let d = self.g.gd(cnm).ok_or(Cce::InvalidCtor)?;
                let (_, _, pay) = self.ctor_admit(cnm, inm)?;
                self.rd(d, pay)
            }
            Cif::Rec {
                rnm,
                tnm,
                tm,
                ipr,
                idnz,
                sub,
                c0_nf,
                prop_only,
            } => {
                let d = self.g.gd(rnm).ok_or(Cce::InvalidRec)?;
                let (po, pay) = self.rec_admit(rnm, tnm, tm, ipr, idnz, sub, c0_nf)?;
                if po != prop_only {
                    return Err(Cce::InvalidRec);
                }
                self.rd(d, pay)
            }
        }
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
            .map(|(i, s)| ch.s.ns[i].is_some_and(|n| vids.contains(&n)) && cic_pbi(&mut ch, s));
        let op = core::array::from_fn(|i| {
            bp[0]
                && bd
                    .lk(CIC_NAT_OP_NAMES[i])
                    .is_some_and(|n| vids.contains(&n))
                && cic_pno(&mut ch, i)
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
