#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).
use crate::{
    binary_delta_export::{
        compute_base_closure_blake3, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL,
        E_DELTA_FORBIDDEN_AXIOM, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE,
        MAX_DELTA_WIRE_BYTES,
    },
    option_b_dag::*,
    recipe::{
        define_coded_error, hash_len_str, hash_u64, impl_getters, pub_structs, sealed_record,
    },
};
use alloc::{
    collections::{BTreeMap as M, BTreeSet as S},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::{cmp::Ordering as Ord, iter::once};
use noble_pcc_elf_core::{
    dag_scc_core::{is_valid_struct_proj_target, validate_quot_eq_single_ctor},
    lean_kernel_arena_core::{HASHCONS_EMPTY_SLOT as H_EMP, HASHCONS_MIN_TABLE_CAP as H_MIN, *},
    lean_kernel_ind_core::{
        driver::{
            DefEqStepAction as DA, DefEqStepInput as DI, DriverCoreError as DCE,
            DriverDeclKind as Ddk, DriverQuotKind as Dqk, WhnfStepAction as WA,
            WhnfStepInput as WI, *,
        },
        IndCoreError as ICE, StrictPosOccurrence as Spo, *,
    },
    lean_kernel_level_core::{
        is_definitely_nonzero as vl_nz, level_leq as vl_leq, LeanKernelLevelError as KLE,
        LevelNodeKind as LK, *,
    },
    lean_kernel_whnf_core::{
        CoreNatBuiltinOp as Nbo, CoreQuotKind as Cqk, CoreReducibilityHint as Crh,
        WhnfCoreError as WCE, *,
    },
    tcb_parsers::export_dag_parse_core::check_export_dag_level_param_count_and_unique as chk_lps,
};
use ExportDecl as Ed;
use ExportDeclDetail as DD;
use ExportDeclKind as DK;
use ExportExpr as EE;
use ExportLevel as EL;
use ExportLit as ELit;
use ExportRecRule as ERr;
use ReducibilityHint as Rh;
macro_rules! req_k {
    ($c:expr, $k:expr, $m:expr) => {
        if !($c) {
            return kfail($k, $m);
        }
    };
}
macro_rules! rk {
    ($c:expr, $k:expr) => {
        if !($c) {
            return kf($k);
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
macro_rules! kcodes {
    ($($a:ident $(, $b:ident)? = $c:ident),* $(,)?) => {
        $(
            pub const $c: &str = stringify!($c);
            const $a: &str = $c;
            $(const $b: &str = $c;)?
        )*
    };
}
kcodes!(
    QU,
    E_UNK = E_KERNEL_UNKNOWN_CONST,
    QY,
    E_CYC = E_KERNEL_CYCLIC_DECL,
    QX = E_KERNEL_FORBIDDEN_AXIOM,
    QP = E_KERNEL_UNBOUND_LEVEL_PARAM,
    QL = E_KERNEL_LEVEL_ARITY_MISMATCH,
    QV = E_KERNEL_UNIVERSE_ARITY_MISMATCH,
    QT = E_KERNEL_TYPE_MISMATCH,
    QN = E_KERNEL_THEOREM_NOT_PROP,
    QS = E_KERNEL_NOT_A_TYPE,
    QF = E_KERNEL_NOT_A_FUNCTION,
    QJ = E_KERNEL_INVALID_PROJ,
    QE = E_KERNEL_ILLEGAL_PROP_ELIM,
    QZ = E_KERNEL_INVALID_NAT_LIT,
    QQ = E_KERNEL_INVALID_QUOT,
    QI,
    E_IND = E_KERNEL_INVALID_IND,
    QC,
    E_CTOR = E_KERNEL_INVALID_CTOR,
    QR,
    E_REC = E_KERNEL_INVALID_REC,
    QB = E_KERNEL_UNBOUND_BVAR,
    QK = E_KERNEL_FUEL_EXHAUSTED,
    QD,
    E_DEPTH = E_KERNEL_DEPTH_EXCEEDED,
    QA,
    E_ALLOC = E_KERNEL_ALLOC_EXCEEDED,
    QM,
    E_DLIM = E_KERNEL_DECL_LIMIT_EXCEEDED,
);
const _: () =
    assert!(AXIOM_BIT_PROPEXT == 1 && AXIOM_BIT_CLASSICAL_CHOICE == 2 && AXIOM_BIT_QUOT_SOUND == 4);
const NAT_OPS: [(&str, Nbo); 8] = [
    ("Nat.add", Nbo::Add),
    ("Nat.sub", Nbo::Sub),
    ("Nat.mul", Nbo::Mul),
    ("Nat.div", Nbo::Div),
    ("Nat.mod", Nbo::Mod),
    ("Nat.pow", Nbo::Pow),
    ("Nat.beq", Nbo::Beq),
    ("Nat.ble", Nbo::Ble),
];
type Ne = NoStdKernelError;
type R<T> = Result<T, Ne>;
type KRes<T> = R<T>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type IndB = (u32, EId, EId);
type Caches = [M<EId, EId>; 3];
type B3 = [u8; 32];
type Dag = ExportDag;
type Kl = KernelCheckLimits;
type Em = KernelEvalMode;
type Uc = DeltaUnfoldContext;
type Bcp = BaseEnvCheckpoint;
type Bcr<'a> = BaseCheckpointRoots<'a>;
type Dvp = DeltaVerifyPolicy;
type Bdr = BinaryDeltaKernelReport;
type Nkr = NoStdKernelReport;
type Vs = VerifiedDeclSummary;
type Mk = MemoCacheKind;
type Or<'s> = OffsetRewrite<'s>;
type Qk = QuotKind;
type Dcp<'a> = DeclCheckPayload<'a>;
type Kes<'a> = KernelEnvSource<'a>;
type Deo = DeltaEnvOverlay;
use NoOpUnfoldObserver as NoOp;
type EM = ExprMeta;
type DBS = DriverBudgetState;
type DL = DriverLimits;
type LN = LevelNode;
fn lp(d: &Ed) -> &[u32] {
    &d.level_params
}
fn hv(d: &Ed) -> bool {
    d.value_expr.is_some()
}
const fn memo_idx(k: Mk) -> usize {
    match k {
        Mk::ClosedWhnf => 0,
        Mk::CheckedType => 1,
        Mk::InferredType => 2,
    }
}
pub_structs! {
    #[derive(Copy)]
    pub struct KernelCheckLimits {
        max_steps: u64,
        max_depth: usize,
        max_expr_nodes: usize,
        max_decls: usize,
    }
    pub struct DeltaUnfoldEvent {
        decl_name: String,
        context: Uc,
    }
    pub struct DeltaVerifyPolicy {
        target_root: O<String>,
        expected_statement: O<OptionBNoStdExprAst>,
        max_wire_bytes: usize,
        limits: Kl,
    }
}
impl Kl {
    pub const fn default_nostd() -> Self {
        Self {
            max_steps: 4_000_000,
            max_depth: 256,
            max_expr_nodes: 500_000,
            max_decls: 50_000,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelEvalMode {
    Standard,
    PlainWayNoMemo,
}
impl Em {
    pub const fn uses_memos_and_fastpaths(self) -> bool {
        matches!(self, Self::Standard)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeltaUnfoldContext {
    Whnf,
    DefEqLeft,
    DefEqRight,
}
pub trait UnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: Uc);
}
impl<O: UnfoldObserver> UnfoldObserver for &mut O {
    const IS_NOOP: bool = O::IS_NOOP;
    fn on_delta_unfold(&mut self, d: &str, c: Uc) {
        (**self).on_delta_unfold(d, c);
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoOpUnfoldObserver;
impl UnfoldObserver for NoOpUnfoldObserver {
    const IS_NOOP: bool = true;
    fn on_delta_unfold(&mut self, _: &str, _: Uc) {}
}
sealed_record! {
    pub struct RecordingUnfoldObserver {
        ref events: V<DeltaUnfoldEvent> => [DeltaUnfoldEvent],
        copy max_events: usize,
        copy total_unfolds: u64,
        copy dropped_events: u64,
    }
}
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: usize) -> Self {
        Self {
            events: vec![],
            max_events,
            total_unfolds: 0,
            dropped_events: 0,
        }
    }
    pub fn unfolded_decl_names(&self) -> S<String> {
        self.events.iter().map(|ev| ev.decl_name.clone()).collect()
    }
}
impl UnfoldObserver for RecordingUnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, dn: &str, ctx: Uc) {
        self.total_unfolds = self.total_unfolds.saturating_add(1);
        if self.events.len() < self.max_events {
            self.events.push(DeltaUnfoldEvent {
                decl_name: dn.to_string(),
                context: ctx,
            });
        } else {
            self.dropped_events = self.dropped_events.saturating_add(1);
        }
    }
}
pub fn guard_delta_unfold_observed<O: UnfoldObserver>(
    o: &mut O,
    dn: &str,
    ctx: Uc,
    is_def: bool,
    has_val: bool,
    lps: usize,
    us: usize,
) -> Result<bool, WCE> {
    let sh = guard_delta_unfold(is_def, has_val, lps, us)?;
    if sh && !O::IS_NOOP {
        o.on_delta_unfold(dn, ctx);
    }
    Ok(sh)
}
define_coded_error!(NoStdKernelError);
pub(super) fn kerr(code: &'static str, msg: impl Into<String>) -> Ne {
    Ne::new(code, msg)
}
fn kfail<T>(code: &'static str, msg: impl Into<String>) -> R<T> {
    Err(kerr(code, msg))
}
fn kf<T>(c: &'static str) -> R<T> {
    Err(kerr(c, c))
}
trait KErrExt<T>: Sized {
    fn into_opt(self) -> O<T>;
    fn km(self, c: &'static str, m: &str) -> R<T> {
        self.into_opt().ok_or_else(|| kerr(c, m))
    }
    fn k(self, c: &'static str) -> R<T> {
        self.km(c, c)
    }
}
impl<T> KErrExt<T> for O<T> {
    fn into_opt(self) -> O<T> {
        self
    }
}
impl<T, E> KErrExt<T> for Result<T, E> {
    fn into_opt(self) -> O<T> {
        self.ok()
    }
}
fn to_us(v: u64, c: &'static str) -> R<usize> {
    usize::try_from(v).k(c)
}
sealed_record! {
    pub struct NoStdKernelReport {
        ref target_root: String => str,
        copy checked_decls: usize,
        copy checked_theorems: usize,
        copy checked_defs: usize,
        ref axioms_used: V<String> => [String],
        copy steps_used: u64,
        copy expr_nodes_allocated: usize,
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct LId(u32);
fn mle(err: KLE) -> Ne {
    let c = match err {
        KLE::FuelExhausted
        | KLE::DepthExceeded
        | KLE::InvalidLevelId
        | KLE::LevelDagCycle
        | KLE::OffsetOverflow => QD,
        _ => QY,
    };
    kerr(c, c)
}
fn lslot<'a, T>(b: O<&'a [T]>, d: &'a [T], id: u32) -> &'a T {
    let bl = b.map_or(0, <[T]>::len);
    match check_checkpoint_and_expr_bounds(bl, d.len(), id)
        .and_then(|t| resolve_layered_expr_slot(id, bl, t.saturating_sub(bl)))
    {
        Ok(ArenaSlotLocation::Base(i)) => b.map_or_else(|| &d[i], |x| &x[i]),
        Ok(ArenaSlotLocation::Delta(i)) => &d[i],
        Err(_) => &d[id as usize],
    }
}
struct FLA {
    n: V<LN>,
    i: M<LN, LId>,
}
struct LA<'b> {
    b: O<&'b FLA>,
    n: V<LN>,
    i: M<LN, LId>,
    m: usize,
}
impl<'b> LA<'b> {
    fn new(b: O<&'b FLA>, m: usize) -> Self {
        let z = level_node_zero();
        let (n, i) = if b.is_some() {
            (vec![], M::new())
        } else {
            (vec![z], M::from([(z, LId(0))]))
        };
        Self { b, n, i, m }
    }
    fn bs(&self) -> &[LN] {
        self.b.map_or(&[], |b| b.n.as_slice())
    }
    fn get(&self, id: LId) -> LN {
        *lslot(self.b.map(|b| b.n.as_slice()), &self.n, id.0)
    }
    fn al(&mut self, nd: LN) -> R<LId> {
        if let Some(&id) = self
            .b
            .and_then(|b| b.i.get(&nd))
            .or_else(|| self.i.get(&nd))
        {
            return Ok(id);
        }
        let id = check_arena_alloc_capacity(self.bs().len(), self.n.len(), self.m).k(QA)?;
        self.n.push(nd);
        self.i.insert(nd, LId(id));
        Ok(LId(id))
    }
    fn sc(&mut self, a: LId) -> R<LId> {
        self.al(level_node_succ(a.0))
    }
    fn pm(&mut self, p: u32) -> R<LId> {
        self.al(level_node_param(p))
    }
    fn off(&mut self, mut b: LId, o: u32) -> R<LId> {
        for _ in 0..o {
            b = self.sc(b)?;
        }
        Ok(b)
    }
    fn nz(&self, id: LId, d: usize) -> bool {
        vl_nz(self.bs(), &self.n, id.0, 65usize.saturating_sub(d) as u32).unwrap_or(false)
    }
    fn max(&mut self, a: LId, b: LId) -> R<LId> {
        use MaxReduction as M;
        match classify_max_rule(self.bs(), &self.n, a.0, b.0, 256).map_err(mle)? {
            M::First => Ok(a),
            M::Second => Ok(b),
            M::KeepMax => self.al(level_node_max(a.0, b.0)),
            M::ShiftCommon {
                base_a,
                rem_a,
                base_b,
                rem_b,
                common,
            } => {
                let (ar, br) = (self.off(LId(base_a), rem_a)?, self.off(LId(base_b), rem_b)?);
                let m = self.max(ar, br)?;
                self.off(m, common)
            }
        }
    }
    fn imax(&mut self, a: LId, b: LId) -> R<LId> {
        use IMaxReduction as I;
        match classify_imax_rule(self.bs(), &self.n, a.0, b.0, 256).map_err(mle)? {
            I::Zero => Ok(LId(0)),
            I::Second => Ok(b),
            I::MaxOfBoth => self.max(a, b),
            I::KeepIMax => self.al(level_node_imax(a.0, b.0)),
        }
    }
    fn ip(&self, id: LId, d: usize) -> O<u32> {
        let l = self;
        if d > 64 {
            return None;
        }
        let LN { kind, a, b } = l.get(id);
        match kind {
            LK::Zero | LK::Param => None,
            LK::Succ => l.ip(LId(a), d + 1),
            LK::Max => l.ip(LId(a), d + 1).or_else(|| l.ip(LId(b), d + 1)),
            LK::IMax => match l.get(LId(b)) {
                LN {
                    kind: LK::Param,
                    a: p,
                    b: _,
                } => Some(p),
                _ => l.ip(LId(b), d + 1).or_else(|| l.ip(LId(a), d + 1)),
            },
        }
    }
    fn leq(&mut self, a: LId, b: LId, bal: i64, d: usize) -> R<bool> {
        let l = self;
        rk!(d <= 96, QD);
        if a == b && bal >= 0 {
            return Ok(true);
        }
        if let Some(p) = l.ip(a, 0).or_else(|| l.ip(b, 0)) {
            let (a0, b0) = (
                l.inst(a, &[p], &[LId(0)], 0)?,
                l.inst(b, &[p], &[LId(0)], 0)?,
            );
            if !l.leq(a0, b0, bal, d + 1)? {
                return Ok(false);
            }
            let pn = l.pm(p)?;
            let sp = l.sc(pn)?;
            let (a1, b1) = (l.inst(a, &[p], &[sp], 0)?, l.inst(b, &[p], &[sp], 0)?);
            return l.leq(a1, b1, bal, d + 1);
        }
        vl_leq(
            l.bs(),
            &l.n,
            a.0,
            b.0,
            bal,
            97usize.saturating_sub(d) as u32,
        )
        .map_err(mle)
    }
    fn eq(&mut self, a: LId, b: LId) -> R<bool> {
        Ok(a == b || (self.leq(a, b, 0, 0)? && self.leq(b, a, 0, 0)?))
    }
    fn z(&mut self, a: LId) -> R<bool> {
        if self.ip(a, 0).is_none() {
            is_strict_prop_sort(self.bs(), &self.n, a.0, 97).map_err(mle)
        } else {
            self.eq(a, LId(0))
        }
    }
    fn inst(&mut self, id: LId, ps: &[u32], args: &[LId], d: usize) -> R<LId> {
        let l = self;
        rk!(ps.len() == args.len(), QV);
        if ps.is_empty() {
            return Ok(id);
        }
        rk!(d <= 128, QD);
        let LN { kind, a, b } = l.get(id);
        match kind {
            LK::Zero => Ok(id),
            LK::Param => Ok(ps.iter().position(|&p| p == a).map_or(id, |i| args[i])),
            LK::Succ => {
                let na = l.inst(LId(a), ps, args, d + 1)?;
                l.sc(na)
            }
            LK::Max | LK::IMax => {
                let (na, nb) = (
                    l.inst(LId(a), ps, args, d + 1)?,
                    l.inst(LId(b), ps, args, d + 1)?,
                );
                if matches!(kind, LK::Max) {
                    l.max(na, nb)
                } else {
                    l.imax(na, nb)
                }
            }
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct EId(u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KE {
    BVar(u32),
    FVar(u32),
    Sort(LId),
    Const(u32, V<LId>),
    App(EId, EId),
    Lam(EId, EId),
    Pi(EId, EId),
    Let(EId, EId, EId),
    Nat(String),
    Str(String),
    Proj(u32, u64, EId),
}
use KE::*;
const fn sm64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}
const fn mix(s: u64, v: u64) -> u64 {
    sm64(s ^ sm64(v))
}
fn hstr(seed: u64, s: &str) -> u64 {
    sm64(s.bytes().fold(mix(seed, s.len() as u64), |h, b| {
        h.wrapping_mul(0x1000_0000_01b3) ^ u64::from(b)
    }))
}
fn hke(e: &KE) -> u64 {
    match e {
        BVar(i) => mix(0x101, u64::from(*i)),
        FVar(i) => mix(0x202, u64::from(*i)),
        Sort(l) => mix(0x303, u64::from(l.0)),
        Const(n, us) => us
            .iter()
            .fold(mix(mix(0x404, u64::from(*n)), us.len() as u64), |h, u| {
                mix(h, u64::from(u.0))
            }),
        App(a, b) | Lam(a, b) | Pi(a, b) => mix(
            mix(
                match e {
                    App(_, _) => 0x505,
                    Lam(_, _) => 0x606,
                    _ => 0x707,
                },
                u64::from(a.0),
            ),
            u64::from(b.0),
        ),
        Let(t, v, b) => mix(
            mix(mix(0x808, u64::from(t.0)), u64::from(v.0)),
            u64::from(b.0),
        ),
        Nat(s) => hstr(0x909, s),
        Str(s) => hstr(0xa0a, s),
        Proj(tn, idx, s) => mix(mix(mix(0xb0b, u64::from(*tn)), *idx), u64::from(s.0)),
    }
}
fn chk_sent(idx: usize) -> R<u32> {
    rk!(idx < (H_EMP as usize), QA);
    Ok(idx as u32)
}
struct Hi(V<u32>);
impl Hi {
    fn new(cap: usize) -> Self {
        let len = if cap == 0 {
            0
        } else {
            cap.max(H_MIN).checked_next_power_of_two().unwrap_or(H_MIN)
        };
        Self(vec![H_EMP; len])
    }
    fn probe(s: &[u32], h: u64, mut f: impl FnMut(u32) -> R<O<EId>>) -> R<(usize, O<EId>)> {
        let (len, mut sl) = (s.len(), open_addr_initial_slot(h, s.len()).k(QA)?);
        for _ in 0..HASHCONS_MAX_PROBES.min(len) {
            let e = s[sl];
            if e == H_EMP {
                return Ok((sl, None));
            }
            if let Some(hit) = f(e)? {
                return Ok((sl, Some(hit)));
            }
            sl = open_addr_advance_slot(sl, len).k(QA)?;
        }
        kf(QA)
    }
    fn lk(&self, ns: &[EN], bl: usize, e: &KE, h: u64) -> R<O<EId>> {
        if self.0.is_empty() {
            return Ok(None);
        }
        Ok(Self::probe(&self.0, h, |ent| {
            let li = ent as usize;
            rk!(li < ns.len(), QA);
            Ok((ns[li].e == *e)
                .then(|| chk_sent(bl.checked_add(li).k(QA)?).map(EId))
                .transpose()?)
        })?
        .1)
    }
    fn res(&mut self, ns: &[EN], h: u64, max: usize) -> R<usize> {
        let sl = self.0.len();
        if open_addr_should_grow(ns.len(), sl) {
            let mc = max
                .saturating_mul(2)
                .max(H_MIN)
                .checked_next_power_of_two()
                .k(QA)?;
            let nc = if sl == 0 {
                H_MIN.min(mc)
            } else {
                sl.checked_mul(2).k(QA)?.min(mc)
            };
            rk!(nc > sl && ns.len() < nc, QA);
            let mut nxt = vec![H_EMP; nc];
            for (i, n) in ns.iter().enumerate() {
                let (v, s) = (chk_sent(i)?, Self::probe(&nxt, hke(&n.e), |_| Ok(None))?.0);
                nxt[s] = v;
            }
            self.0 = nxt;
        }
        Ok(Self::probe(&self.0, h, |_| Ok(None))?.0)
    }
}
struct EN {
    e: KE,
    m: EM,
}
struct FEA {
    nodes: V<EN>,
    it: Hi,
}
struct EA<'b> {
    b: O<&'b FEA>,
    nodes: V<EN>,
    it: Hi,
    m: usize,
}
impl<'b> EA<'b> {
    fn new(b: O<&'b FEA>, m: usize) -> Self {
        Self {
            b,
            nodes: V::with_capacity(if b.is_some() { 128 } else { 256 }),
            it: Hi::new(H_MIN),
            m,
        }
    }
    fn base_len(&self) -> usize {
        self.b.map_or(0, |b| b.nodes.len())
    }
    fn len(&self) -> usize {
        let bl = self.base_len();
        check_checkpoint_base_le_total(bl, self.nodes.len())
            .unwrap_or_else(|_| bl.saturating_add(self.nodes.len()))
    }
    fn nd(&self, id: EId) -> &EN {
        lslot(self.b.map(|b| b.nodes.as_slice()), &self.nodes, id.0)
    }
    fn mt(&self, id: EId) -> EM {
        self.nd(id).m
    }
    fn get(&self, id: EId) -> &KE {
        &self.nd(id).e
    }
    fn al(&mut self, e: KE) -> R<EId> {
        use ExprNodeKind as NK;
        let (s, h) = (self, hke(&e));
        if let Some(b) = s.b {
            if let Some(x) = b.it.lk(&b.nodes, 0, &e, h)? {
                return Ok(x);
            }
        }
        let (bl, max) = (s.base_len(), s.m);
        if let Some(x) = s.it.lk(&s.nodes, bl, &e, h)? {
            return Ok(x);
        }
        let id = check_arena_alloc_capacity(bl, s.nodes.len(), max).k(QA)?;
        let li = chk_sent(s.nodes.len())?;
        rk!(id != H_EMP, QA);
        let z = EM {
            loose_bvar_range: 0,
            has_fvar: false,
        };
        let (mut bv, mut c1, mut c2, mut c3) = (0, z, z, z);
        let k = match &e {
            BVar(i) => {
                bv = *i;
                NK::BVar
            }
            FVar(_) => NK::FVar,
            Sort(_) => NK::Sort,
            Const(_, _) => NK::Const,
            Nat(_) => NK::LitNat,
            Str(_) => NK::LitStr,
            App(a, b) | Lam(a, b) | Pi(a, b) => {
                (c1, c2) = (s.mt(*a), s.mt(*b));
                match e {
                    App(_, _) => NK::App,
                    Lam(_, _) => NK::Lam,
                    _ => NK::ForallE,
                }
            }
            Let(t, v, b) => {
                (c1, c2, c3) = (s.mt(*t), s.mt(*v), s.mt(*b));
                NK::LetE
            }
            Proj(_, _, x) => {
                c1 = s.mt(*x);
                NK::Proj
            }
        };
        let m = compute_expr_meta(k, bv, c1, c2, c3).k(QA)?;
        let sl = s.it.res(&s.nodes, h, max)?;
        s.nodes.push(EN { e, m });
        s.it.0[sl] = li;
        Ok(EId(id))
    }
}
#[derive(Clone, Copy)]
struct LD {
    id: u32,
    ty: EId,
    val: O<EId>,
}
fn is_cnat(s: &str) -> bool {
    is_canonical_decimal_nat_bytes(s.as_bytes())
}
const D_NBIT: u32 = 1u32 << 31;
const D_IBIT: u64 = 1u64 << 63;
fn split_dsegs(s: &str) -> V<(u8, &str, u64)> {
    if s.is_empty() {
        vec![]
    } else {
        s.split('.')
            .map(|seg| {
                seg.strip_prefix('#')
                    .filter(|n| is_cnat(n))
                    .and_then(|n| n.parse::<u64>().ok())
                    .map_or((1, seg, 0), |v| (2, "", v))
            })
            .collect()
    }
}
#[derive(Clone, Copy)]
enum KernelEnvSource<'a> {
    Full(&'a Dag),
    Delta(&'a Bcp, &'a Deo),
}
impl<'a> Kes<'a> {
    fn delta(self) -> O<(&'a Bcp, &'a Deo)> {
        match self {
            Self::Full(_) => None,
            Self::Delta(cp, ov) => Some((cp, ov)),
        }
    }
    fn bd(self) -> &'a Dag {
        match self {
            Self::Full(d) => d,
            Self::Delta(cp, _) => &cp.bd,
        }
    }
    fn di(self, id: u64) -> O<(&'a Deo, usize)> {
        let (_, ov) = self.delta().filter(|_| (id & D_IBIT) != 0)?;
        Some((ov, usize::try_from(id & !D_IBIT).ok()?))
    }
    fn bo<T>(
        self,
        n: u32,
        f: impl FnOnce(&'a Deo) -> O<T>,
        g: impl FnOnce(&'a Dag) -> O<T>,
    ) -> O<T> {
        match self.delta() {
            None => g(self.bd()),
            Some((cp, ov)) => f(ov).or_else(|| cp.vids.contains(&n).then(|| g(&cp.bd)).flatten()),
        }
    }
    fn dname(self, n: u32) -> O<&'a str> {
        let (_, ov) = self.delta().filter(|_| (n & D_NBIT) != 0)?;
        Some(ov.ns.get((n & !D_NBIT) as usize).map_or("", String::as_str))
    }
    fn ge(self, id: u64) -> O<&'a EE> {
        self.di(id)
            .map_or_else(|| self.bd().get_expr(id), |(ov, i)| ov.ex.get(i))
    }
    fn gd(self, n: u32) -> O<&'a Ed> {
        self.bo(n, |ov| ov.ds.get(&n), |bd| bd.get_decl(n))
    }
    fn pin_nest(self, n: u32) -> bool {
        self.delta()
            .is_none_or(|(cp, ov)| !ov.ds.contains_key(&n) && cp.vids.contains(&n))
            && self.bd().is_pinned_lean435_nested_decl(n)
    }
    fn deps(self, r: u64, d: &mut S<u32>) -> R<()> {
        cdeps_k(&self, [r], false, d)
    }
    fn tdig_id(self, id: u32) -> R<B3> {
        Ok(tdig_env(
            &self,
            id,
            &mut ExportDeclDigestCtx::new(),
            &mut M::new(),
            &mut M::new(),
            0,
            false,
        )
        .map_err(|e| kerr(QU, e.message))?
        .0)
    }
    fn tdig_str(self, nm: &str) -> O<B3> {
        self.lk(nm).and_then(|id| self.tdig_id(id).ok())
    }
}
impl EV for Kes<'_> {
    fn lv(&self, id: u64) -> O<EL> {
        self.di(id)
            .map_or_else(|| self.bd().get_level(id), |(ov, i)| ov.lv.get(i).copied())
    }
    fn ex(&self, id: u64) -> O<&EE> {
        self.ge(id)
    }
    fn dc(&self, n: u32) -> O<&Ed> {
        self.gd(n)
    }
    fn sb(&self, n: u32) -> O<&[u32]> {
        self.bo(
            n,
            |ov| ov.sibs.get(&n).map(V::as_slice),
            |bd| bd.inductive_siblings(n),
        )
    }
    fn nm(&self, n: u32, e: &str) -> bool {
        self.dname(n).map_or_else(|| self.bd().nm(n, e), |s| s == e)
    }
    fn lk(&self, d: &str) -> O<u32> {
        match self.delta() {
            None => self.bd().lk(d),
            Some((cp, ov)) => cp.lk_disp(d).or_else(|| ov.by_d.get(d).copied()),
        }
    }
    fn dp(&self, n: u32) -> String {
        self.dname(n)
            .map_or_else(|| self.bd().dp(n), ToString::to_string)
    }
    fn hn(&self, n: u32, h: &mut blake3::Hasher) {
        if let Some(d) = self.dname(n) {
            let ss = split_dsegs(d);
            hash_u64(h, ss.len() as u64);
            for (k, s, v) in ss {
                h.update(&[k]);
                if k == 2 {
                    hash_u64(h, v);
                } else {
                    hash_len_str(h, s);
                }
            }
            return;
        }
        self.bd().hn(n, h);
    }
    fn cn(&self, a: u32, b: u32) -> Ord {
        if a == b {
            return Ord::Equal;
        }
        if self.delta().is_none() || ((a | b) & D_NBIT) == 0 {
            return self.bd().cn(a, b);
        }
        let (da, db) = (self.dp(a), self.dp(b));
        let (sa, sb) = (split_dsegs(&da), split_dsegs(&db));
        for (&(ka, xa, na), &(kb, xb, nb)) in sa.iter().zip(&sb) {
            let o = cmp_seg(ka, xa, na, kb, xb, nb);
            if o != Ord::Equal {
                return o;
            }
        }
        sa.len().cmp(&sb.len())
    }
    fn ed(&self, id: u64) -> O<B3> {
        (self.delta().is_none() || (id & D_IBIT) == 0)
            .then(|| self.bd().expr_merkle_digest(id).ok())
            .flatten()
    }
}
struct DeltaEnvOverlay {
    ns: V<String>,
    by_d: M<String, u32>,
    lv: V<EL>,
    ex: V<EE>,
    ds: M<u32, Ed>,
    ord: V<u32>,
    sibs: M<u32, V<u32>>,
}
struct KC<'a, O_: UnfoldObserver = NoOp> {
    g: Kes<'a>,
    l: Kl,
    em: Em,
    obs: O_,
    st: u64,
    lv: LA<'a>,
    ex: EA<'a>,
    blm: O<&'a M<u64, LId>>,
    bem: O<&'a M<u64, EId>>,
    lm: M<u64, LId>,
    emp: M<u64, EId>,
    lc: V<LD>,
    nfv: u32,
    bc: O<&'a Caches>,
    cc: Caches,
    dc: Caches,
    dq: S<(EId, EId)>,
    ns: [O<u32>; 6],
    bp: [O<bool>; 2],
    op: [O<bool>; 8],
    ep: u64,
    bep: u64,
}
#[derive(Clone, Copy)]
enum OffsetRewrite<'s> {
    I(&'s [EId]),
    A(u32),
}
#[derive(Clone, Copy)]
struct IR<'a> {
    d: &'a Ed,
    np: u64,
    ni: u64,
    all: &'a [u32],
    cs: &'a [u32],
    rec: bool,
    refl: bool,
    nn: u64,
}
struct CR<'a> {
    d: &'a Ed,
    ind: u32,
    ci: u64,
    np: u64,
    nf: u64,
}
fn lk_ec<X: Copy>(b: O<&M<u64, X>>, d: &M<u64, X>, id: u64) -> O<X> {
    ((id & D_IBIT) == 0)
        .then(|| b.and_then(|m| m.get(&id).copied()))
        .flatten()
        .or_else(|| d.get(&id).copied())
}
fn is_st(i: &IR<'_>) -> bool {
    is_valid_struct_proj_target(i.rec, i.ni, i.cs.len(), i.all.len(), i.nn)
}
fn ostep(e: EId, ok: bool, c: O<EId>) -> (EId, bool) {
    c.filter(|_| ok).map_or((e, false), |v| (v, true))
}
impl<'a, U: UnfoldObserver> KC<'a, U> {
    fn new(g: Kes<'a>, l: Kl, em: Em, obs: U, cp: O<&'a Bcp>, ov: usize) -> Self {
        let (bep, ep) = cp.map_or((0, 1), |c| {
            let b = c.closure_blake3;
            let be = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
            (be, be ^ (ov as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1)
        });
        let ns = [
            "Nat",
            "Nat.zero",
            "Nat.succ",
            "String",
            "Bool.true",
            "Bool.false",
        ]
        .map(|s| g.lk(s));
        Self {
            g,
            l,
            em,
            obs,
            st: 0,
            lv: LA::new(cp.map(|c| &c.lv), l.max_expr_nodes),
            ex: EA::new(cp.map(|c| &c.ex), l.max_expr_nodes),
            blm: cp.map(|c| &c.lm),
            bem: cp.map(|c| &c.em),
            lm: M::new(),
            emp: M::new(),
            lc: V::with_capacity(64),
            nfv: 1,
            bc: cp.filter(|_| em.uses_memos_and_fastpaths()).map(|c| &c.cc),
            cc: Default::default(),
            dc: Default::default(),
            dq: S::new(),
            ns,
            bp: cp.map_or([None; 2], |c| c.bp.map(|v| v.then_some(true))),
            op: cp.map_or([None; 8], |c| c.op.map(|v| v.then_some(true))),
            ep,
            bep,
        }
    }
    fn fast(&self) -> bool {
        self.em.uses_memos_and_fastpaths()
    }
    fn get(&self, id: EId) -> &KE {
        self.ex.get(id)
    }
    fn gc(&self, id: EId) -> KE {
        self.get(id).clone()
    }
    fn cnst(&self, id: EId) -> O<(u32, V<LId>)> {
        match self.get(id) {
            Const(n, us) => Some((*n, us.clone())),
            _ => None,
        }
    }
    fn al(&mut self, e: KE) -> R<EId> {
        self.ex.al(e)
    }
    fn ap(&mut self, f: EId, a: EId) -> R<EId> {
        self.al(App(f, a))
    }
    fn aps(&mut self, f: EId, a: &[EId]) -> R<EId> {
        a.iter().try_fold(f, |o, &x| self.ap(o, x))
    }
    fn ap1(&mut self, f: EId, a: &[EId], l: EId) -> R<EId> {
        let r = self.aps(f, a)?;
        self.ap(r, l)
    }
    fn cn(&mut self, n: u32, us: V<LId>) -> R<EId> {
        self.al(Const(n, us))
    }
    fn cna(&mut self, n: u32, us: V<LId>, a: &[EId]) -> R<EId> {
        let c = self.cn(n, us)?;
        self.aps(c, a)
    }
    fn sr(&mut self, l: LId) -> R<EId> {
        self.al(Sort(l))
    }
    fn pj(&mut self, tn: u32, i: u64, s: EId) -> R<EId> {
        self.al(Proj(tn, i, s))
    }
    fn dp(&self, n: u32) -> String {
        self.g.dp(n)
    }
    fn dc(&self, mut e: EId) -> (EId, V<EId>) {
        let mut a = vec![];
        while let App(f, x) = *self.get(e) {
            a.push(x);
            e = f;
        }
        a.reverse();
        (e, a)
    }
    fn loc(&self, id: u32) -> O<LD> {
        self.lc.iter().rev().find(|ld| ld.id == id).copied()
    }
    fn ck(&self, e: EId, k: Mk, ep: u64) -> ClosedTermCacheKey {
        ClosedTermCacheKey {
            env_epoch: ep,
            univ_context_hash: 0,
            expr_id: e.0,
            kind: k,
        }
    }
    fn indo(&self, n: u32) -> O<IR<'a>> {
        let d = self.g.gd(n)?;
        match d.detail {
            DD::Ind {
                num_params: np,
                num_indices: ni,
                ref all,
                ctors: ref cs,
                is_rec: rec,
                is_reflexive: refl,
                num_nested: nn,
            } => Some(IR {
                d,
                np,
                ni,
                all,
                cs,
                rec,
                refl,
                nn,
            }),
            _ => None,
        }
    }
    fn ctoro(&self, n: u32) -> O<CR<'a>> {
        let d = self.g.gd(n)?;
        let (ind, ci, np, nf) = d.detail.as_ctor()?;
        Some(CR { d, ind, ci, np, nf })
    }
    fn ind(&self, n: u32, c: &'static str) -> R<IR<'a>> {
        self.indo(n).k(c)
    }
    fn bud(&self) -> DBS {
        DBS {
            steps: self.st,
            max_steps: self.l.max_steps,
            max_depth: self.l.max_depth,
        }
    }
    fn axc(&self) -> &'static str {
        if self.g.delta().is_some() {
            E_DELTA_FORBIDDEN_AXIOM
        } else {
            QX
        }
    }
    fn isd(&self, n: u32) -> bool {
        self.g.delta().is_some_and(|(_, ov)| ov.ds.contains_key(&n))
    }
    fn mdrv(&self, e: DCE) -> Ne {
        mdrv_err(e, &self.l, self.axc(), false)
    }
    fn drv<T>(&mut self, r: Result<(DBS, T), DCE>) -> R<T> {
        let (nb, v) = r.map_err(|e| self.mdrv(e))?;
        self.st = nb.steps;
        Ok(v)
    }
    fn stp(&mut self) -> R<()> {
        self.st = consume_fuel(self.st, self.l.max_steps).k(QK)?;
        Ok(())
    }
    fn chkd(&self, d: usize) -> R<()> {
        check_depth_bound(d, self.l.max_depth).k(QD)
    }
    fn sd(&mut self, d: usize) -> R<()> {
        self.chkd(d)?;
        self.stp()
    }
    fn cbud(&mut self, d: usize) -> R<()> {
        let r = check_driver_depth_and_step(self.bud(), d).map(|b| (b, ()));
        self.drv(r)
    }
    fn lcm(&self, e: EId, k: Mk) -> O<EId> {
        if !self.fast() {
            return None;
        }
        let EM {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = self.ex.mt(e);
        if !is_expr_closed_for_memo(lbr, fv) {
            return None;
        }
        let (q, ix) = (self.ck(e, k, self.ep), memo_idx(k));
        [
            (Some(&self.cc[ix]), self.ep, false),
            (self.bc.map(|b| &b[ix]), self.bep, true),
        ]
        .into_iter()
        .find_map(|(m, ep, ab)| {
            m.and_then(|mp| mp.get(&e).copied())
                .filter(|_| decide_memo_lookup(self.ck(e, k, ep), q, lbr, fv, ab, self.bep))
        })
    }
    fn pbi(&mut self, s: bool) -> bool {
        let i = usize::from(s);
        if let Some(c) = self.bp[i] {
            return c;
        }
        let (nm, cs, rec, dot, vf): (O<u32>, usize, bool, &str, fn(bool, &B3) -> bool) = if s {
            (self.ns[3], 1, false, "String", verify_pinned_string_digest)
        } else {
            (self.ns[0], 2, true, "Nat", verify_pinned_nat_digest)
        };
        let sok = nm.and_then(|id| self.indo(id)).is_some_and(|x| {
            (
                lp(x.d).is_empty(),
                x.np,
                x.ni,
                x.refl,
                x.nn,
                x.cs.len(),
                x.rec,
            ) == (true, 0, 0, false, 0, cs, rec)
        });
        let ok = self.g.tdig_str(dot).is_some_and(|d| vf(sok, &d));
        self.bp[i] = Some(ok);
        ok
    }
    fn pno(&mut self, oi: usize) -> bool {
        if !self.pbi(false) {
            return false;
        }
        if let Some(c) = self.op[oi] {
            return c;
        }
        let ok = self
            .g
            .tdig_str(NAT_OPS[oi].0)
            .is_some_and(|d| verify_pinned_nat_op_digest(oi as u8, true, &d));
        self.op[oi] = Some(ok);
        ok
    }
    fn il(&mut self, eid: u64, alw: O<&S<u32>>, d: usize) -> R<LId> {
        let c = self;
        c.sd(d)?;
        if alw.is_none() {
            if let Some(k) = lk_ec(c.blm, &c.lm, eid) {
                return Ok(k);
            }
        }
        let (raw, nd) = (c.g.lv(eid).k(QU)?, d + 1);
        let kid = match raw {
            EL::Zero => LId(0),
            EL::Succ(a) => {
                let ka = c.il(a, alw, nd)?;
                c.lv.sc(ka)?
            }
            EL::Max(a, b) | EL::IMax(a, b) => {
                let (ka, kb) = (c.il(a, alw, nd)?, c.il(b, alw, nd)?);
                if matches!(raw, EL::Max(_, _)) {
                    c.lv.max(ka, kb)?
                } else {
                    c.lv.imax(ka, kb)?
                }
            }
            EL::Param(nm) => {
                rk!(alw.is_none_or(|a| a.contains(&nm)), QP);
                c.lv.pm(nm)?
            }
        };
        if alw.is_none() {
            c.lm.insert(eid, kid);
        }
        Ok(kid)
    }
    fn vlps(&mut self, r: u64, alw: &S<u32>) -> R<()> {
        let (mut st, mut vis) = (vec![r], S::new());
        while let Some(id) = st.pop() {
            if !vis.insert(id) {
                continue;
            }
            self.stp()?;
            let e = self.g.ge(id).k(QU)?;
            match e {
                EE::Sort(l) => {
                    self.il(*l, Some(alw), 0)?;
                }
                EE::Const { name: _, us } => {
                    us.iter()
                        .try_for_each(|&u| self.il(u, Some(alw), 0).map(|_| ()))?;
                }
                EE::Lit(ELit::NatVal(s)) if !is_cnat(s) => return kfail(QZ, "bad natVal"),
                _ => push_ekids(e, &mut st),
            }
        }
        Ok(())
    }
    fn ie(&mut self, eid: u64, d: usize) -> R<EId> {
        let c = self;
        c.sd(d)?;
        if let Some(k) = lk_ec(c.bem, &c.emp, eid) {
            return Ok(k);
        }
        let (expr, nd) = (c.g.ge(eid).k(QU)?, d + 1);
        let kid = if let Some((k, a, b)) = expr.bin() {
            let (x, y) = (c.ie(a, nd)?, c.ie(b, nd)?);
            c.al(match k {
                0 => App(x, y),
                1 => Lam(x, y),
                _ => Pi(x, y),
            })?
        } else if let Some((ty, val, body)) = expr.as_let() {
            let (t, v, b) = (c.ie(ty, nd)?, c.ie(val, nd)?, c.ie(body, nd)?);
            c.al(Let(t, v, b))?
        } else {
            match expr {
                EE::MData { inner } => c.ie(*inner, nd)?,
                EE::BVar(i) => c.al(BVar(u32::try_from(*i).k(QB)?))?,
                EE::Sort(l) => {
                    let kl = c.il(*l, None, nd)?;
                    c.sr(kl)?
                }
                EE::Const { name, us } => {
                    let kus = us.iter().map(|&u| c.il(u, None, nd)).collect::<R<V<_>>>()?;
                    c.cn(*name, kus)?
                }
                EE::Lit(ELit::NatVal(s)) => {
                    req_k!(is_cnat(s), QZ, "bad natVal");
                    c.al(Nat(s.clone()))?
                }
                EE::Lit(ELit::StrVal(s)) => c.al(Str(s.clone()))?,
                EE::Proj {
                    type_name: tn,
                    idx,
                    struct_expr: se,
                } => {
                    let ks = c.ie(*se, nd)?;
                    c.pj(*tn, *idx, ks)?
                }
                _ => unreachable!(),
            }
        };
        c.emp.insert(eid, kid);
        Ok(kid)
    }
    fn i1(&mut self, e: EId, v: EId) -> R<EId> {
        self.rwo(e, Or::I(&[v]), 0, 0, &mut M::new())
    }
    fn a1(&mut self, e: EId, fid: u32, d: usize) -> R<EId> {
        self.rwo(e, Or::A(fid), 0, d, &mut M::new())
    }
    fn reb(&mut self, o: EId, k: KE, mut f: impl FnMut(&mut Self, EId, bool) -> R<EId>) -> R<EId> {
        match k {
            App(a, b) | Lam(a, b) | Pi(a, b) => {
                let (na, nb) = (f(self, a, false)?, f(self, b, !matches!(k, App(_, _)))?);
                if (na, nb) == (a, b) {
                    return Ok(o);
                }
                self.al(match k {
                    App(_, _) => App(na, nb),
                    Lam(_, _) => Lam(na, nb),
                    _ => Pi(na, nb),
                })
            }
            Let(t, v, b) => {
                let (nt, nv, nb) = (f(self, t, false)?, f(self, v, false)?, f(self, b, true)?);
                if (nt, nv, nb) == (t, v, b) {
                    Ok(o)
                } else {
                    self.al(Let(nt, nv, nb))
                }
            }
            Proj(tn, i, s) => {
                let ns = f(self, s, false)?;
                if ns == s {
                    Ok(o)
                } else {
                    self.pj(tn, i, ns)
                }
            }
            _ => Ok(o),
        }
    }
    fn rwo(
        &mut self,
        e: EId,
        m: Or<'_>,
        off: u32,
        d: usize,
        memo: &mut M<(EId, u32), EId>,
    ) -> R<EId> {
        use SubstBVarAction as A;
        let c = self;
        let EM {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = c.ex.mt(e);
        if c.fast() {
            if match m {
                Or::I(s) => can_skip_instantiate(lbr, off, s.len()),
                Or::A(_) => can_skip_abstract_fvar(fv, lbr, off),
            } {
                return Ok(e);
            }
            if let Some(&x) = memo.get(&(e, off)) {
                return Ok(x);
            }
        } else if matches!(m, Or::I(s) if s.is_empty()) {
            return Ok(e);
        }
        c.cbud(d)?;
        let nd = d + 1;
        let res = match c.gc(e) {
            BVar(i) => match m {
                Or::I(s) => match classify_instantiate_rev_bvar(i, off, s.len()).k(QA)? {
                    A::KeepBound => {
                        check_bvar_within_depth(i, off).k(QB)?;
                        e
                    }
                    A::ReplaceWithSubst { subst_pos: p } => s[p],
                    A::ShiftDown { new_idx: n } => c.al(BVar(n))?,
                },
                Or::A(_) => {
                    let sh = shift_bvar_up_for_abstract(i, off).k(QA)?;
                    if sh == i {
                        e
                    } else {
                        c.al(BVar(sh))?
                    }
                }
            },
            FVar(id) => match m {
                Or::A(fid) if id == fid => c.al(BVar(off))?,
                _ => e,
            },
            o => c.reb(e, o, |c, ch, bump| {
                let no = if bump {
                    checked_next_binder_offset(off).k(QD)?
                } else {
                    off
                };
                c.rwo(ch, m, no, nd, memo)
            })?,
        };
        if c.fast() && memo.len() < 65_536 {
            memo.insert((e, off), res);
        }
        Ok(res)
    }
    fn ilv(&mut self, e: EId, ps: &[u32], args: &[LId], d: usize) -> R<EId> {
        let c = self;
        rk!(ps.len() == args.len(), QV);
        if ps.is_empty() {
            return Ok(e);
        }
        c.sd(d)?;
        let nd = d + 1;
        match c.gc(e) {
            Sort(l) => {
                let nl = c.lv.inst(l, ps, args, 0)?;
                if nl == l {
                    Ok(e)
                } else {
                    c.sr(nl)
                }
            }
            Const(nm, us) => {
                let (mut ch, mut nus) = (false, V::with_capacity(us.len()));
                for u in us {
                    let nu = c.lv.inst(u, ps, args, 0)?;
                    ch |= nu != u;
                    nus.push(nu);
                }
                if !ch {
                    Ok(e)
                } else {
                    c.cn(nm, nus)
                }
            }
            o => c.reb(e, o, |c, ch, _| c.ilv(ch, ps, args, nd)),
        }
    }
    fn pl(&mut self, ty: EId) -> R<(u32, EId)> {
        self.ploc(ty, None)
    }
    fn ie0(&mut self, id: u64) -> R<EId> {
        self.ie(id, 0)
    }
    fn wh0(&mut self, e: EId) -> R<EId> {
        self.wh(e, 0)
    }
    fn es0(&mut self, e: EId) -> R<LId> {
        self.esort(e, 0)
    }
    fn m0(&mut self, e: EId, t: &S<u32>) -> R<bool> {
        self.mnt(e, t, None, 0)
    }
    fn dq0(&mut self, a: EId, b: EId) -> R<bool> {
        self.deq(a, b, 0)
    }
    fn lbr(&self, e: EId) -> u32 {
        self.ex.mt(e).loose_bvar_range
    }
    fn ploc(&mut self, ty: EId, val: O<EId>) -> R<(u32, EId)> {
        let id = self.nfv;
        self.nfv = self.nfv.checked_add(1).k(QA)?;
        self.lc.push(LD { id, ty, val });
        Ok((id, self.al(FVar(id))?))
    }
    fn svd<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let n = self.lc.len();
        let r = f(self);
        self.lc.truncate(n);
        r
    }
    fn wloc<T>(
        &mut self,
        ty: EId,
        val: O<EId>,
        f: impl FnOnce(&mut Self, u32, EId) -> R<T>,
    ) -> R<T> {
        self.svd(|c| {
            let (fid, fv) = c.ploc(ty, val)?;
            f(c, fid, fv)
        })
    }
    fn opi(&mut self, cur: EId, c: &'static str, d: usize) -> R<(EId, EId)> {
        let w = self.wh(cur, d)?;
        match *self.get(w) {
            Pi(t, b) => Ok((t, b)),
            _ => kf(c),
        }
    }
    fn alps(&mut self, lps: &[u32]) -> R<V<LId>> {
        lps.iter().map(|&lp| self.lv.pm(lp)).collect()
    }
    fn enat(&mut self, e: EId, d: usize) -> R<O<u128>> {
        let w = self.wh(e, d + 1)?;
        match self.gc(w) {
            Nat(s) => Ok(is_cnat(&s).then(|| s.parse::<u128>().ok()).flatten()),
            Const(n, us) if us.is_empty() && Some(n) == self.ns[1] => Ok(Some(0)),
            App(f, a) if matches!(self.get(f), Const(n, us) if us.is_empty() && Some(*n) == self.ns[2]) => {
                Ok(self.enat(a, d + 1)?.and_then(|n| n.checked_add(1)))
            }
            _ => Ok(None),
        }
    }
    fn rnop(&mut self, nm: u32, a: &[EId], d: usize) -> R<O<EId>> {
        let oi = on!((a.len() == 2)
            .then(|| NAT_OPS.iter().position(|&(x, _)| self.g.nm(nm, x)))
            .flatten());
        if !self.pno(oi) {
            return Ok(None);
        }
        let (x, y) = (on!(self.enat(a[0], d + 1)?), on!(self.enat(a[1], d + 1)?));
        match eval_pinned_nat_builtin(NAT_OPS[oi].1, true, x, y) {
            NatBuiltinOutcome::BoolVal(fl) => self.ns[if fl { 4 } else { 5 }]
                .map(|n| self.cn(n, vec![]))
                .transpose(),
            NatBuiltinOutcome::NatVal(v) => Ok(Some(self.al(Nat(v.to_string()))?)),
            NatBuiltinOutcome::FallbackToCic => Ok(None),
        }
    }
    fn enlit(&mut self, e: EId) -> R<O<EId>> {
        let Nat(s) = self.gc(e) else {
            return Ok(None);
        };
        let c = is_cnat(&s);
        match guard_nat_lit_expand(c, c && self.pbi(false)) {
            Err(_) => return kfail(QZ, "bad natVal"),
            Ok(false) => return Ok(None),
            Ok(true) => {}
        }
        if s == "0" {
            return self.ns[1].map(|z| self.cn(z, vec![])).transpose();
        }
        let sc = on!(self.ns[2]);
        let mut bs = s.into_bytes();
        let mut i = bs.len();
        while i > 0 {
            i -= 1;
            if bs[i] > b'0' {
                bs[i] -= 1;
                break;
            }
            bs[i] = b'9';
        }
        let pr = on!(String::from_utf8(if bs.len() > 1 && bs[0] == b'0' {
            bs[1..].to_vec()
        } else {
            bs
        })
        .ok());
        let (se, pe) = (self.cn(sc, vec![])?, self.al(Nat(pr))?);
        Ok(Some(self.ap(se, pe)?))
    }
    fn esct(&mut self, inm: u32, maj: EId, d: usize) -> R<O<EId>> {
        let ind = on!(self.indo(inm));
        let st = is_st(&ind);
        let c = on!(st.then(|| self.ctoro(ind.cs[0])).flatten());
        let mw = self.iw(maj, false, d + 1)?;
        let (mp, (th, ta)) = (self.iprop(mw, d)?, self.dc(mw));
        let (ti, tus) = on!(self.cnst(th));
        if !guard_struct_eta_expand(st, mp, ti == inm, ta.len(), ind.np) {
            return Ok(None);
        }
        let mut r = self.cna(ind.cs[0], tus, &ta)?;
        for i in 0..c.nf {
            let p = self.pj(inm, i, maj)?;
            r = self.ap(r, p)?;
        }
        Ok(Some(r))
    }
    fn arr(&mut self, rd: &'a Ed, rhs: u64, us: &[LId], sl: [&[EId]; 3], d: usize) -> R<EId> {
        let rr = self.ie(rhs, d)?;
        let r = self.ilv(rr, lp(rd), us, d)?;
        sl.into_iter().try_fold(r, |o, xs| self.aps(o, xs))
    }
    fn rrec(&mut self, rd: &'a Ed, us: &[LId], a: &[EId], d: usize) -> R<O<EId>> {
        let c = self;
        let DD::Rec {
            ref all,
            num_params: np,
            num_indices: ni,
            num_motives: nm,
            num_minors: nmin,
            ref rules,
            k,
        } = rd.detail
        else {
            return Ok(None);
        };
        let Some(RecReductionLayout {
            pm_end: pe,
            major_idx: mi,
            tail_start: ts,
        }) = compute_rec_reduction_layout(np, nm, nmin, ni, a.len(), lp(rd).len(), us.len())
            .k(QV)?
        else {
            return Ok(None);
        };
        let vm = check_inductive_recursor_major_bounds(np, nm, nmin, ni, a.len()).k(QR)?;
        rk!(vm == mi, QR);
        let (mraw, nd) = (a[vm], d + 1);
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let mw = c.iw(mraw, false, nd)?;
            if let Some((inm, ius)) = c.cnst(c.dc(mw).0) {
                if inm == all[0]
                    && c.g
                        .gd(rules[0].ctor)
                        .is_some_and(|cd| lp(cd).len() == ius.len())
                {
                    let ca = c.cna(rules[0].ctor, ius, &a[..np as usize])?;
                    let ct = c.inf(ca, false, nd)?;
                    if guard_k_like_reduction(k, 1, 0, 1, true, true, c.deq(ct, mw, nd)?) {
                        return Ok(Some(c.arr(
                            rd,
                            rules[0].rhs,
                            us,
                            [&a[..pe], &[], &a[ts..]],
                            nd,
                        )?));
                    }
                }
            }
        }
        let mut maj = c.wh(mraw, nd)?;
        if let Some(ex) = c.enlit(maj)? {
            maj = ex;
        }
        let (mut mh, mut ma) = c.dc(maj);
        if !matches!(c.get(mh), Const(n, _) if rules.iter().any(|r| r.ctor == *n)) && all.len() == 1
        {
            if let Some(et) = c.esct(all[0], maj, nd)? {
                (mh, ma) = c.dc(et);
            }
        }
        let Const(cn, _) = *c.get(mh) else {
            return Ok(None);
        };
        let rule = on!(rules.iter().find(|r| r.ctor == cn));
        let Some((fs, fe)) = validate_iota_ctor_args(np, rule.nfields, ma.len()) else {
            return Ok(None);
        };
        Ok(Some(c.arr(
            rd,
            rule.rhs,
            us,
            [&a[..pe], &ma[fs..fe], &a[ts..]],
            nd,
        )?))
    }
    fn rq(&mut self, qk: Qk, a: &[EId], d: usize) -> R<O<EId>> {
        let c = self;
        let cqk = [Cqk::Type, Cqk::Ctor, Cqk::Lift, Cqk::Ind][qk.tag() as usize];
        let Some(l1) = guard_quot_reduction(cqk, a.len(), true, 3) else {
            return Ok(None);
        };
        let (mh, ma) = c.wa(a[l1.major_idx], d + 1)?;
        let iqc = matches!(
            *c.get(mh),
            Const(n, _) if c.g.gd(n).is_some_and(|d| matches!(d.detail, DD::Quot { quot_kind: Qk::Ctor }))
        );
        let Some(l2) = guard_quot_reduction(cqk, a.len(), iqc, ma.len()) else {
            return Ok(None);
        };
        let o = c.ap(a[l2.f_idx], ma[2])?;
        Ok(Some(c.aps(o, &a[l2.tail_start..])?))
    }
    fn wa(&mut self, e: EId, d: usize) -> R<(EId, V<EId>)> {
        let w = self.wh(e, d)?;
        Ok(self.dc(w))
    }
    fn iw(&mut self, e: EId, c: bool, d: usize) -> R<EId> {
        let t = self.inf(e, c, d)?;
        self.wh(t, d)
    }
    fn swh(&mut self, d: usize, inp: WI) -> R<WA> {
        let r = whnf_driver_step(self.bud(), d, inp);
        self.drv(r)
    }
    fn wca(&mut self, e: EId, d: usize) -> R<(EId, bool)> {
        let c = self;
        let (nd, (hd, a)) = (d + 1, c.dc(e));
        let hw = c.wc(hd, nd)?;
        let (mut lc, mut lb, hl) = (0usize, hw, matches!(c.get(hw), Lam(_, _)));
        if hl {
            let mb = if c.fast() { a.len() } else { a.len().min(1) };
            while lc < mb {
                if let Lam(_, b) = *c.get(lb) {
                    lb = b;
                    lc += 1;
                } else {
                    break;
                }
            }
        }
        let ch = c.cnst(hw);
        let cd = ch.as_ref().and_then(|(n, _)| c.g.gd(*n));
        let (hr, hq, hd_) = match (
            cd.map(|d| &d.detail),
            ch.as_ref().is_some_and(|(_, u)| u.is_empty()),
        ) {
            (Some(d), _) if d.as_rec().is_some() => (true, false, false),
            (Some(DD::Quot { quot_kind: _ }), _) => (false, true, false),
            (Some(DD::Def { hints: _ }), true) => (false, false, true),
            _ => (false, false, false),
        };
        let act = c.swh(
            d,
            WI::App {
                head_is_lam: hl,
                lam_chain_len: lc,
                args_len: a.len(),
                head_is_rec: hr,
                head_is_quot: hq,
                head_is_def_no_us: hd_,
                head_changed: hw != hd,
            },
        )?;
        let red = match (act, ch, cd) {
            (WA::ReduceBetaBatch { applied }, _, _) => {
                let i = c.rwo(lb, Or::I(&a[..applied]), 0, nd, &mut M::new())?;
                return Ok((c.aps(i, &a[applied..])?, true));
            }
            (WA::TryReduceRec, Some((_, us)), Some(decl)) => c.rrec(decl, &us, &a, nd)?,
            (WA::TryReduceQuot, _, Some(decl)) => match decl.detail {
                DD::Quot { quot_kind } => c.rq(quot_kind, &a, nd)?,
                _ => None,
            },
            (WA::TryReduceNatBuiltin, Some((n, _)), _) if c.fast() => c.rnop(n, &a, nd)?,
            (WA::RebuildAppWithNewHead, _, _) => return Ok((c.aps(hw, &a)?, false)),
            (WA::TryReduceRec | WA::TryReduceQuot | WA::TryReduceNatBuiltin, _, _) => None,
            _ => return Ok((e, false)),
        };
        Ok(match red {
            Some(r) => (r, true),
            None => (if hw != hd { c.aps(hw, &a)? } else { e }, false),
        })
    }
    fn wc(&mut self, mut e: EId, d: usize) -> R<EId> {
        let c = self;
        c.chkd(d)?;
        loop {
            let (nx, ct) = match c.gc(e) {
                FVar(id) => {
                    let lv = c.loc(id).and_then(|x| x.val);
                    let a = c.swh(
                        d,
                        WI::FVar {
                            has_local_val: lv.is_some(),
                        },
                    )?;
                    ostep(e, matches!(a, WA::ReduceZetaFVar), lv)
                }
                Let(_, v, b) => {
                    c.swh(d, WI::LetE)?;
                    (c.i1(b, v)?, true)
                }
                Proj(tn, i, se) => {
                    let (h, a) = c.wa(se, d + 1)?;
                    let r = match *c.get(h) {
                        Const(cn, _) => c
                            .ctoro(cn)
                            .and_then(|ct| {
                                guard_proj_reduction(ct.ind, tn, i, ct.np, ct.nf, a.len())
                            })
                            .map(|p| a[p]),
                        _ => None,
                    };
                    let act = c.swh(
                        d,
                        WI::Proj {
                            reduced: r.is_some(),
                        },
                    )?;
                    ostep(e, matches!(act, WA::ReduceProj), r)
                }
                App(_, _) => c.wca(e, d)?,
                _ => {
                    c.swh(d, WI::WeakHeadValue)?;
                    (e, false)
                }
            };
            if !ct {
                return Ok(nx);
            }
            e = nx;
        }
    }
    fn udef(&mut self, e: EId, ctx: Uc, d: usize) -> R<O<EId>> {
        let c = self;
        let (h, a) = c.dc(e);
        let (nm, us) = on!(c.cnst(h));
        let decl = on!(c.g.gd(nm));
        let (id, hv_, el, au) = (decl.kind == DK::Def, hv(decl), lp(decl).len(), us.len());
        let ok = if U::IS_NOOP {
            guard_delta_unfold(id, hv_, el, au)
        } else {
            let dn = c.dp(nm);
            guard_delta_unfold_observed(&mut c.obs, &dn, ctx, id, hv_, el, au)
        }
        .k(QV)?;
        let vid = on!(ok.then_some(decl.value_expr).flatten());
        let nd = d + 1;
        let vk = c.ie(vid, nd)?;
        let vi = c.ilv(vk, lp(decl), &us, nd)?;
        Ok(Some(c.aps(vi, &a)?))
    }
    fn rmem(&mut self, k: EId, m: EM, v: EId, kind: Mk) {
        let c = self;
        if !c.fast() {
            return;
        }
        let ix = memo_idx(kind);
        let ixs: &[usize] = if matches!(kind, Mk::CheckedType) {
            &[ix, 2]
        } else {
            &[ix]
        };
        if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(
            m.loose_bvar_range,
            m.has_fvar,
            DriverMemoVerdict::VerifiedExpr(v.0),
        ) {
            for &i in ixs {
                c.cc[i].insert(k, EId(id));
            }
        } else if m.loose_bvar_range == 0 {
            for &i in ixs {
                if c.dc[i].len() < 65_536 {
                    c.dc[i].insert(k, v);
                }
            }
        }
    }
    fn wh(&mut self, orig: EId, d: usize) -> R<EId> {
        let c = self;
        let (ns, nd) = check_whnf_step_budget_and_depth(c.st, c.l.max_steps, d, c.l.max_depth)
            .map_err(|e| {
                kerr(
                    if matches!(e, WCE::DepthExceeded) {
                        QD
                    } else {
                        QK
                    },
                    "",
                )
            })?;
        c.st = ns;
        if let Some(x) = c.lcm(orig, Mk::ClosedWhnf) {
            return Ok(x);
        }
        let m = c.ex.mt(orig);
        if c.fast() && m.loose_bvar_range == 0 {
            if let Some(&x) = c.dc[0].get(&orig) {
                return Ok(x);
            }
        }
        let mut e = c.wc(orig, nd)?;
        while let Some(u) = c.udef(e, Uc::Whnf, nd)? {
            e = c.wc(u, nd)?;
        }
        c.rmem(orig, m, e, Mk::ClosedWhnf);
        Ok(e)
    }
    fn iws(&mut self, ty: EId, c: bool, d: usize) -> R<O<LId>> {
        let sw = self.iw(ty, c, d + 1)?;
        Ok(match *self.get(sw) {
            Sort(u) => Some(u),
            _ => None,
        })
    }
    fn esort(&mut self, ty: EId, d: usize) -> R<LId> {
        self.iws(ty, true, d)?.k(QS)
    }
    fn iprop(&mut self, ty: EId, d: usize) -> R<bool> {
        match self.iws(ty, false, d)? {
            Some(u) => self.lv.z(u),
            None => Ok(false),
        }
    }
    fn cppf(&mut self, sp: bool, fty: EId, d: usize) -> R<()> {
        let ip = !sp || self.iprop(fty, d)?;
        check_proj_prop_field_guard(sp, ip).k(QE)
    }
    fn iba(&mut self, ty: EId, val: O<EId>, body: EId, ch: bool, nd: usize) -> R<EId> {
        self.wloc(ty, val, |c, fid, fv| {
            let op = c.i1(body, fv)?;
            let bt = c.inf(op, ch, nd)?;
            c.a1(bt, fid, nd)
        })
    }
    fn ilit(&mut self, s: bool, ns: O<&str>) -> R<EId> {
        let nm = self.ns[if s { 3 } else { 0 }];
        let pr = nm.is_some_and(|n| self.g.gd(n).is_some());
        let pin = pr && self.pbi(s);
        let chk = match ns {
            Some(x) => check_nat_literal_typing(x.as_bytes(), pr, pin),
            None => check_string_literal_typing(pr, pin),
        };
        if let Err(err) = chk {
            return kf(match err {
                ICE::InvalidNatLit => QZ,
                _ if !pr => QU,
                _ => QI,
            });
        }
        self.cn(nm.k(QU)?, vec![])
    }
    fn iproj(&mut self, tn: u32, idx: u64, se: EId, ch: bool, d: usize) -> R<EId> {
        let (c, e, nd) = (self, QJ, d + 1);
        let stw = c.iw(se, ch, nd)?;
        let (hd, ta) = c.dc(stw);
        let (inm, ius) = c.cnst(hd).k(e)?;
        let ind = c.ind(inm, e)?;
        let ct = ind.cs.first().and_then(|&x| c.ctoro(x)).k(e)?;
        check_proj_header_typing(ProjTypingInput {
            ind_matches_type_name: inm == tn,
            is_rec: ind.rec,
            num_indices: ind.ni,
            ctors_len: ind.cs.len(),
            all_len: ind.all.len(),
            num_nested: ind.nn,
            ty_args_len: ta.len(),
            num_params: ind.np,
            proj_idx: idx,
            num_fields: ct.nf,
            ind_us_len: ius.len(),
            ctor_lps_len: lp(ct.d).len(),
        })
        .map_err(|err| {
            kerr(
                if matches!(err, ICE::LevelArityMismatch) {
                    QV
                } else {
                    e
                },
                "",
            )
        })?;
        let raw = c.ie(ct.d.type_expr, nd)?;
        let cur = c.ilv(raw, lp(ct.d), &ius, nd)?;
        let (mut cur, sp) = (c.ppis(cur, &ta, e, nd)?, c.iprop(stw, nd)?);
        for pi in 0..idx {
            let (pt, body) = c.opi(cur, e, nd)?;
            c.cppf(sp, pt, nd)?;
            let pp = c.pj(tn, pi, se)?;
            cur = c.i1(body, pp)?;
        }
        let (ft, _) = c.opi(cur, e, nd)?;
        c.cppf(sp, ft, nd)?;
        Ok(ft)
    }
    fn inf(&mut self, e: EId, ch: bool, d: usize) -> R<EId> {
        let c = self;
        let (mk, m) = (
            if ch {
                Mk::CheckedType
            } else {
                Mk::InferredType
            },
            c.ex.mt(e),
        );
        let (co, ck) = (c.lcm(e, mk), c.ck(e, mk, c.ep));
        let r = infer_type_driver_step(
            c.bud(),
            d,
            InferStepInput::Enter {
                has_cached_hit: co.is_some(),
                cached_expr_id: co.map_or(0, |x| x.0),
                entry_key: ck,
                query_key: ck,
                query_loose_bvar_range: m.loose_bvar_range,
                query_has_fvar: m.has_fvar,
                allow_base_overlay: true,
                base_env_epoch: c.bep,
            },
        );
        if let InferStepAction::ReturnCached(id) = c.drv(r)? {
            return Ok(EId(id));
        }
        if c.fast() && m.loose_bvar_range == 0 {
            let hit = if ch {
                c.dc[1].get(&e)
            } else {
                c.dc[2].get(&e).or_else(|| c.dc[1].get(&e))
            };
            if let Some(&x) = hit {
                return Ok(x);
            }
        }
        let nd = d + 1;
        let res = match c.gc(e) {
            BVar(_) => return kf(QB),
            FVar(id) => c.loc(id).k(QB)?.ty,
            Sort(u) => {
                let nx = check_sort_typing_level_bound(u.0, c.lv.bs().len(), c.lv.n.len(), c.lv.m)
                    .map_err(mle)?;
                let su = c.lv.sc(u)?;
                rk!(c.lv.n.len() <= nx, QA);
                check_sort_no_girard_self_typing(u.0, su.0).map_err(mle)?;
                c.sr(su)?
            }
            Nat(ref s) => c.ilit(false, Some(s))?,
            Str(_) => c.ilit(true, None)?,
            Const(nm, us) => {
                let dcl = c.g.gd(nm).k(QU)?;
                check_const_universe_arity(lp(dcl).len(), us.len()).k(QL)?;
                let tk = c.ie(dcl.type_expr, nd)?;
                c.ilv(tk, lp(dcl), &us, nd)?
            }
            App(f, a) => {
                let ftw = c.iw(f, ch, nd)?;
                let Pi(dom, cod) = *c.get(ftw) else {
                    return kf(QF);
                };
                let aok = !ch || {
                    let at = c.inf(a, true, nd)?;
                    c.deq(at, dom, nd)?
                };
                check_app_typing(true, ch, aok).k(QT)?;
                c.i1(cod, a)?
            }
            Lam(ty, body) => {
                if ch {
                    c.esort(ty, nd)?;
                }
                let abs = c.iba(ty, None, body, ch, nd)?;
                c.al(Pi(ty, abs))?
            }
            Pi(ty, body) => {
                let u = c.iws(ty, ch, d)?;
                let v = if u.is_some() {
                    c.wloc(ty, None, |c, _, fv| {
                        let op = c.i1(body, fv)?;
                        c.iws(op, ch, d)
                    })?
                } else {
                    None
                };
                check_pi_typing(u.is_some(), v.is_some()).k(QS)?;
                let (u, v) = u.zip(v).k(QS)?;
                let im = c.lv.imax(u, v)?;
                let (dp, cp, rp) = (c.lv.z(u)?, c.lv.z(v)?, c.lv.z(im)?);
                let rm = c.lv.leq(v, im, 0, 0)? && (!c.lv.nz(v, 0) || c.lv.leq(u, im, 0, 0)?);
                check_pi_sort_predicativity_sound(dp, cp, rp, rm).map_err(mle)?;
                c.sr(im)?
            }
            Let(ty, val, body) => {
                if ch {
                    c.esort(ty, nd)?;
                    let vt = c.inf(val, true, nd)?;
                    let eq = c.deq(vt, ty, nd)?;
                    check_let_typing(true, true, eq).k(QT)?;
                }
                let abs = c.iba(ty, Some(val), body, ch, nd)?;
                c.i1(abs, val)?
            }
            Proj(tn, idx, se) => c.iproj(tn, idx, se, ch, d)?,
        };
        c.rmem(e, m, res, mk);
        Ok(res)
    }
    fn zeq<T: Copy>(
        &mut self,
        a: &[T],
        b: &[T],
        mut f: impl FnMut(&mut Self, T, T) -> R<bool>,
    ) -> R<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (&x, &y) in a.iter().zip(b) {
            if !f(self, x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn lleq(&mut self, a: &[LId], b: &[LId]) -> R<bool> {
        self.zeq(a, b, |c, x, y| c.lv.eq(x, y))
    }
    fn adeq(&mut self, a: &[EId], b: &[EId], d: usize) -> R<bool> {
        self.zeq(a, b, |c, x, y| c.deq(x, y, d))
    }
    fn uhint(&self, e: EId) -> O<Crh> {
        let Const(nm, _) = *self.get(self.dc(e).0) else {
            return None;
        };
        match self.g.gd(nm)?.detail {
            DD::Def { hints: Rh::Abbrev } => Some(Crh::Abbrev),
            DD::Def {
                hints: Rh::Regular(h),
            } => Some(Crh::Regular(h)),
            DD::Def { hints: Rh::Opaque } => Some(Crh::Opaque),
            _ => None,
        }
    }
    fn sdeq(&mut self, d: usize, inp: DI) -> R<DA> {
        let r = is_def_eq_driver_step(self.bud(), d, self.lv.bs(), &self.lv.n, inp);
        self.drv(r)
    }
    fn fdeq(&mut self, d: usize, t: EId, s: EId, sort: O<LId>) -> R<DA> {
        self.sdeq(
            d,
            DI::FastCheck {
                lhs_id: t.0,
                rhs_id: s.0,
                lhs_is_sort_or_pi: false,
                rhs_is_sort_or_pi: false,
                has_inferred_sort: sort.is_some(),
                sort_level: sort.map_or(0, |u| u.0),
                level_fuel: 256,
            },
        )
    }
    fn dfuel(&mut self, t: EId, s: EId, ta: usize, sa: usize, heq: bool) -> R<bool> {
        let (ns, m) = check_def_eq_fuel_and_structural_match(
            self.st,
            self.l.max_steps,
            t.0,
            s.0,
            ta,
            sa,
            heq,
        )
        .k(QK)?;
        self.st = ns;
        Ok(m)
    }
    fn pirr(&mut self, t: EId, s: EId, d: usize) -> R<O<bool>> {
        let sp = |e: &KE| matches!(e, Sort(_) | Pi(_, _));
        if sp(self.get(t)) || sp(self.get(s)) {
            return Ok(None);
        }
        let (nd, tt) = (d + 1, self.inf(t, false, d + 1)?);
        let u = on!(self.iws(tt, false, d)?);
        match self.fdeq(d, t, s, Some(u))? {
            DA::ReturnBool(b) => Ok(Some(b)),
            DA::ApplyProofIrrelCheckTypes => {
                let st = self.inf(s, false, nd)?;
                Ok(Some(self.deq(tt, st, nd)?))
            }
            _ => Ok(None),
        }
    }
    fn etas(&mut self, cs: EId, os: EId, d: usize) -> R<bool> {
        let c = self;
        let (h, a) = c.dc(cs);
        let Const(cn, _) = *c.get(h) else {
            return Ok(false);
        };
        let Some((ct, ind)) = c.ctoro(cn).and_then(|x| c.indo(x.ind).map(|i| (x, i))) else {
            return Ok(false);
        };
        let (st, nd) = (is_st(&ind), d + 1);
        if guard_struct_eta_def_eq(st, a.len(), ct.np, ct.nf, true).is_none() {
            return Ok(false);
        }
        let (t1, t2) = (c.inf(cs, false, nd)?, c.inf(os, false, nd)?);
        let Some(ps) = guard_struct_eta_def_eq(st, a.len(), ct.np, ct.nf, c.deq(t1, t2, nd)?)
        else {
            return Ok(false);
        };
        for i in 0..ct.nf {
            let p = c.pj(ct.ind, i, os)?;
            if !c.deq(a[ps + i as usize], p, nd)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn deq(&mut self, t: EId, s: EId, d: usize) -> R<bool> {
        let p = if t <= s { (t, s) } else { (s, t) };
        if self.fast() && self.dq.contains(&p) {
            return Ok(true);
        }
        let eq = self.dequ(t, s, d)?;
        if eq && self.fast() && self.dq.len() < 65_536 && self.lbr(t) == 0 && self.lbr(s) == 0 {
            self.dq.insert(p);
        }
        Ok(eq)
    }
    fn dequ(&mut self, ti: EId, si: EId, d: usize) -> R<bool> {
        let (c, nd) = (self, d + 1);
        if let DA::ReturnBool(b) = c.fdeq(d, ti, si, None)? {
            return Ok(b);
        }
        let (mut t, mut s, mut red) = (ti, si, false);
        loop {
            if red && c.dfuel(t, s, 0, 0, false)? {
                return Ok(true);
            }
            if let Some(ir) = c.pirr(t, s, nd)? {
                return Ok(ir);
            }
            if !red {
                (t, s, red) = (c.wc(t, nd)?, c.wc(s, nd)?, true);
                continue;
            }
            match (c.gc(t), c.gc(s)) {
                (Sort(u1), Sort(u2)) => return c.lv.eq(u1, u2),
                (Nat(a), Nat(b)) | (Str(a), Str(b)) => return Ok(a == b),
                (Nat(_), Str(_)) | (Str(_), Nat(_)) => return Ok(false),
                (Nat(_), _) | (_, Nat(_)) => {
                    let dst = if matches!(c.get(t), Nat(_)) {
                        &mut t
                    } else {
                        &mut s
                    };
                    if let Some(ex) = c.enlit(*dst)? {
                        *dst = ex;
                        continue;
                    }
                }
                (Lam(t1, b1), Lam(t2, b2)) | (Pi(t1, b1), Pi(t2, b2)) => {
                    return Ok(c.deq(t1, t2, nd)?
                        && c.wloc(t1, None, |c, _, fv| {
                            let (o1, o2) = (c.i1(b1, fv)?, c.i1(b2, fv)?);
                            c.deq(o1, o2, nd)
                        })?);
                }
                (Lam(ty, body), _) | (_, Lam(ty, body)) => {
                    let ll = matches!(c.get(t), Lam(_, _));
                    let oth = if ll { s } else { t };
                    let ow = c.iw(oth, false, nd)?;
                    let Pi(od, _) = *c.get(ow) else {
                        return Ok(false);
                    };
                    let (d1, d2) = if ll { (ty, od) } else { (od, ty) };
                    if !c.deq(d1, d2, nd)? {
                        return Ok(false);
                    }
                    return c.wloc(ty, None, |c, _, fv| {
                        let (ob, oa) = (c.i1(body, fv)?, c.ap(oth, fv)?);
                        let (x, y) = if ll { (ob, oa) } else { (oa, ob) };
                        c.deq(x, y, nd)
                    });
                }
                _ => {}
            }
            let ((lh, rh), (th, ta), (sh, sa), mut shd, mut eqa) =
                ((c.uhint(t), c.uhint(s)), c.dc(t), c.dc(s), false, false);
            if (c.fast() || lh.is_none()) && ta.len() == sa.len() {
                if let (Const(n1, u1), Const(n2, u2)) = (c.gc(th), c.gc(sh)) {
                    if n1 == n2 {
                        shd = true;
                        eqa = c.lleq(&u1, &u2)? && c.adeq(&ta, &sa, nd + 1)?;
                    }
                }
            }
            match c.sdeq(
                d,
                DI::LazyDelta {
                    same_const_head_and_arity: shd,
                    levels_and_args_eq: eqa,
                    left_hint: lh,
                    right_hint: rh,
                },
            )? {
                DA::ReturnBool(b) => return Ok(b),
                act @ (DA::UnfoldLeftDelta | DA::UnfoldRightDelta) => {
                    let (dst, ctx) = if matches!(act, DA::UnfoldLeftDelta) {
                        (&mut t, Uc::DefEqLeft)
                    } else {
                        (&mut s, Uc::DefEqRight)
                    };
                    if let Some(u) = c.udef(*dst, ctx, nd)? {
                        *dst = c.wc(u, nd)?;
                        continue;
                    }
                }
                _ => {}
            }
            break;
        }
        let (tw, sw) = (c.wh(t, nd)?, c.wh(s, nd)?);
        if matches!(
            c.sdeq(
                d,
                DI::FullWhnfRetry {
                    lhs_changed: tw != t,
                    rhs_changed: sw != s
                }
            )?,
            DA::RetryAfterFullWhnf
        ) {
            return c.deq(tw, sw, nd);
        }
        let ((th, ta), (sh, sa)) = (c.dc(t), c.dc(s));
        let heq = ta.len() == sa.len()
            && match (c.gc(th), c.gc(sh)) {
                (FVar(a), FVar(b)) | (BVar(a), BVar(b)) => a == b,
                (Const(n1, u1), Const(n2, u2)) => n1 == n2 && c.lleq(&u1, &u2)?,
                (Proj(t1, i1, e1), Proj(t2, i2, e2)) => {
                    t1 == t2 && i1 == i2 && c.deq(e1, e2, nd)?
                }
                _ => false,
            };
        Ok(
            (c.dfuel(t, s, ta.len(), sa.len(), heq)? && c.adeq(&ta, &sa, nd + 1)?)
                || c.etas(t, s, nd)?
                || c.etas(s, t, nd)?,
        )
    }
    fn aeq(&mut self, a: EId, b: EId, d: usize) -> R<bool> {
        self.sd(d)?;
        if a == b {
            return Ok(true);
        }
        let (nd, ps) = (
            d + 1,
            match (self.gc(a), self.gc(b)) {
                (BVar(x), BVar(y)) | (FVar(x), FVar(y)) => return Ok(x == y),
                (Sort(x), Sort(y)) => return self.lv.eq(x, y),
                (Const(n1, u1), Const(n2, u2)) => return Ok(n1 == n2 && self.lleq(&u1, &u2)?),
                (Nat(x), Nat(y)) | (Str(x), Str(y)) => return Ok(x == y),
                (App(a1, b1), App(a2, b2))
                | (Lam(a1, b1), Lam(a2, b2))
                | (Pi(a1, b1), Pi(a2, b2)) => [Some((a1, a2)), Some((b1, b2)), None],
                (Let(t1, v1, b1), Let(t2, v2, b2)) => {
                    [Some((t1, t2)), Some((v1, v2)), Some((b1, b2))]
                }
                (Proj(t1, i1, s1), Proj(t2, i2, s2)) if t1 == t2 && i1 == i2 => {
                    [Some((s1, s2)), None, None]
                }
                _ => return Ok(false),
            },
        );
        for (x, y) in ps.into_iter().flatten() {
            if !self.aeq(x, y, nd)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn mnt(&mut self, r: EId, tgts: &S<u32>, iall: O<&[u32]>, depth: usize) -> R<bool> {
        let (mut vis, mut wl) = (S::new(), vec![(r, depth)]);
        while let Some((e, d)) = wl.pop() {
            self.chkd(d)?;
            if !vis.insert(e) {
                continue;
            }
            self.stp()?;
            let nd = d + 1;
            match *self.get(e) {
                Const(nm, _) => {
                    let ir = iall.is_some_and(|ba| {
                        self.g
                            .gd(nm)
                            .and_then(|d| d.detail.as_rec())
                            .is_some_and(|(ra, _, _)| ra.iter().any(|r| ba.contains(r)))
                    });
                    if tgts.contains(&nm) || ir {
                        return Ok(true);
                    }
                }
                Proj(tn, _, s) => {
                    if tgts.contains(&tn) {
                        return Ok(true);
                    }
                    wl.push((s, nd));
                }
                App(f, a) | Lam(f, a) | Pi(f, a) => wl.extend([(a, nd), (f, nd)]),
                Let(t, v, b) => wl.extend([(b, nd), (v, nd), (t, nd)]),
                _ => {}
            }
        }
        Ok(false)
    }
    fn mkb(&mut self, bs: &[IndB], mut body: EId, lam: bool) -> R<EId> {
        for &(fid, _, dom) in bs.iter().rev() {
            let abs = self.a1(body, fid, 0)?;
            body = self.al(if lam { Lam(dom, abs) } else { Pi(dom, abs) })?;
        }
        Ok(body)
    }
    fn mkp(&mut self, tys: &[EId], mut body: EId) -> R<EId> {
        for &ty in tys.iter().rev() {
            body = self.al(Pi(ty, body))?;
        }
        Ok(body)
    }
    fn rdd(&mut self, d: &Ed, payload: Dcp<'_>) -> Result<Vs, DCE> {
        let (nb, s) = check_decl_driver(
            self.bud(),
            self.lv.bs(),
            &self.lv.n,
            DeclCheckInput {
                decl_name: d.name,
                level_params_unique: true,
                level_params_len: lp(d).len(),
                expr_level_params_valid: true,
                payload,
            },
        )?;
        self.st = nb.steps;
        Ok(s)
    }
    fn rd(&mut self, d: &Ed, pay: Dcp<'_>) -> R<Vs> {
        self.rdd(d, pay).map_err(|e| self.mdrv(e))
    }
    fn lmlps(&mut self, us: &[LId], lps: &[u32]) -> R<bool> {
        let e = self.alps(lps)?;
        self.lleq(us, &e)
    }
    fn pnest(&self, n: u32, nn: u64) -> bool {
        nn != 0 && self.g.pin_nest(n)
    }
    fn cpt(&mut self, mut cur: EId, ps: &[IndB], cs: bool, c: &'static str) -> R<EId> {
        for &(_, pfv, pdom) in ps {
            let (dom, body) = self.opi(cur, c, 0)?;
            if cs {
                self.es0(dom)?;
            }
            rk!(self.dq0(dom, pdom)?, c);
            cur = self.i1(body, pfv)?;
        }
        Ok(cur)
    }
    fn ppis(&mut self, mut cur: EId, a: &[EId], c: &'static str, d: usize) -> R<EId> {
        for &x in a {
            let (_, body) = self.opi(cur, c, d)?;
            cur = self.i1(body, x)?;
        }
        Ok(cur)
    }
    fn pb(&mut self, ty: EId, bs: &mut V<IndB>, fvs: &mut V<EId>) -> R<EId> {
        let (fid, fv) = self.pl(ty)?;
        bs.push((fid, fv, ty));
        fvs.push(fv);
        Ok(fv)
    }
    fn opis(
        &mut self,
        mut cur: EId,
        n: usize,
        es: bool,
        c: &'static str,
    ) -> R<(V<IndB>, V<EId>, EId)> {
        let (mut bs, mut fvs) = (V::with_capacity(n), V::with_capacity(n));
        for _ in 0..n {
            let (dom, body) = self.opi(cur, c, 0)?;
            if es {
                self.es0(dom)?;
            }
            let fv = self.pb(dom, &mut bs, &mut fvs)?;
            cur = self.i1(body, fv)?;
        }
        Ok((bs, fvs, cur))
    }
    fn oipl(&mut self, ind: IR<'_>, c: &'static str) -> R<(V<IndB>, V<EId>, LId)> {
        let (np, ni) = (to_us(ind.np, c)?, to_us(ind.ni, c)?);
        rk!(np.saturating_add(ni) <= self.l.max_depth, c);
        let rt = self.ie0(ind.d.type_expr)?;
        let (ps, pfvs, cur) = self.opis(rt, np, true, c)?;
        let lvl = self.svd(|ch| {
            let (_, _, mut t) = ch.opis(cur, ni, true, c)?;
            t = ch.wh0(t)?;
            match *ch.get(t) {
                Sort(u) => Ok(u),
                _ => kf(c),
            }
        })?;
        Ok((ps, pfvs, lvl))
    }
    fn rqc(&mut self, nm: &str, ek: Qk, u: LId) -> R<EId> {
        let q = self.g.lk(nm).k(QQ)?;
        rk!(
            self.g
                .gd(q)
                .is_some_and(|qd| matches!(qd.detail, DD::Quot { quot_kind } if quot_kind == ek)),
            QQ
        );
        self.cn(q, vec![u])
    }
    fn cquot(&mut self, d: &Ed, qk: Qk, tk: EId) -> R<()> {
        let (c, e) = (self, QQ);
        check_quot_decl_header_and_arity(
            qk.tag(),
            c.g.nm(d.name, qk.expected_name()),
            lp(d).len(),
            hv(d),
        )
        .k(e)?;
        c.es0(tk)?;
        let (prop, u) = (c.sr(LId(0))?, c.lv.pm(lp(d)[0])?);
        let su = c.sr(u)?;
        let mut b = [EId(0); 5];
        for i in 0..5 {
            b[i] = c.al(BVar(i as u32))?;
        }
        let [b0, b1, b2, b3, b4] = b;
        let rt = c.mkp(&[b0, b1], prop)?;
        let exp = if qk == Qk::Type {
            c.mkp(&[su, rt], su)?
        } else {
            let qc = c.rqc("Quot", Qk::Type, u)?;
            match qk {
                Qk::Ctor => {
                    let r = c.aps(qc, &[b2, b1])?;
                    c.mkp(&[su, rt, b1], r)?
                }
                Qk::Lift => {
                    let eq_nm = c.g.lk("Eq").k(e)?;
                    let eq = c.ind(eq_nm, e)?;
                    let rnm = validate_quot_eq_single_ctor(eq.cs).k(e)?;
                    let rf = c.ctoro(rnm).k(e)?;
                    rk!(
                        (
                            eq.d.value_expr,
                            lp(eq.d).len(),
                            eq.np,
                            eq.ni,
                            eq.all,
                            eq.rec,
                            eq.refl,
                            eq.nn
                        ) == (None, 1, 2, 1, &[eq_nm][..], false, false, 0)
                            && c.g.nm(rnm, "Eq.refl")
                            && (rf.d.value_expr, lp(rf.d).len(), rf.ind, rf.ci, rf.np, rf.nf)
                                == (None, 1, eq_nm, 0, 2, 0),
                        e
                    );
                    let (etk, ueq, rtk, ur) = (
                        c.ie0(eq.d.type_expr)?,
                        c.lv.pm(lp(eq.d)[0])?,
                        c.ie0(rf.d.type_expr)?,
                        c.lv.pm(lp(rf.d)[0])?,
                    );
                    let (sueq, sur, era) = (
                        c.sr(ueq)?,
                        c.sr(ur)?,
                        c.cna(eq_nm, vec![ur], &[b1, b0, b0])?,
                    );
                    let (eeq, erf) = (c.mkp(&[sueq, b0, b1], prop)?, c.mkp(&[sur, b0], era)?);
                    rk!(c.aeq(etk, eeq, 0)? && c.aeq(rtk, erf, 0)?, e);
                    let vl = c.lv.pm(lp(d)[1])?;
                    let (sv, ft, rab, fa, fb) = (
                        c.sr(vl)?,
                        c.mkp(&[b2], b1)?,
                        c.aps(b4, &[b1, b0])?,
                        c.ap(b3, b2)?,
                        c.ap(b3, b1)?,
                    );
                    let eqf = c.cna(eq_nm, vec![vl], &[b4, fa, fb])?;
                    let (ht, qt) = (c.mkp(&[b3, b4, rab], eqf)?, c.aps(qc, &[b4, b3])?);
                    c.mkp(&[su, rt, sv, ft, ht, qt], b3)?
                }
                Qk::Ind => {
                    let qmc = c.rqc("Quot.mk", Qk::Ctor, u)?;
                    let (q10, qma, q32, bq) = (
                        c.aps(qc, &[b1, b0])?,
                        c.aps(qmc, &[b3, b2, b0])?,
                        c.aps(qc, &[b3, b2])?,
                        c.ap(b2, b0)?,
                    );
                    let (bt, bqm) = (c.mkp(&[q10], prop)?, c.ap(b1, qma)?);
                    let mt = c.mkp(&[b2], bqm)?;
                    c.mkp(&[su, rt, bt, mt, q32], bq)?
                }
                Qk::Type => unreachable!(),
            }
        };
        rk!(c.aeq(tk, exp, 0)?, e);
        Ok(())
    }
    fn cbs(&self, sib: u32, excl: O<&S<u32>>, out: &mut S<u32>) {
        if let Some(s) = self.indo(sib) {
            out.extend(s.cs);
        }
        if let Some(ms) = self.g.sb(sib) {
            out.extend(
                ms.iter()
                    .copied()
                    .filter(|m| excl.is_none_or(|x| !x.contains(m))),
            );
        }
    }
    fn cind(&mut self, d: &Ed, tk: EId) -> R<Vs> {
        let (c, e) = (self, QI);
        let ind = c.ind(d.name, e)?;
        let (np, all, cs, ir, nn) = (ind.np, ind.all, ind.cs, ind.rec, ind.nn);
        let (isd, ipn) = (c.isd(d.name), c.pnest(d.name, nn));
        validate_ind_all_mutual_scc(d.name, all, hv(d), nn, ir, isd, ipn).k(e)?;
        let (mut bn, mut sm, mut seen, mut hrec) = (S::new(), true, S::new(), false);
        for &sib in all {
            bn.insert(sib);
            let s = c.ind(sib, e)?;
            let sp = c.pnest(sib, s.nn);
            sm &= s.rec == ir;
            rk!(lp(s.d) == lp(d) && (s.np, s.all, s.nn) == (np, all, nn), e);
            verify_nested_inductive_admission(s.nn, s.rec, c.isd(sib), sp, sp).k(e)?;
            c.cbs(sib, None, &mut bn);
        }
        rk!(!c.mnt(tk, &bn, Some(all), 0)?, e);
        c.es0(tk)?;
        c.svd(|ch| {
            let (ps, _, il) = ch.oipl(ind, e)?;
            for &sib in all.iter().filter(|&&s| s != d.name) {
                let s = ch.ind(sib, e)?;
                let ni = to_us(s.ni, e)?;
                ch.svd(|c2| {
                    let sr = c2.ie0(s.d.type_expr)?;
                    let sc = c2.cpt(sr, &ps, false, e)?;
                    let (_, _, mut t) = c2.opis(sc, ni, false, e)?;
                    t = c2.wh0(t)?;
                    match *c2.ex.get(t) {
                        Sort(su) if c2.lv.eq(su, il)? => Ok(()),
                        _ => kf(e),
                    }
                })?;
            }
            Ok(())
        })?;
        for (i, &cn) in cs.iter().enumerate() {
            let ct = c.ctoro(cn).k(e)?;
            rk!(
                seen.insert(cn)
                    && (ct.ind, ct.ci, ct.np) == (d.name, i as u64, np)
                    && lp(ct.d) == lp(d),
                e
            );
        }
        if sm && ir && nn == 0 {
            let ia: S<u32> = all.iter().copied().collect();
            'scan: for &sib in all {
                for &cn in c.indo(sib).map_or(&[][..], |s| s.cs) {
                    if let Some(ct) = c.ctoro(cn) {
                        if c.svd(|ch| {
                            let cur = ch.ie0(ct.d.type_expr)?;
                            let (np_, nf_) = (
                                usize::try_from(ct.np).unwrap_or(0).min(ch.l.max_depth),
                                usize::try_from(ct.nf).unwrap_or(0).min(ch.l.max_depth),
                            );
                            let Ok((_, _, cur)) = ch.opis(cur, np_, false, QR) else {
                                return Ok(false);
                            };
                            let Ok((fs, _, _)) = ch.opis(cur, nf_, false, QR) else {
                                return Ok(false);
                            };
                            for &(_, _, ft) in &fs {
                                let wf = ch.wh0(ft)?;
                                if ch.m0(wf, &ia)? {
                                    return Ok(true);
                                }
                            }
                            Ok(false)
                        })? {
                            hrec = true;
                            break 'scan;
                        }
                    }
                }
            }
        }
        check_ind_is_rec_and_siblings_exact(ir, sm, nn != 0, hrec).k(e)?;
        c.rd(
            d,
            Dcp::Ind {
                self_name: d.name,
                all,
                has_value_expr: hv(d),
                num_nested: nn,
                is_rec: ir,
                is_delta_decl: isd,
                is_pinned_nested: ipn,
                ty_is_sort: true,
            },
        )
    }
    fn csp(&mut self, ft: EId, ib: &S<u32>, pf: &[EId], ilps: &[u32], d: usize) -> R<bool> {
        let (c, e, nd) = (self, QC, d + 1);
        c.cbud(d)?;
        let Some(w) = (if c.m0(ft, ib)? {
            let w = c.wh(ft, nd)?;
            c.m0(w, ib)?.then_some(w)
        } else {
            None
        }) else {
            return Ok(check_strictly_positive_step(Spo::NoIndMention).unwrap_or(false));
        };
        if let Pi(dom, body) = *c.get(w) {
            let dm = c.m0(dom, ib)?;
            check_strictly_positive_step(Spo::ForallArrow {
                dom_mentions_ind: dm,
            })
            .k(e)?;
            return c.wloc(dom, None, |c, _, fv| {
                let op = c.i1(body, fv)?;
                c.csp(op, ib, pf, ilps, nd)
            });
        }
        let (hd, a) = c.dc(w);
        let (inm, us) = c.cnst(hd).k(e)?;
        rk!(ib.contains(&inm), e);
        let tgt = c.ind(inm, e)?;
        let aus = c.lmlps(&us, ilps)?;
        let ap =
            a.len() >= pf.len() && (pf.len() as u64) == tgt.np && c.adeq(&a[..pf.len()], pf, nd)?;
        let mut ai = false;
        for &x in a.get(pf.len()..).unwrap_or(&[]) {
            if c.m0(x, ib)? {
                ai = true;
                break;
            }
        }
        check_strictly_positive_step(Spo::AppliedHead {
            head_is_const: true,
            head_in_ind_all: true,
            us_len: us.len(),
            ind_lps_len: ilps.len(),
            all_us_eq_params: aus,
            args_len: a.len(),
            target_num_params: tgt.np,
            target_num_indices: tgt.ni,
            param_fvs_len: pf.len(),
            all_params_def_eq: ap,
            any_index_mentions_ind: ai,
        })
        .k(e)
    }
    fn cctor(&mut self, d: &Ed, tk: EId) -> R<Vs> {
        let (c, e) = (self, QC);
        let (inm, cidx, np, nfields) = d.detail.as_ctor().k(e)?;
        let ind = c.ind(inm, e)?;
        let (cpin, ipin, isd) = (c.pnest(d.name, ind.nn), c.pnest(inm, ind.nn), c.isd(d.name));
        let (nf, ipn) = validate_ctor_telescope_and_metadata(
            hv(d),
            d.name,
            cidx,
            np,
            nfields,
            lp(d),
            ind.np,
            ind.cs,
            lp(ind.d),
            ind.rec,
            c.l.max_depth,
            ind.nn,
            isd,
            cpin,
            ipin,
        )
        .k(e)?;
        let (ib, mut fb): (S<u32>, S<u32>) = (ind.all.iter().copied().collect(), S::from([d.name]));
        for &sib in ind.all {
            c.cbs(sib, Some(&ib), &mut fb);
        }
        rk!(!c.mnt(tk, &fb, Some(ind.all), 0)?, e);
        c.es0(tk)?;
        c.svd(|ch| {
            let (ip, pf, il) = ch.oipl(ind, e)?;
            let (ipr, mut cur) = (ch.lv.z(il)?, ch.cpt(tk, &ip, true, e)?);
            for _ in 0..nf {
                let (ft, body) = ch.opi(cur, e, 0)?;
                let fs = ch.es0(ft)?;
                rk!(ipr || ch.lv.leq(fs, il, 0, 0)?, e);
                rk!(!(ipn || ch.csp(ft, &ib, &pf, lp(ind.d), 0)?) || ind.rec, e);
                let (_, fv) = ch.pl(ft)?;
                cur = ch.i1(body, fv)?;
            }
            let (rh, ra) = ch.wa(cur, 0)?;
            let (rnm, rus) = ch.cnst(rh).k(e)?;
            rk!(
                rnm == inm
                    && ch.lmlps(&rus, lp(ind.d))?
                    && ra.len() == pf.len().saturating_add(ind.ni as usize)
                    && ch.adeq(&ra[..pf.len()], &pf, 0)?,
                e
            );
            for &ia in &ra[pf.len()..] {
                rk!(!ch.m0(ia, &ib)?, e);
            }
            Ok(())
        })?;
        c.rd(
            d,
            Dcp::Ctor {
                has_value_expr: hv(d),
                ctor_name: d.name,
                cidx,
                ctor_num_params: np,
                ctor_num_fields: nfields,
                ctor_lps: lp(d),
                ind_num_params: ind.np,
                ind_ctors: ind.cs,
                ind_lps: lp(ind.d),
                ind_is_rec: ind.rec,
                max_depth: c.l.max_depth,
                num_nested: ind.nn,
                is_delta_decl: isd,
                ctor_pinned_nested: cpin,
                ind_pinned_nested: ipin,
                ty_is_sort: true,
                strict_positivity_ok: true,
            },
        )
    }
    fn isse(&mut self, ind: IR<'a>) -> R<bool> {
        if ind.all.len() != 1 || ind.nn != 0 || ind.cs.len() > 1 {
            return Ok(false);
        }
        let Some(&c0) = ind.cs.first() else {
            return Ok(true);
        };
        let Some(c) = self.ctoro(c0) else {
            return Ok(false);
        };
        if c.nf == 0 {
            return Ok(true);
        }
        self.svd(|ch| {
            let (ip, pf, _) = ch.oipl(ind, QR)?;
            let cr = ch.ie0(c.d.type_expr)?;
            let Ok(cur) = ch.ppis(cr, &pf, QR, 0) else {
                return Ok(false);
            };
            let Ok((fs, _, cur)) =
                ch.opis(cur, usize::try_from(c.nf).unwrap_or(usize::MAX), false, QR)
            else {
                return Ok(false);
            };
            let (_, ra) = ch.wa(cur, 0)?;
            let ri = ra.get(ip.len()..).unwrap_or(&[]);
            for &(fid, _, ft) in &fs {
                if !ch.iprop(ft, 0)?
                    && !ri
                        .iter()
                        .any(|&a| matches!(*ch.get(a), FVar(id) if id == fid))
                {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }
    fn orcf(&mut self, cnm: u32, pf: &[EId]) -> R<(V<IndB>, V<EId>, EId)> {
        let c = self.ctoro(cnm).k(QR)?;
        let nf = to_us(c.nf, QR)?;
        let cc = self.ie0(c.d.type_expr)?;
        let cc = self.ppis(cc, pf, QR, 0)?;
        self.opis(cc, nf, false, QR)
    }
    fn crihs<T>(
        &mut self,
        fb: &[IndB],
        ib: &S<u32>,
        pl: usize,
        mut bld: impl FnMut(&mut Self, &[IndB], u32, &[EId], EId) -> R<T>,
    ) -> R<V<T>> {
        let mut out = vec![];
        for &(_, fv, ft) in fb {
            if !self.m0(ft, ib)? {
                continue;
            }
            out.push(self.svd(|c3| {
                let (mut ex, mut ef, mut cur) = (vec![], vec![], ft);
                loop {
                    cur = c3.wh0(cur)?;
                    let Pi(dom, body) = *c3.get(cur) else {
                        break;
                    };
                    let lf = c3.pb(dom, &mut ex, &mut ef)?;
                    cur = c3.i1(body, lf)?;
                }
                let (fh, fa) = c3.dc(cur);
                let Const(rin, _) = *c3.get(fh) else {
                    return kf(QR);
                };
                let af = c3.aps(fv, &ef)?;
                bld(c3, &ex, rin, fa.get(pl..).k(QR)?, af)
            })?);
        }
        Ok(out)
    }
    fn bimp(
        &mut self,
        ind: IR<'_>,
        il: &[LId],
        pf: &[EId],
        rf: impl FnOnce(&mut Self, &[EId], EId) -> R<EId>,
    ) -> R<EId> {
        self.svd(|c2| {
            let cur = c2.ie0(ind.d.type_expr)?;
            let cur = c2.ppis(cur, pf, QR, 0)?;
            let (mut tl, ifv, _) = c2.opis(cur, to_us(ind.ni, QR)?, false, QR)?;
            let ip = c2.cna(ind.d.name, il.to_vec(), pf)?;
            let mt = c2.aps(ip, &ifv)?;
            let (mi, mf) = c2.pl(mt)?;
            let rt = rf(c2, &ifv, mf)?;
            tl.push((mi, mf, mt));
            c2.mkb(&tl, rt, false)
        })
    }
    fn crec(&mut self, d: &Ed, tk: EId, alps: &S<u32>) -> R<Vs> {
        let (c, e) = (self, QR);
        rk!(!hv(d), e);
        let DD::Rec {
            ref all,
            num_params: np,
            num_indices: ni,
            num_motives: nm,
            num_minors: nmin,
            ref rules,
            k,
        } = d.detail
        else {
            return kf(e);
        };
        rk!(!all.is_empty(), e);
        let (rp, pp) = (c.g.pin_nest(d.name), c.g.pin_nest(all[0]));
        if rp && pp && verify_nested_inductive_admission(1, true, c.isd(d.name), rp, pp).is_ok() {
            c.es0(tk)?;
            for r in rules {
                c.vlps(r.rhs, alps)?;
                let x = c.ie0(r.rhs)?;
                c.inf(x, true, 0)?;
            }
            c.cbud(0)?;
            return Ok(Vs {
                name: d.name,
                kind: Ddk::Rec,
                permitted_axiom_bit: 0,
                is_monomorphic: lp(d).is_empty(),
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            });
        }
        let rns = c.dp(d.name);
        let ti = all
            .iter()
            .position(|&x| rns == format!("{}.rec", c.dp(x)))
            .k(e)?;
        let (tn, mut tm) = (all[ti], 0u64);
        let tgt = c.ind(tn, e)?;
        rk!(tgt.nn == 0 && tgt.all == all.as_slice(), e);
        for &sn in all {
            let s = c.ind(sn, e)?;
            rk!(s.np == tgt.np && s.nn == 0, e);
            tm = tm.saturating_add(s.cs.len() as u64);
        }
        let il = c.svd(|ch| Ok(ch.oipl(tgt, e)?.2))?;
        let (ipr, idnz, sub, ks) = (
            c.lv.z(il)?,
            c.lv.nz(il, 0),
            c.isse(tgt)?,
            tgt.cs.len() == 1 && c.ctoro(tgt.cs[0]).is_some_and(|ct| ct.nf == 0),
        );
        check_rec_k_flag_exact(ipr, all.len(), tgt.cs.len(), ks, k).k(e)?;
        let ri = RecTelescopeInput {
            has_value_expr: hv(d),
            all_len: all.len(),
            num_params: np,
            ind_num_params: tgt.np,
            num_indices: ni,
            ind_num_indices: tgt.ni,
            num_motives: nm,
            num_minors: nmin,
            total_minors: tm,
            rules_len: rules.len(),
            target_ctors_len: tgt.cs.len(),
            ind_is_prop: ipr,
            can_large_elim: idnz || sub,
            k_flag: k,
            k_single_ctor_zero_fields: ks,
        };
        let em = validate_rec_telescope_and_elim(ri, lp(d), lp(tgt.d)).map_err(|err| {
            kerr(
                if matches!(err, ICE::IllegalPropElim) {
                    QE
                } else {
                    e
                },
                "",
            )
        })?;
        let po = matches!(em, RecElimMode::PropOnly);
        check_prop_large_elim_sound(!idnz, po, all.len(), tgt.cs.len(), sub).k(QE)?;
        let el = if po { LId(0) } else { c.lv.pm(lp(d)[0])? };
        for (&ec, r) in tgt.cs.iter().zip(rules) {
            rk!(r.ctor == ec && c.ctoro(r.ctor).k(e)?.nf == r.nfields, e);
        }
        c.es0(tk)?;
        let (ilp, rlp, ib) = (
            c.alps(lp(tgt.d))?,
            c.alps(lp(d))?,
            all.iter().copied().collect::<S<u32>>(),
        );
        let (ety, ers) = c.svd(|ch| {
            let (pb, pf, _) = ch.oipl(tgt, e)?;
            let (mut mb, mut mf, es, mut mnb, mut nf, mut tsp) =
                (vec![], vec![], ch.sr(el)?, vec![], vec![], vec![]);
            for &sn in all {
                let s = ch.ind(sn, e)?;
                let mt = ch.bimp(s, &ilp, &pf, |_, _, _| Ok(es))?;
                ch.pb(mt, &mut mb, &mut mf)?;
            }
            for (si, &sn) in all.iter().enumerate() {
                for &cn in ch.ind(sn, e)?.cs {
                    let mty = ch.svd(|c2| {
                        let (fb, ff, cc) = c2.orcf(cn, &pf)?;
                        let ih: V<_> = c2
                            .crihs(&fb, &ib, pf.len(), |c3, ex, rin, rix, af| {
                                let mi = all.iter().position(|&a| a == rin).k(e)?;
                                let b = c3.ap1(mf[mi], rix, af)?;
                                c3.mkb(ex, b, false)
                            })?
                            .into_iter()
                            .map(|t| c2.pl(t).map(|(i, f)| (i, f, t)))
                            .collect::<R<_>>()?;
                        let (_, ra) = c2.wa(cc, 0)?;
                        let rix = ra.get(pf.len()..).k(e)?;
                        let cp = c2.cna(cn, ilp.clone(), &pf)?;
                        let ca = c2.aps(cp, &ff)?;
                        let mr = c2.ap1(mf[si], rix, ca)?;
                        let wih = c2.mkb(&ih, mr, false)?;
                        c2.mkb(&fb, wih, false)
                    })?;
                    let fv = ch.pb(mty, &mut mnb, &mut nf)?;
                    if si == ti {
                        tsp.push((fv, cn));
                    }
                }
            }
            let suf = ch.bimp(tgt, &ilp, &pf, |c2, ix, f| c2.ap1(mf[ti], ix, f))?;
            let pr: V<IndB> = pb.iter().chain(&mb).chain(&mnb).copied().collect();
            let ety = ch.mkb(&pr, suf, false)?;
            let er = tsp
                .iter()
                .map(|&(mfv, cn)| {
                    let inn = ch.svd(|c2| {
                        let (fb, ff, _) = c2.orcf(cn, &pf)?;
                        let iht = c2.crihs(&fb, &ib, pf.len(), |c3, ex, rin, rix, af| {
                            let rn = if rin == tn {
                                d.name
                            } else {
                                c3.g.lk(&format!("{}.rec", c3.dp(rin))).k(e)?
                            };
                            let rc = [&pf[..], &mf[..], &nf[..], rix, &[af]]
                                .into_iter()
                                .try_fold(c3.cn(rn, rlp.clone())?, |a, s| c3.aps(a, s))?;
                            c3.mkb(ex, rc, true)
                        })?;
                        let ba = c2.aps(mfv, &ff)?;
                        let ba = c2.aps(ba, &iht)?;
                        c2.mkb(&fb, ba, true)
                    })?;
                    ch.mkb(&pr, inn, true)
                })
                .collect::<R<V<_>>>()?;
            Ok((ety, er))
        })?;
        rk!(c.dq0(tk, ety)?, e);
        let pmc = np.saturating_add(nm).saturating_add(nmin) as usize;
        for (rule, &er) in rules.iter().zip(&ers) {
            c.vlps(rule.rhs, alps)?;
            let x = c.ie0(rule.rhs)?;
            c.inf(x, true, 0)?;
            rk!(c.dq0(x, er)?, e);
            let lok = c.svd(|ch| {
                let (mut ca, mut ce) = (x, er);
                for _ in 0..pmc.saturating_add(rule.nfields as usize) {
                    let (&Lam(t1, b1), &Lam(t2, b2)) = (ch.get(ca), ch.get(ce)) else {
                        return Ok(false);
                    };
                    if !ch.dq0(t1, t2)? {
                        return Ok(false);
                    }
                    let (_, fv) = ch.pl(t1)?;
                    (ca, ce) = (ch.i1(b1, fv)?, ch.i1(b2, fv)?);
                }
                ch.aeq(ca, ce, 0)
            })?;
            rk!(lok, e);
        }
        c.rd(
            d,
            Dcp::Rec {
                inp: ri,
                rec_lps: lp(d),
                ind_lps: lp(tgt.d),
                ty_is_sort: true,
                rules_verified: true,
            },
        )
    }
    fn cdecl(&mut self, d: &Ed) -> R<Vs> {
        let c = self;
        for m in &mut c.dc {
            m.clear();
        }
        c.dq.clear();
        let lpc = chk_lps(lp(d), c.l.max_depth.max(MAX_NOSTD_EXPR_DEPTH)).k(QP)?;
        let alw: S<u32> = lp(d)[..lpc].iter().copied().collect();
        c.vlps(d.type_expr, &alw)?;
        if let Some(v) = d.value_expr {
            c.vlps(v, &alw)?;
        }
        let tk = c.ie0(d.type_expr)?;
        match d.kind {
            DK::Axiom => {
                let (den, anm) = (c.axc(), c.dp(d.name));
                let dig = c.g.tdig_id(d.name).map_err(|e| kerr(den, e.message))?;
                c.es0(tk)?;
                let r = verify_permitted_axiom_admission(anm.as_bytes(), &dig);
                let vax = VerifiedPinnedAxiom::verify(
                    anm,
                    dig,
                    r.is_ok() || matches!(r, Err(ICE::ForgedAxiomDigest)),
                    r.is_ok(),
                )
                .k(den)?;
                c.rdd(
                    d,
                    Dcp::Axiom {
                        ax_name_bytes: vax.name().as_bytes(),
                        actual_digest: vax.digest(),
                        ty_is_sort: true,
                    },
                )
                .map_err(|e| match e {
                    DCE::ForgedAxiomDigest | DCE::ForbiddenAxiom => kerr(den, ""),
                    o => c.mdrv(o),
                })
            }
            DK::Thm | DK::Def | DK::Opaque => {
                let tl = c.es0(tk)?;
                if d.kind == DK::Thm {
                    rk!(c.lv.z(tl)?, QN);
                }
                let vk = c.ie0(d.value_expr.k(QT)?)?;
                let vt = c.inf(vk, true, 0)?;
                let (ty_is_sort, has_value_expr, val_ty_def_eq_ty) = (true, true, c.dq0(vt, tk)?);
                let pay = match d.kind {
                    DK::Thm => Dcp::Thm {
                        ty_is_sort,
                        ty_sort_level: tl.0,
                        level_fuel: 256,
                        has_value_expr,
                        val_ty_def_eq_ty,
                    },
                    DK::Opaque => Dcp::Opaque {
                        ty_is_sort,
                        has_value_expr,
                        val_ty_def_eq_ty,
                    },
                    _ => Dcp::Def {
                        ty_is_sort,
                        has_value_expr,
                        val_ty_def_eq_ty,
                    },
                };
                c.rdd(d, pay).map_err(|e| match e {
                    DCE::TheoremNotProp => kerr(QN, ""),
                    DCE::TypeMismatch => kerr(QT, ""),
                    o => c.mdrv(o),
                })
            }
            DK::Quot => {
                let DD::Quot { quot_kind: qk } = d.detail else {
                    return kf(QQ);
                };
                c.cquot(d, qk, tk)?;
                c.rd(
                    d,
                    Dcp::Quot {
                        quot_kind: [Dqk::Type, Dqk::Ctor, Dqk::Lift, Dqk::Ind][qk.tag() as usize],
                        has_value_expr: hv(d),
                        quot_eq_single_ctor_valid: true,
                        ty_is_sort: true,
                        quot_shape_valid: true,
                    },
                )
            }
            DK::Ind => c.cind(d, tk),
            DK::Ctor => c.cctor(d, tk),
            DK::Rec => c.crec(d, tk, &alw),
        }
    }
    fn cdecl_ctx(&mut self, decl: &Ed, scope: &str) -> R<Vs> {
        self.cdecl(decl).map_err(|mut e| {
            e.message = format!(
                "{scope} `{}` ({}): {}",
                self.dp(decl.name),
                decl.kind.as_str(),
                e.message
            );
            e
        })
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum VS {
    U,
    I,
    D,
}
fn cdeps_k<E: EV + ?Sized>(
    env: &E,
    es: impl IntoIterator<Item = u64>,
    lt: bool,
    raw: &mut S<u32>,
) -> R<()> {
    for e in es {
        cdeps(env, e, lt, raw).map_err(|err| kerr(QU, err.message))?;
    }
    Ok(())
}
fn cnt_dk(k: DK, ct: &mut usize, cd: &mut usize) {
    *ct += usize::from(k == DK::Thm);
    *cd += usize::from(matches!(k, DK::Def | DK::Opaque));
}
pub(super) fn push_dd(det: &DD, ds: &mut V<u32>, es: &mut V<u64>) {
    if let Some((_, all, cs, _)) = det.as_ind() {
        ds.extend(all.iter().chain(cs).copied());
    } else if let Some((ind, _, _, _)) = det.as_ctor() {
        ds.push(ind);
    } else if let Some((all, _, rs)) = det.as_rec() {
        ds.extend(all.iter().copied());
        for &ERr {
            ctor,
            nfields: _,
            rhs,
        } in rs
        {
            ds.push(ctor);
            es.push(rhs);
        }
    }
}
pub(super) fn scc_deps<E: EV + ?Sized>(
    env: &E,
    rep: u32,
    rep_of: &M<u32, u32>,
    bm: &M<u32, V<u32>>,
    skip: impl Fn(u32) -> bool,
    has_l: impl Fn(u32) -> bool,
    all_ind: bool,
) -> R<V<u32>> {
    let ms = bm
        .get(&rep)
        .map_or(core::slice::from_ref(&rep), V::as_slice);
    let im = |m| {
        env.dc(m)
            .is_some_and(|d| matches!(d.kind, DK::Ind | DK::Ctor | DK::Rec))
    };
    let is_ind = !ms.is_empty()
        && if all_ind {
            ms.iter().all(|&m| im(m))
        } else {
            ms.iter().any(|&m| im(m))
        };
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
        rk!(has_l(dep), QU);
        let drep = *rep_of.get(&dep).unwrap_or(&dep);
        if drep == rep {
            rk!(is_ind, QY);
            continue;
        }
        if seen.insert(drep) {
            dr.push(drep);
        }
    }
    Ok(dr)
}
pub(super) fn topo_dfs<F: FnMut(u32) -> R<V<u32>>, D: Fn(u32) -> String>(
    roots: &[u32],
    rep_of: &M<u32, u32>,
    bm: &M<u32, V<u32>>,
    max_d: usize,
    mut cdeps: F,
    disp: D,
) -> R<V<V<u32>>> {
    let (mut st, mut out, mut tot) = (M::new(), vec![], 0usize);
    for &rn in roots {
        let rr = *rep_of.get(&rn).unwrap_or(&rn);
        if st.get(&rr).copied().unwrap_or(VS::U) == VS::D {
            continue;
        }
        let rdeps = cdeps(rr)?;
        st.insert(rr, VS::I);
        let mut stk = vec![(rr, rdeps, 0usize)];
        while let Some((rep, deps, nx)) = stk.last_mut() {
            if *nx < deps.len() {
                let nr = deps[*nx];
                *nx += 1;
                match st.get(&nr).copied().unwrap_or(VS::U) {
                    VS::D => continue,
                    VS::I => return kfail(QY, format!("cyc `{}`", disp(nr))),
                    VS::U => {
                        let nd = cdeps(nr)?;
                        st.insert(nr, VS::I);
                        stk.push((nr, nd, 0));
                    }
                }
            } else {
                let done = *rep;
                stk.pop();
                st.insert(done, VS::D);
                let ms = bm.get(&done).cloned().unwrap_or_else(|| vec![done]);
                tot = tot.saturating_add(ms.len());
                rk!(tot <= max_d, QM);
                out.push(ms);
            }
        }
    }
    Ok(out)
}
pub(super) fn push_unique(v: &mut V<u32>, x: u32) {
    if !v.contains(&x) {
        v.push(x);
    }
}
pub(super) fn scc_kind_rank(k: O<DK>) -> u8 {
    match k {
        Some(DK::Ind) => 0,
        Some(DK::Ctor) => 1,
        Some(DK::Rec) => 2,
        _ => 3,
    }
}
pub(super) fn mdrv_err(err: DCE, l: &Kl, ax: &'static str, dm: bool) -> Ne {
    let g = |a, b| if dm { a } else { b };
    kerr(
        match err {
            DCE::DepthExceeded => QD,
            DCE::FuelExhausted | DCE::InvalidLimits => QK,
            DCE::UniverseArityMismatch => QV,
            DCE::InvalidNatLit => QZ,
            DCE::UnboundBVar => QB,
            DCE::UnknownConst => QU,
            DCE::NotAType => QS,
            DCE::NotAFunction => QF,
            DCE::TheoremNotProp => QN,
            DCE::ForbiddenAxiom | DCE::ForgedAxiomDigest => ax,
            DCE::InvalidProj => QJ,
            DCE::IllegalPropElim => QE,
            DCE::InvalidQuot => QQ,
            DCE::InvalidInd => QI,
            DCE::UnpinnedNestedInductive => g(E_DELTA_UNPINNED_NESTED_INDUCTIVE, QI),
            DCE::UnpinnedLiteralType => g(QZ, QI),
            DCE::InvalidCtor | DCE::NonStrictlyPositive => QC,
            DCE::InvalidRec => QR,
            DCE::DuplicateLevelParam => QP,
            DCE::ArenaCapacityExceeded => QA,
            DCE::DeclLimitExceeded => QM,
            DCE::DeltaBaseHashMismatch | DCE::DeltaBaseCountMismatch => {
                g(E_DELTA_BASE_CLOSURE_MISMATCH, QT)
            }
            DCE::DeltaDuplicateDecl => g(E_DELTA_DUPLICATE_DECL, QT),
            DCE::DeltaShadowsBaseDecl => g(E_DELTA_SHADOWS_BASE_DECL, QT),
            DCE::StatementBindingInvalid => g(E_NOSTD_OPTB_STMT_MISMATCH, QT),
            DCE::DeltaDagCycle => g(QY, QT),
            DCE::TypeMismatch | DCE::InvalidDecl => QT,
        },
        format!("drv({err:?},{},{})", l.max_steps, l.max_depth),
    )
}
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V<u32>>> {
    let g = |x| dag.get_decl(x);
    rk!(
        !roots.is_empty() && roots.iter().all(|&r| g(r).is_some()),
        QU
    );
    let (mut rep, mut bm, mut ibp): (M<u32, u32>, M<u32, V<u32>>, M<u32, (V<u32>, V<u32>)>) =
        (M::new(), M::new(), M::new());
    for &nm in dag.decl_order() {
        let Some((_, all, cs, _)) = g(nm).and_then(|d| d.detail.as_ind()) else {
            continue;
        };
        let Some(&p) = all.first().filter(|_| {
            all.contains(&nm)
                && all.iter().all(|&s| {
                    g(s).and_then(|d| d.detail.as_ind())
                        .is_some_and(|(_, sa, _, _)| sa == all)
                })
        }) else {
            continue;
        };
        let (ball, ms) = ibp.entry(p).or_insert_with(|| (all.to_vec(), vec![]));
        rk!(ball.as_slice() == all, QI);
        for x in all.iter().copied().chain(cs.iter().copied().filter(|&c| {
            g(c).and_then(|d| d.detail.as_ctor())
                .is_some_and(|(i, _, _, _)| i == nm)
        })) {
            push_unique(ms, x);
        }
    }
    for &nm in dag.decl_order() {
        if let Some((all, _, _)) = g(nm).and_then(|d| d.detail.as_rec()) {
            if let Some((_, ms)) = all
                .first()
                .and_then(|p| ibp.get_mut(p))
                .filter(|(b, _)| b.as_slice() == all)
            {
                push_unique(ms, nm);
            }
        }
    }
    for (p, (ball, mut ms)) in ibp {
        let b = ball.as_slice();
        ms.sort_by_key(|&m| scc_kind_rank(g(m).map(|d| d.kind)));
        for &m in &ms {
            let d = &g(m).k(QI)?.detail;
            let ok = d.as_ind().is_some_and(|(_, a, _, _)| a == b)
                || d.as_rec().is_some_and(|(a, _, _)| a == b)
                || d.as_ctor().is_some_and(|(i, _, _, _)| b.contains(&i));
            rk!(ok && rep.insert(m, p).is_none(), QI);
        }
        bm.insert(p, ms);
    }
    for &nm in dag.decl_order() {
        if !rep.contains_key(&nm) {
            rep.insert(nm, nm);
            bm.insert(nm, vec![nm]);
        }
    }
    topo_dfs(
        roots,
        &rep,
        &bm,
        l.max_decls,
        |r| scc_deps(dag, r, &rep, &bm, |_| false, |d| g(d).is_some(), false),
        |id| dag.dp(id),
    )
}
pub(super) fn ax_mask(m: u8) -> V<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .enumerate()
        .filter(|&(i, _)| (m & (1u8 << i)) != 0)
        .map(|(_, &a)| a.to_string())
        .collect()
}
pub fn check_export_dag_kernel(dag: &Dag, r: &str, l: &Kl) -> R<Nkr> {
    check_export_dag_kernel_with_mode(dag, r, l, Em::Standard)
}
pub fn check_export_dag_kernel_with_mode(dag: &Dag, r: &str, l: &Kl, m: Em) -> R<Nkr> {
    check_export_dag_kernel_with_observer(dag, r, l, m, &mut NoOp)
}
pub fn check_export_dag_kernel_with_observer<O: UnfoldObserver>(
    dag: &Dag,
    root: &str,
    l: &Kl,
    m: Em,
    o: &mut O,
) -> R<Nkr> {
    vlim(l)?;
    let rn = dag.lk(root).k(QU)?;
    let topo = topo_multi(dag, &[rn], l)?;
    let mut ch = KC::new(Kes::Full(dag), *l, m, o, None, 0);
    let (mut cd, mut ct, mut cdf, mut am) = (0, 0, 0, 0u8);
    for &nm in topo.iter().flatten() {
        let d = dag.get_decl(nm).k(QU)?;
        am |= ch.cdecl_ctx(d, "decl")?.permitted_axiom_bit;
        cd += 1;
        cnt_dk(d.kind, &mut ct, &mut cdf);
    }
    Ok(Nkr {
        target_root: root.to_string(),
        checked_decls: cd,
        checked_theorems: ct,
        checked_defs: cdf,
        axioms_used: ax_mask(am),
        steps_used: ch.st,
        expr_nodes_allocated: ch.ex.len(),
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseCheckpointRoots<'a> {
    AllDeclsInDag,
    ReachableFrom(&'a [&'a str]),
}
pub struct BaseEnvCheckpoint {
    closure_blake3: B3,
    base_decl_names: S<String>,
    vids: S<u32>,
    sids: V<u32>,
    bmask: u8,
    bam: M<u32, u8>,
    xnm: M<String, u32>,
    bd: Dag,
    lv: FLA,
    ex: FEA,
    lm: M<u64, LId>,
    em: M<u64, EId>,
    cc: Caches,
    bp: [bool; 2],
    op: [bool; 8],
    axioms_used: V<String>,
    checked_theorems: usize,
    checked_defs: usize,
    steps_used: u64,
}
impl_getters!(BaseEnvCheckpoint {
    copy closure_blake3: B3,
    copy checked_theorems: usize,
    copy checked_defs: usize,
    copy steps_used: u64,
    ref base_decl_names: S<String>,
    ref axioms_used: [String],
});
impl Bcp {
    pub fn base_decl_count(&self) -> usize {
        self.base_decl_names.len()
    }
    pub fn expr_nodes_allocated(&self) -> usize {
        self.ex.nodes.len()
    }
    fn lk_disp(&self, d: &str) -> O<u32> {
        if d.is_empty() {
            Some(0)
        } else {
            self.bd.lk(d).or_else(|| self.xnm.get(d).copied())
        }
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
    pub struct BinaryDeltaKernelReport {
        copy base_closure_blake3: B3,
        copy delta_payload_blake3: B3,
        raw target_root: O<String>,
        copy base_decl_count: usize,
        copy delta_checked_decls: usize,
        copy delta_checked_theorems: usize,
        copy delta_checked_defs: usize,
        ref axioms_used: V<String> => [String],
        raw target_axioms_used: O<V<String>>,
        copy meaning_closure_blake3: O<B3>,
        copy steps_used: u64,
        copy delta_expr_nodes_allocated: usize,
        copy total_expr_nodes_in_env: usize,
        copy delta_wire_bytes: usize,
    }
}
impl Bdr {
    pub fn target_axioms_used(&self) -> O<&[String]> {
        self.target_axioms_used.as_deref()
    }
    pub fn target_root(&self) -> O<&str> {
        self.target_root.as_deref()
    }
}
pub(super) fn dlim(l: Kl) -> DL {
    let Kl {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = l;
    DL {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    }
}
fn vlim(l: &Kl) -> R<()> {
    validate_driver_limits(dlim(*l)).k(QK)
}
fn no_dbit(v: u64, b: u64) -> R<()> {
    rk!((v & b) == 0, QA);
    Ok(())
}
fn ax_bit(nm: &str) -> O<u8> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .position(|&a| a == nm)
        .map(|i| 1u8 << i)
}
pub fn checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: usize, l: &Kl) -> R<Bcp> {
    checkpoint_base_env_with_mode(n, r, m, l, Em::Standard)
}
pub fn checkpoint_base_env_with_mode(n: &[u8], r: Bcr<'_>, m: usize, l: &Kl, em: Em) -> R<Bcp> {
    checkpoint_base_dag_with_mode(
        Dag::parse_ndjson(n, m).map_err(|e| kerr(e.code, e.message))?,
        r,
        l,
        em,
    )
}
pub fn checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> R<Bcp> {
    checkpoint_base_dag_with_mode(d, r, l, Em::Standard)
}
pub fn checkpoint_base_dag_with_mode(bd: Dag, roots: Bcr<'_>, l: &Kl, em: Em) -> R<Bcp> {
    vlim(l)?;
    let rids: V<u32> = match roots {
        Bcr::AllDeclsInDag => {
            rk!(!bd.decl_order().is_empty(), QU);
            bd.decl_order().to_vec()
        }
        Bcr::ReachableFrom(rs) => {
            rk!(!rs.is_empty(), QU);
            rs.iter().map(|&r| bd.lk(r).k(QU)).collect::<R<_>>()?
        }
    };
    let topo = topo_multi(&bd, &rids, l)?;
    let (mut vids, mut bnames, mut xnm, mut bmask, mut cth, mut cdf) =
        (S::new(), S::new(), M::new(), 0u8, 0, 0);
    let (lv, ex, lm, em_m, cc, bp, op, steps_used) = {
        let mut ch = KC::new(Kes::Full(&bd), *l, em, NoOp, None, 0);
        for &nm in topo.iter().flatten() {
            let d = bd.get_decl(nm).k(QU)?;
            for v in once(d.type_expr).chain(d.value_expr) {
                no_dbit(v, D_IBIT)?;
            }
            bmask |= ch.cdecl_ctx(d, "base")?.permitted_axiom_bit;
            vids.insert(nm);
            for &id in once(&nm).chain(lp(d)) {
                no_dbit(id as u64, D_NBIT as u64)?;
                let s = bd.dp(id);
                if bd.lk(&s).is_none() {
                    xnm.insert(s, id);
                }
            }
            cnt_dk(d.kind, &mut cth, &mut cdf);
            bnames.insert(bd.dp(nm));
        }
        for &eid in ch.lm.keys().chain(ch.emp.keys()) {
            no_dbit(eid, D_IBIT)?;
        }
        let bp = [(0, false), (3, true)]
            .map(|(i, s)| ch.ns[i].is_some_and(|n| vids.contains(&n)) && ch.pbi(s));
        let op = if bp[0] {
            core::array::from_fn(|i| {
                bd.lk(NAT_OPS[i].0).is_some_and(|id| vids.contains(&id)) && ch.pno(i)
            })
        } else {
            [false; 8]
        };
        (
            FLA {
                n: ch.lv.n,
                i: ch.lv.i,
            },
            FEA {
                nodes: ch.ex.nodes,
                it: ch.ex.it,
            },
            ch.lm,
            ch.emp,
            ch.cc,
            bp,
            op,
            ch.st,
        )
    };
    let closure_blake3 =
        compute_base_closure_blake3(&bd, &bnames).map_err(|e| kerr(e.code, e.message))?;
    let sids = vids.iter().copied().collect();
    let bam = base_ax_masks(&bd, &topo, &vids)?;
    Ok(Bcp {
        closure_blake3,
        base_decl_names: bnames,
        vids,
        sids,
        bmask,
        bam,
        xnm,
        bd,
        lv,
        ex,
        lm,
        em: em_m,
        cc,
        bp,
        op,
        axioms_used: ax_mask(bmask),
        checked_theorems: cth,
        checked_defs: cdf,
        steps_used,
    })
}
fn base_ax_masks(dag: &Dag, topo: &[V<u32>], ver: &S<u32>) -> R<M<u32, u8>> {
    let gm = |m: &M<u32, u8>, k: &u32| m.get(k).copied().unwrap_or(0);
    let (mut ms, mut dc): (M<u32, u8>, M<u32, V<u32>>) = (M::new(), M::new());
    for blk in topo {
        for &d in blk {
            let decl = dag.get_decl(d).k(QU)?;
            let mut raw = S::new();
            cdeps_k(
                dag,
                once(decl.type_expr).chain(decl.value_expr),
                false,
                &mut raw,
            )?;
            let deps: V<u32> = raw
                .into_iter()
                .filter(|x| *x != d && ver.contains(x))
                .collect();
            let sm = if decl.kind == DK::Axiom {
                ax_bit(&dag.dp(d)).k(QX)?
            } else {
                0
            };
            ms.insert(d, deps.iter().fold(sm, |m, x| m | gm(&ms, x)));
            dc.insert(d, deps);
        }
        if blk.len() <= 1 {
            continue;
        }
        while blk.iter().fold(false, |ch, &d| {
            let (o, m) = (
                gm(&ms, &d),
                dc[&d].iter().fold(gm(&ms, &d), |a, x| a | gm(&ms, x)),
            );
            (o != m && {
                ms.insert(d, m);
                true
            }) || ch
        }) {}
    }
    Ok(ms)
}
mod delta_verify;
pub use delta_verify::{
    derive_delta_meaning_closure_blake3, verify_binary_delta_export,
    verify_binary_delta_export_with_code_binding, verify_binary_delta_export_with_mode,
    verify_binary_delta_export_with_observer, verify_delta_against_base_checkpoint,
    DeltaCodeBinding, DELTA_MEANING_CLOSURE_DOMAIN, E_DELTA_CODE_BINDING_MISMATCH,
    E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH,
};
macro_rules! fwd_k {
    ($($m:ident $(<$g:ident: $b:path>)? ($($a:ident : $t:ty),*) -> $r:ty => $f:ident ($($p:ident),* ; $($q:ident),*));+ $(;)?) => {
        impl crate::ports::NoStdLeanKernel {
            $(pub fn $m$(<$g: $b>)?(&self, $($a: $t),*) -> R<$r> {
                $f($($p,)* self.eval_mode() $(, $q)*)
            })+
        }
    };
}
fwd_k!(
    checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: usize, l: &Kl) -> Bcp
        => checkpoint_base_env_with_mode(n, r, m, l ; );
    checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> Bcp
        => checkpoint_base_dag_with_mode(d, r, l ; );
    verify_binary_delta_export(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr
        => verify_binary_delta_export_with_mode(b, d, p ; );
    verify_binary_delta_export_with_observer<O: UnfoldObserver>(b: &Bcp, d: &[u8], p: &Dvp, o: &mut O) -> Bdr
        => verify_binary_delta_export_with_observer(b, d, p ; o);
    verify_binary_delta_export_with_code_binding(b: &Bcp, d: &[u8], p: &Dvp, bd: &DeltaCodeBinding, c: &[u8]) -> Bdr
        => verify_binary_delta_export_with_code_binding(b, d, p ; bd, c);
    verify_delta_against_base_checkpoint(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr
        => verify_binary_delta_export_with_mode(b, d, p ; );
);
