#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::*,
    option_b_dag::{t::*, *},
    recipe::*,
};
use core::{cmp::Ordering as Ord, iter::once};
use noble_pcc_elf_core::{
    dag_scc_core::*,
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
macro_rules! rk {
    ($c:expr, $k:expr) => {
        if !($c) {
            return kf($k);
        }
    };
}
macro_rules! rf {
    ($c:expr) => {
        if !($c) {
            return Ok(false);
        }
    };
}
macro_rules! rn {
    ($c:expr) => {
        if !($c) {
            return Ok(None);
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
macro_rules! onf {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return Ok(false),
        }
    };
}
macro_rules! mk {
    ($e:expr) => {
        $e.map_err(|e| kerr(e.code, e.message))
    };
}
pub_codes!(
    E_KERNEL_UNKNOWN_CONST => QU,
    E_KERNEL_CYCLIC_DECL => QY,
    E_KERNEL_FORBIDDEN_AXIOM => QX,
    E_KERNEL_UNBOUND_LEVEL_PARAM => QP,
    E_KERNEL_LEVEL_ARITY_MISMATCH => QL,
    E_KERNEL_UNIVERSE_ARITY_MISMATCH => QV,
    E_KERNEL_TYPE_MISMATCH => QT,
    E_KERNEL_THEOREM_NOT_PROP => QN,
    E_KERNEL_NOT_A_TYPE => QS,
    E_KERNEL_NOT_A_FUNCTION => QF,
    E_KERNEL_INVALID_PROJ => QJ,
    E_KERNEL_ILLEGAL_PROP_ELIM => QE,
    E_KERNEL_INVALID_NAT_LIT => QZ,
    E_KERNEL_INVALID_QUOT => QQ,
    E_KERNEL_INVALID_IND => QI,
    E_KERNEL_INVALID_CTOR => QC,
    E_KERNEL_INVALID_REC => QR,
    E_KERNEL_UNBOUND_BVAR => QB,
    E_KERNEL_FUEL_EXHAUSTED => QK,
    E_KERNEL_DEPTH_EXCEEDED => QD,
    E_KERNEL_ALLOC_EXCEEDED => QA,
    E_KERNEL_DECL_LIMIT_EXCEEDED => QM,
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
type R<T = ()> = Result<T, Ne>;
type VE = V<E>;
type IB = (u32, E, E);
type Caches = [M<E, E>; 3];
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
fn hv(d: &Ed) -> B {
    d.value_expr.is_some()
}
const fn memo_idx(k: Mk) -> U {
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
        max_depth: U,
        max_expr_nodes: U,
        max_decls: U,
    }
    pub struct DeltaUnfoldEvent { decl_name: String, context: Uc }
    pub struct DeltaVerifyPolicy {
        target_root: O<String>,
        expected_statement: O<OptionBNoStdExprAst>,
        max_wire_bytes: U,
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
der_c! {
    pub enum KernelEvalMode { Standard, PlainWayNoMemo }
    pub enum DeltaUnfoldContext { Whnf, DefEqLeft, DefEqRight }
    #[derive(Default)]
    pub struct NoOpUnfoldObserver;
    #[derive(PartialOrd, Ord, Hash)]
    struct L(u32);
    #[derive(PartialOrd, Ord, Hash)]
    struct E(u32);
    pub enum BaseCheckpointRoots<'a> { AllDeclsInDag, ReachableFrom(&'a [&'a str]) }
}
impl Em {
    pub const fn uses_memos_and_fastpaths(self) -> B {
        matches!(self, Self::Standard)
    }
}
pub trait UnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: Uc);
}
impl<T: UnfoldObserver> UnfoldObserver for &mut T {
    const IS_NOOP: B = T::IS_NOOP;
    fn on_delta_unfold(&mut self, d: &str, c: Uc) {
        (**self).on_delta_unfold(d, c);
    }
}
impl UnfoldObserver for NoOpUnfoldObserver {
    const IS_NOOP: B = true;
    fn on_delta_unfold(&mut self, _: &str, _: Uc) {}
}
sealed_record! {
    pub struct RecordingUnfoldObserver {
        ref events: V<DeltaUnfoldEvent> => [DeltaUnfoldEvent],
        copy max_events: U,
        copy total_unfolds: u64,
        copy dropped_events: u64,
    }
}
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: U) -> Self {
        Self {
            events: vec![],
            max_events,
            total_unfolds: 0,
            dropped_events: 0,
        }
    }
    im! { s; pub unfolded_decl_names() -> S<String> => s.events.iter().map(|e| e.decl_name.clone()).collect(); }
}
impl UnfoldObserver for RecordingUnfoldObserver {
    const IS_NOOP: B = false;
    fn on_delta_unfold(&mut self, dn: &str, ctx: Uc) {
        let s = self;
        s.total_unfolds = s.total_unfolds.saturating_add(1);
        if s.events.len() < s.max_events {
            s.events.push(DeltaUnfoldEvent {
                decl_name: dn.into(),
                context: ctx,
            });
        } else {
            s.dropped_events = s.dropped_events.saturating_add(1);
        }
    }
}
pub fn guard_delta_unfold_observed<T: UnfoldObserver>(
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
define_coded_error!(NoStdKernelError);
pub(super) fn kerr(code: &'static str, msg: impl Into<String>) -> Ne {
    Ne::new(code, msg)
}
fn kf<T>(c: &'static str) -> R<T> {
    Err(kerr(c, c))
}
trait KErrExt<T>: Sized {
    fn into_opt(self) -> O<T>;
    fn k(self, c: &'static str) -> R<T> {
        self.into_opt().ok_or_else(|| kerr(c, c))
    }
}
impl<T> KErrExt<T> for O<T> {
    fn into_opt(self) -> O<T> {
        self
    }
}
impl<T, X> KErrExt<T> for Result<T, X> {
    fn into_opt(self) -> O<T> {
        self.ok()
    }
}
fn to_us(v: u64, c: &'static str) -> R<U> {
    U::try_from(v).k(c)
}
sealed_record! {
    pub struct NoStdKernelReport {
        ref target_root: String => str,
        copy checked_decls: U,
        copy checked_theorems: U,
        copy checked_defs: U,
        ref axioms_used: V<String> => [String],
        copy steps_used: u64,
        copy expr_nodes_allocated: U,
    }
}
fn mle(err: KLE) -> Ne {
    use KLE::*;
    let c = match err {
        FuelExhausted | DepthExceeded | InvalidLevelId | LevelDagCycle | OffsetOverflow => QD,
        _ => QY,
    };
    kerr(c, c)
}
fn lslot<'a, T>(b: &'a [T], d: &'a [T], id: u32) -> &'a T {
    match check_checkpoint_and_expr_bounds(b.len(), d.len(), id)
        .and_then(|t| resolve_layered_expr_slot(id, b.len(), t.saturating_sub(b.len())))
    {
        Ok(ArenaSlotLocation::Base(i)) => &b[i],
        Ok(ArenaSlotLocation::Delta(i)) => &d[i],
        Err(_) => &d[id as U],
    }
}
struct FLA {
    n: V<LN>,
    i: M<LN, L>,
}
struct LA<'b> {
    b: O<&'b FLA>,
    n: V<LN>,
    i: M<LN, L>,
    m: U,
}
impl<'b> LA<'b> {
    fn new(b: O<&'b FLA>, m: U) -> Self {
        let z = level_node_zero();
        let (n, i) = if b.is_some() {
            (vec![], M::new())
        } else {
            (vec![z], M::from([(z, L(0))]))
        };
        Self { b, n, i, m }
    }
    im! {
        l;
        bs() -> &[LN] => l.b.map_or(&[], |b| &b.n);
        get(id: L) -> LN => *lslot(l.bs(), &l.n, id.0);
        ip(id: L, d: U) -> O<u32> => {
            if d > 64 { return None; }
            let LN { kind, a, b } = l.get(id);
            match kind {
                LK::Zero | LK::Param => None,
                LK::Succ => l.ip(L(a), d + 1),
                LK::Max => l.ip(L(a), d + 1).or_else(|| l.ip(L(b), d + 1)),
                LK::IMax => match l.get(L(b)) {
                    LN { kind: LK::Param, a: p, b: _ } => Some(p),
                    _ => l.ip(L(b), d + 1).or_else(|| l.ip(L(a), d + 1)),
                },
            }
        };
    }
    fn al(&mut self, nd: LN) -> R<L> {
        let l = self;
        if let Some(&id) = l.b.and_then(|b| b.i.get(&nd)).or_else(|| l.i.get(&nd)) {
            return Ok(id);
        }
        let id = check_arena_alloc_capacity(l.bs().len(), l.n.len(), l.m).k(QA)?;
        l.n.push(nd);
        l.i.insert(nd, L(id));
        Ok(L(id))
    }
    fn sc(&mut self, a: L) -> R<L> {
        self.al(level_node_succ(a.0))
    }
    fn pm(&mut self, p: u32) -> R<L> {
        self.al(level_node_param(p))
    }
    im! {
        mut l;
        off(b: L, o: u32) -> R<L> => (0..o).try_fold(b, |x, _| l.sc(x));
        eq(a: L, b: L) -> R<B> => Ok(a == b || (l.leq(a, b, 0, 0)? && l.leq(b, a, 0, 0)?));
        inst(id: L, ps: &[u32], args: &[L], d: U) -> R<L> => {
            rk!(ps.len() == args.len(), QV);
            if ps.is_empty() { return Ok(id); }
            rk!(d <= 128, QD);
            let LN { kind, a, b } = l.get(id);
            match kind {
                LK::Zero => Ok(id),
                LK::Param => Ok(ps.iter().position(|&p| p == a).map_or(id, |i| args[i])),
                LK::Succ => { let na = l.inst(L(a), ps, args, d + 1)?; l.sc(na) }
                LK::Max | LK::IMax => {
                    let (na, nb) = (l.inst(L(a), ps, args, d + 1)?, l.inst(L(b), ps, args, d + 1)?);
                    if matches!(kind, LK::Max) { l.max(na, nb) } else { l.imax(na, nb) }
                }
            }
        };
    }
    fn nz(&self, id: L, d: U) -> B {
        vl_nz(self.bs(), &self.n, id.0, 65usize.saturating_sub(d) as u32).unwrap_or(false)
    }
    fn max(&mut self, a: L, b: L) -> R<L> {
        use MaxReduction::*;
        let l = self;
        match classify_max_rule(l.bs(), &l.n, a.0, b.0, 256).map_err(mle)? {
            First => Ok(a),
            Second => Ok(b),
            KeepMax => l.al(level_node_max(a.0, b.0)),
            ShiftCommon {
                base_a,
                rem_a,
                base_b,
                rem_b,
                common,
            } => {
                let (ar, br) = (l.off(L(base_a), rem_a)?, l.off(L(base_b), rem_b)?);
                let m = l.max(ar, br)?;
                l.off(m, common)
            }
        }
    }
    fn imax(&mut self, a: L, b: L) -> R<L> {
        use IMaxReduction::*;
        let l = self;
        match classify_imax_rule(l.bs(), &l.n, a.0, b.0, 256).map_err(mle)? {
            Zero => Ok(L(0)),
            Second => Ok(b),
            MaxOfBoth => l.max(a, b),
            KeepIMax => l.al(level_node_imax(a.0, b.0)),
        }
    }
    fn leq(&mut self, a: L, b: L, bal: i64, d: U) -> R<B> {
        let l = self;
        rk!(d <= 96, QD);
        if a == b && bal >= 0 {
            return Ok(true);
        }
        if let Some(p) = l.ip(a, 0).or_else(|| l.ip(b, 0)) {
            let (a0, b0) = (l.inst(a, &[p], &[L(0)], 0)?, l.inst(b, &[p], &[L(0)], 0)?);
            rf!(l.leq(a0, b0, bal, d + 1)?);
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
    fn z(&mut self, a: L) -> R<B> {
        if self.ip(a, 0).is_none() {
            is_strict_prop_sort(self.bs(), &self.n, a.0, 97).map_err(mle)
        } else {
            self.eq(a, L(0))
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KE {
    BVar(u32),
    FVar(u32),
    Sort(L),
    Const(u32, V<L>),
    App(E, E),
    Lam(E, E),
    Pi(E, E),
    Let(E, E, E),
    Nat(String),
    Str(String),
    Proj(u32, u64, E),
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
fn hke(e: &KE) -> u64 {
    let m = |h, v: u32| mix(h, v as u64);
    match e {
        BVar(i) => m(0x101, *i),
        FVar(i) => m(0x202, *i),
        Sort(l) => m(0x303, l.0),
        Const(n, us) => us
            .iter()
            .fold(mix(m(0x404, *n), us.len() as u64), |h, u| m(h, u.0)),
        App(a, b) | Lam(a, b) | Pi(a, b) => m(
            m(
                match e {
                    App(_, _) => 0x505,
                    Lam(_, _) => 0x606,
                    _ => 0x707,
                },
                a.0,
            ),
            b.0,
        ),
        Let(t, v, b) => m(m(m(0x808, t.0), v.0), b.0),
        Nat(s) | Str(s) => sm64(s.bytes().fold(
            mix(
                if matches!(e, Nat(_)) { 0x909 } else { 0xa0a },
                s.len() as u64,
            ),
            |h, b| h.wrapping_mul(0x1000_0000_01b3) ^ b as u64,
        )),
        Proj(tn, idx, s) => m(mix(m(0xb0b, *tn), *idx), s.0),
    }
}
fn chk_sent(idx: U) -> R<u32> {
    rk!(idx < (H_EMP as U), QA);
    Ok(idx as u32)
}
struct Hi(V3);
impl Hi {
    fn probe(s: &[u32], h: u64, mut f: impl FnMut(u32) -> R<O<E>>) -> R<(U, O<E>)> {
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
    fn lk(&self, ns: &[EN], bl: U, e: &KE, h: u64) -> R<O<E>> {
        Ok(Self::probe(&self.0, h, |ent| {
            let li = ent as U;
            rk!(li < ns.len(), QA);
            Ok((ns[li].e == *e)
                .then(|| chk_sent(bl.checked_add(li).k(QA)?).map(E))
                .transpose()?)
        })?
        .1)
    }
    fn res(&mut self, ns: &[EN], h: u64, max: U) -> R<U> {
        let sl = self.0.len();
        if open_addr_should_grow(ns.len(), sl) {
            let mc = max
                .saturating_mul(2)
                .max(H_MIN)
                .checked_next_power_of_two()
                .k(QA)?;
            let nc = sl.checked_mul(2).k(QA)?.min(mc);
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
    m: U,
}
impl<'b> EA<'b> {
    fn new(b: O<&'b FEA>, m: U) -> Self {
        Self {
            b,
            nodes: V::with_capacity(if b.is_some() { 128 } else { 256 }),
            it: Hi(vec![H_EMP; H_MIN]),
            m,
        }
    }
    im! {
        e;
        bs() -> &[EN] => e.b.map_or(&[], |b| &b.nodes);
        base_len() -> U => e.bs().len();
        nd(id: E) -> &EN => lslot(e.bs(), &e.nodes, id.0);
        mt(id: E) -> EM => e.nd(id).m;
        get(id: E) -> &KE => &e.nd(id).e;
    }
    fn len(&self) -> U {
        let (bl, nl) = (self.base_len(), self.nodes.len());
        check_checkpoint_base_le_total(bl, nl).unwrap_or_else(|_| bl.saturating_add(nl))
    }
    fn al(&mut self, e: KE) -> R<E> {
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
        let (mut bv, mut a) = (0, [z; 3]);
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
            App(x, y) | Lam(x, y) | Pi(x, y) => {
                (a[0], a[1]) = (s.mt(*x), s.mt(*y));
                match e {
                    App(_, _) => NK::App,
                    Lam(_, _) => NK::Lam,
                    _ => NK::ForallE,
                }
            }
            Let(t, v, b) => {
                a = [s.mt(*t), s.mt(*v), s.mt(*b)];
                NK::LetE
            }
            Proj(_, _, x) => {
                a[0] = s.mt(*x);
                NK::Proj
            }
        };
        let m = compute_expr_meta(k, bv, a[0], a[1], a[2]).k(QA)?;
        let sl = s.it.res(&s.nodes, h, max)?;
        s.nodes.push(EN { e, m });
        s.it.0[sl] = li;
        Ok(E(id))
    }
}
#[derive(Clone, Copy)]
struct LD {
    id: u32,
    ty: E,
    val: O<E>,
}
fn is_cnat(s: &str) -> B {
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
    im! {
        val k;
        delta() -> O<(&'a Bcp, &'a Deo)> => match k { Self::Full(_) => None, Self::Delta(c, o) => Some((c, o)) };
        bd() -> &'a Dag => match k { Self::Full(d) => d, Self::Delta(c, _) => &c.bd };
        di(id: u64) -> O<(&'a Deo, U)> => Some((k.delta().filter(|_| (id & D_IBIT) != 0)?.1, U::try_from(id & !D_IBIT).ok()?));
        dname(n: u32) -> O<&'a str> => Some(k.delta().filter(|_| (n & D_NBIT) != 0)?.1.ns.get((n & !D_NBIT) as U).map_or("", String::as_str));
        ge(id: u64) -> O<&'a Ex> => k.di(id).map_or_else(|| k.bd().get_expr(id), |(o, i)| o.ex.get(i));
        gd(n: u32) -> O<&'a Ed> => k.bo(n, |o| o.ds.get(&n), |b| b.get_decl(n));
        pin_nest(n: u32) -> B => k.delta().is_none_or(|(c, o)| !o.ds.contains_key(&n) && c.vids.contains(&n)) && k.bd().is_pinned_lean435_nested_decl(n);
        deps(r: u64, d: &mut S3) -> R => cdeps_k(&k, [r], false, d);
        tdig_id(id: u32) -> R<B3> => Ok(
            tdig_env(&k, id, &mut ExportDeclDigestCtx::new(), &mut M::new(), &mut M::new(), 0, false)
                .map_err(|e| kerr(QU, e.message))?
                .0,
        );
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
}
impl EV for Kes<'_> {
    im! {
        k;
        lv(id: u64) -> O<El> => k.di(id).map_or_else(|| k.bd().get_level(id), |(o, i)| o.lv.get(i).copied());
        ex(id: u64) -> O<&Ex> => k.ge(id);
        dc(n: u32) -> O<&Ed> => k.gd(n);
        sb(n: u32) -> O<&[u32]> => k.bo(n, |o| o.sibs.get(&n).map(V::as_slice), |b| b.inductive_siblings(n));
        nm(n: u32, e: &str) -> B => k.dname(n).map_or_else(|| k.bd().nm(n, e), |s| s == e);
        lk(d: &str) -> O<u32> => match k.delta() { None => k.bd().lk(d), Some((c, o)) => c.lk_disp(d).or_else(|| o.by_d.get(d).copied()) };
        dp(n: u32) -> String => k.dname(n).map_or_else(|| k.bd().dp(n), ToString::to_string);
        ed(id: u64) -> O<B3> => (k.delta().is_none() || (id & D_IBIT) == 0).then(|| k.bd().expr_merkle_digest(id).ok()).flatten();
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
        sa.iter()
            .zip(&sb)
            .find_map(|(&(ka, xa, na), &(kb, xb, nb))| {
                let o = cmp_seg(ka, xa, na, kb, xb, nb);
                (o != Ord::Equal).then_some(o)
            })
            .unwrap_or_else(|| sa.len().cmp(&sb.len()))
    }
}
struct DeltaEnvOverlay {
    ns: V<String>,
    by_d: M<String, u32>,
    lv: V<El>,
    ex: V<Ex>,
    ds: M<u32, Ed>,
    ord: V3,
    sibs: M<u32, V3>,
}
struct KC<'a, O_: UnfoldObserver = NoOp> {
    g: Kes<'a>,
    l: Kl,
    em: Em,
    obs: O_,
    st: u64,
    lv: LA<'a>,
    ex: EA<'a>,
    blm: O<&'a M<u64, L>>,
    bem: O<&'a M<u64, E>>,
    lm: M<u64, L>,
    emp: M<u64, E>,
    lc: V<LD>,
    nfv: u32,
    bc: O<&'a Caches>,
    cc: Caches,
    dc: Caches,
    dq: S<(E, E)>,
    ns: [O<u32>; 6],
    bp: [O<B>; 2],
    op: [O<B>; 8],
    ep: u64,
    bep: u64,
}
#[derive(Clone, Copy)]
enum OffsetRewrite<'s> {
    I(&'s [E]),
    A(u32),
}
#[derive(Clone, Copy)]
struct IR<'a> {
    d: &'a Ed,
    np: u64,
    ni: u64,
    all: &'a [u32],
    cs: &'a [u32],
    rec: B,
    refl: B,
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
fn is_st(i: &IR<'_>) -> B {
    is_valid_struct_proj_target(i.rec, i.ni, i.cs.len(), i.all.len(), i.nn)
}
fn ck(e: E, kind: Mk, env_epoch: u64) -> ClosedTermCacheKey {
    ClosedTermCacheKey {
        env_epoch,
        univ_context_hash: 0,
        expr_id: e.0,
        kind,
    }
}
macro_rules! kme {
    ($c:ident; $($f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $(fn $f(&mut self $(, $a: $t)*) -> kme!(@r $($r)?) { let $c = self; $b })+
    };
    (@r $r:ty) => { $r };
    (@r) => { R<E> };
}
impl<'a, T: UnfoldObserver> KC<'a, T> {
    fn new(g: Kes<'a>, l: Kl, em: Em, obs: T, cp: O<&'a Bcp>, ov: U) -> Self {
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
    im! {
        c;
        fast() -> B => c.em.uses_memos_and_fastpaths();
        get(id: E) -> &KE => c.ex.get(id);
        gc(id: E) -> KE => c.get(id).clone();
        cnst(id: E) -> O<(u32, V<L>)> => match c.get(id) { Const(n, us) => Some((*n, us.clone())), _ => None };
        dp(n: u32) -> String => c.g.dp(n);
        dc(e: E) -> (E, VE) => {
            let (mut e, mut a) = (e, vec![]);
            while let App(f, x) = *c.get(e) { a.push(x); e = f; }
            a.reverse();
            (e, a)
        };
        indo(n: u32) -> O<IR<'a>> => match c.g.gd(n)?.detail {
            DD::Ind { num_params: np, num_indices: ni, ref all, ctors: ref cs, is_rec: rec, is_reflexive: refl, num_nested: nn } => {
                Some(IR { d: c.g.gd(n)?, np, ni, all, cs, rec, refl, nn })
            }
            _ => None,
        };
        loc(id: u32) -> O<LD> => c.lc.iter().rev().find(|ld| ld.id == id).copied();
        ctoro(n: u32) -> O<CR<'a>> => {
            let d = c.g.gd(n)?;
            let (ind, ci, np, nf) = d.detail.as_ctor()?;
            Some(CR { d, ind, ci, np, nf })
        };
        ind(n: u32, k: &'static str) -> R<IR<'a>> => c.indo(n).k(k);
        bud() -> DBS => DBS { steps: c.st, max_steps: c.l.max_steps, max_depth: c.l.max_depth };
        axc() -> &'static str => if c.g.delta().is_some() { E_DELTA_FORBIDDEN_AXIOM } else { QX };
        isd(n: u32) -> B => c.g.delta().is_some_and(|(_, o)| o.ds.contains_key(&n));
        mdrv(e: DCE) -> Ne => mdrv_err(e, c.axc(), false);
        pnest(n: u32, nn: u64) -> B => nn != 0 && c.g.pin_nest(n);
        uhint(e: E) -> O<Crh> => match c.get(c.dc(e).0) {
            Const(n, _) => match c.g.gd(*n)?.detail {
                DD::Def { hints: Rh::Abbrev } => Some(Crh::Abbrev),
                DD::Def { hints: Rh::Regular(h) } => Some(Crh::Regular(h)),
                DD::Def { hints: Rh::Opaque } => Some(Crh::Opaque),
                _ => None,
            },
            _ => None,
        };
        cbs(sib: u32, excl: O<&S3>, out: &mut S3) => {
            if let Some(s) = c.indo(sib) { out.extend(s.cs); }
            if let Some(ms) = c.g.sb(sib) { out.extend(ms.iter().copied().filter(|m| excl.is_none_or(|x| !x.contains(m)))); }
        };
    }
    kme! {
        c;
        al(e: KE) => c.ex.al(e);
        ap(f: E, a: E) => c.al(App(f, a));
        aps(f: E, a: &[E]) => a.iter().try_fold(f, |o, &x| c.ap(o, x));
        ap1(f: E, a: &[E], l: E) => { let r = c.aps(f, a)?; c.ap(r, l) };
        cn(n: u32, us: V<L>) => c.al(Const(n, us));
        cna(n: u32, us: V<L>, a: &[E]) => { let k = c.cn(n, us)?; c.aps(k, a) };
        sr(l: L) => c.al(Sort(l));
        pj(tn: u32, i: u64, s: E) => c.al(Proj(tn, i, s));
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
        rd(d: &Ed, p: Dcp<'_>) -> R<Vs> => c.rdd(d, p).map_err(|e| c.mdrv(e));
        lmlps(us: &[L], lps: &[u32]) -> R<B> => { let e = c.alps(lps)?; c.lleq(us, &e) };
        sd(d: U) -> R => { c.chkd(d)?; c.stp() };
        ploc(ty: E, val: O<E>) -> R<(u32, E)> => {
            let id = c.nfv;
            c.nfv = id.checked_add(1).k(QA)?;
            c.lc.push(LD { id, ty, val });
            Ok((id, c.al(FVar(id))?))
        };
        opi(cur: E, k: &'static str, d: U) -> R<(E, E)> => {
            let w = c.wh(cur, d)?;
            match *c.get(w) { Pi(t, b) => Ok((t, b)), _ => kf(k) }
        };
        arr(rd: &'a Ed, rhs: u64, us: &[L], sl: [&[E]; 3], d: U) => {
            let (rr, l) = (c.ie(rhs, d)?, lp(rd));
            let r = c.ilv(rr, l, us, d)?;
            sl.into_iter().try_fold(r, |o, xs| c.aps(o, xs))
        };
        iws(ty: E, ch: B, d: U) -> R<O<L>> => {
            let w = c.iw(ty, ch, d + 1)?;
            Ok(match *c.get(w) { Sort(u) => Some(u), _ => None })
        };
        iprop(ty: E, d: U) -> R<B> => match c.iws(ty, false, d)? { Some(u) => c.lv.z(u), None => Ok(false) };
        iba(ty: E, val: O<E>, body: E, ch: B, nd: U) => c.wloc(ty, val, |c, fid, fv| {
            let op = c.i1(body, fv)?;
            let bt = c.inf(op, ch, nd)?;
            c.a1(bt, fid, nd)
        });
        mkb(bs: &[IB], body: E, lam: B) => bs.iter().rev().try_fold(body, |b, &(fid, _, dom)| {
            let abs = c.a1(b, fid, 0)?;
            c.al(if lam { Lam(dom, abs) } else { Pi(dom, abs) })
        });
        mkp(tys: &[E], body: E) => tys.iter().rev().try_fold(body, |b, &ty| c.al(Pi(ty, b)));
        cpt(cur: E, ps: &[IB], cs: B, k: &'static str) => ps.iter().try_fold(cur, |cur, &(_, pfv, pdom)| {
            let (dom, body) = c.opi(cur, k, 0)?;
            if cs { c.es0(dom)?; }
            rk!(c.dq0(dom, pdom)?, k);
            c.i1(body, pfv)
        });
        ppis(cur: E, a: &[E], k: &'static str, d: U) => a.iter().try_fold(cur, |cur, &x| {
            let (_, body) = c.opi(cur, k, d)?;
            c.i1(body, x)
        });
        pb(ty: E, bs: &mut V<IB>, fvs: &mut VE) => { let (fid, fv) = c.pl(ty)?; bs.push((fid, fv, ty)); fvs.push(fv); Ok(fv) };
        orcf(cnm: u32, pf: &[E]) -> R<(V<IB>, VE, E)> => {
            let ct = c.ctoro(cnm).k(QR)?;
            let (nf, cc) = (to_us(ct.nf, QR)?, c.ie0(ct.d.type_expr)?);
            let cc = c.ppis(cc, pf, QR, 0)?;
            c.opis(cc, nf, false, QR)
        };
        fdeq(d: U, t: E, s: E, sort: O<L>) -> R<DA> => c.sdeq(
            d,
            DI::FastCheck {
                lhs_id: t.0, rhs_id: s.0, lhs_is_sort_or_pi: false, rhs_is_sort_or_pi: false,
                has_inferred_sort: sort.is_some(), sort_level: sort.map_or(0, |u| u.0), level_fuel: 256,
            },
        );
        pirr(t: E, s: E, d: U) -> R<O<B>> => {
            let (nd, sp) = (d + 1, |e: &KE| matches!(e, Sort(_) | Pi(_, _)));
            rn!(!sp(c.get(t)) && !sp(c.get(s)));
            let tt = c.inf(t, false, nd)?;
            let u = on!(c.iws(tt, false, d)?);
            match c.fdeq(d, t, s, Some(u))? {
                DA::ReturnBool(b) => Ok(Some(b)),
                DA::ApplyProofIrrelCheckTypes => { let st = c.inf(s, false, nd)?; Ok(Some(c.deq(tt, st, nd)?)) }
                _ => Ok(None),
            }
        };
        deq(t: E, s: E, d: U) -> R<B> => {
            let p = if t <= s { (t, s) } else { (s, t) };
            if c.fast() && c.dq.contains(&p) { return Ok(true); }
            let eq = c.dequ(t, s, d)?;
            if eq && c.fast() && c.dq.len() < 65_536 && c.ex.mt(t).loose_bvar_range == 0 && c.ex.mt(s).loose_bvar_range == 0 {
                c.dq.insert(p);
            }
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
        oipl(ind: IR<'_>, k: &'static str) -> R<(V<IB>, VE, L)> => {
            let (np, ni) = (to_us(ind.np, k)?, to_us(ind.ni, k)?);
            rk!(np.saturating_add(ni) <= c.l.max_depth, k);
            let rt = c.ie0(ind.d.type_expr)?;
            let (ps, pfvs, cur) = c.opis(rt, np, true, k)?;
            let lvl = c.svd(|ch| {
                let (_, _, t) = ch.opis(cur, ni, true, k)?;
                let w = ch.wh0(t)?;
                match *ch.get(w) { Sort(u) => Ok(u), _ => kf(k) }
            })?;
            Ok((ps, pfvs, lvl))
        };
        rqc(nm: &str, ek: Qk, u: L) => {
            let q = c.g.lk(nm).k(QQ)?;
            rk!(c.g.gd(q).is_some_and(|qd| matches!(qd.detail, DD::Quot { quot_kind } if quot_kind == ek)), QQ);
            c.cn(q, vec![u])
        };
        enat(e: E, d: U) -> R<O<u128>> => {
            let nd = d + 1;
            let w = c.wh(e, nd)?;
            match c.gc(w) {
                Nat(s) => Ok(is_cnat(&s).then(|| s.parse::<u128>().ok()).flatten()),
                Const(n, us) if us.is_empty() && Some(n) == c.ns[1] => Ok(Some(0)),
                App(f, a) if matches!(c.get(f), Const(n, us) if us.is_empty() && Some(*n) == c.ns[2]) => {
                    Ok(c.enat(a, nd)?.and_then(|n| n.checked_add(1)))
                }
                _ => Ok(None),
            }
        };
        vlps(r: u64, alw: &S3) -> R => {
            use Ex::*;
            let (mut st, mut vis) = (vec![r], S::new());
            while let Some(id) = st.pop() {
                if !vis.insert(id) { continue; }
                c.stp()?;
                let e = c.g.ge(id).k(QU)?;
                match e {
                    Sort(l) => { c.il(*l, Some(alw), 0)?; }
                    Const { name: _, us } => us.iter().try_for_each(|&u| c.il(u, Some(alw), 0).map(|_| ()))?,
                    Lit(Elit::NatVal(s)) if !is_cnat(s) => return kf(QZ),
                    _ => push_ekids(e, &mut st),
                }
            }
            Ok(())
        };
        isse(ind: IR<'a>) -> R<B> => {
            rf!(ind.all.len() == 1 && ind.nn == 0 && ind.cs.len() <= 1);
            let Some(&c0) = ind.cs.first() else { return Ok(true) };
            let ct = onf!(c.ctoro(c0));
            if ct.nf == 0 { return Ok(true); }
            c.svd(|ch| {
                let (ip, pf, _) = ch.oipl(ind, QR)?;
                let cr = ch.ie0(ct.d.type_expr)?;
                let Ok((fs, _, cur)) = ch
                    .ppis(cr, &pf, QR, 0)
                    .and_then(|x| ch.opis(x, U::try_from(ct.nf).unwrap_or(U::MAX), false, QR))
                else { return Ok(false) };
                let (_, ra) = ch.wa(cur, 0)?;
                let ri = ra.get(ip.len()..).unwrap_or(&[]);
                for &(fid, _, ft) in &fs {
                    rf!(ch.iprop(ft, 0)? || ri.iter().any(|&a| matches!(*ch.get(a), FVar(id) if id == fid)));
                }
                Ok(true)
            })
        };
        aeq(a: E, b: E, d: U) -> R<B> => {
            c.sd(d)?;
            if a == b { return Ok(true); }
            let (nd, ps) = (
                d + 1,
                match (c.gc(a), c.gc(b)) {
                    (BVar(x), BVar(y)) | (FVar(x), FVar(y)) => return Ok(x == y),
                    (Sort(x), Sort(y)) => return c.lv.eq(x, y),
                    (Const(n1, u1), Const(n2, u2)) => return Ok(n1 == n2 && c.lleq(&u1, &u2)?),
                    (Nat(x), Nat(y)) | (Str(x), Str(y)) => return Ok(x == y),
                    (App(a1, b1), App(a2, b2)) | (Lam(a1, b1), Lam(a2, b2)) | (Pi(a1, b1), Pi(a2, b2)) => [Some((a1, a2)), Some((b1, b2)), None],
                    (Let(t1, v1, b1), Let(t2, v2, b2)) => [Some((t1, t2)), Some((v1, v2)), Some((b1, b2))],
                    (Proj(t1, i1, s1), Proj(t2, i2, s2)) if t1 == t2 && i1 == i2 => [Some((s1, s2)), None, None],
                    _ => return Ok(false),
                },
            );
            for (x, y) in ps.into_iter().flatten() { rf!(c.aeq(x, y, nd)?); }
            Ok(true)
        };
        mnt(r: E, tgts: &S3, iall: O<&[u32]>, depth: U) -> R<B> => {
            let (mut vis, mut wl) = (S::new(), vec![(r, depth)]);
            while let Some((e, d)) = wl.pop() {
                c.chkd(d)?;
                if !vis.insert(e) { continue; }
                c.stp()?;
                let nd = d + 1;
                match *c.get(e) {
                    Const(nm, _) => {
                        if tgts.contains(&nm)
                            || iall.is_some_and(|ba| {
                                c.g.gd(nm).and_then(|d| d.detail.as_rec()).is_some_and(|(ra, _, _)| ra.iter().any(|r| ba.contains(r)))
                            })
                        {
                            return Ok(true);
                        }
                    }
                    Proj(tn, _, s) => {
                        if tgts.contains(&tn) { return Ok(true); }
                        wl.push((s, nd));
                    }
                    App(f, a) | Lam(f, a) | Pi(f, a) => wl.extend([(a, nd), (f, nd)]),
                    Let(t, v, b) => wl.extend([(b, nd), (v, nd), (t, nd)]),
                    _ => {}
                }
            }
            Ok(false)
        };
        il(eid: u64, alw: O<&S3>, d: U) -> R<L> => {
            use El::*;
            let nd = d + 1;
            c.sd(d)?;
            if alw.is_none() {
                if let Some(k) = lk_ec(c.blm, &c.lm, eid) { return Ok(k); }
            }
            let raw = c.g.lv(eid).k(QU)?;
            let kid = match raw {
                Zero => L(0),
                Succ(a) => { let ka = c.il(a, alw, nd)?; c.lv.sc(ka)? }
                Max(a, b) | IMax(a, b) => {
                    let (ka, kb) = (c.il(a, alw, nd)?, c.il(b, alw, nd)?);
                    if matches!(raw, Max(_, _)) { c.lv.max(ka, kb)? } else { c.lv.imax(ka, kb)? }
                }
                Param(nm) => { rk!(alw.is_none_or(|a| a.contains(&nm)), QP); c.lv.pm(nm)? }
            };
            if alw.is_none() { c.lm.insert(eid, kid); }
            Ok(kid)
        };
        ie(eid: u64, d: U) => {
            let nd = d + 1;
            c.sd(d)?;
            if let Some(k) = lk_ec(c.bem, &c.emp, eid) { return Ok(k); }
            let expr = c.g.ge(eid).k(QU)?;
            let kid = if let Some((k, a, b)) = expr.bin() {
                let (x, y) = (c.ie(a, nd)?, c.ie(b, nd)?);
                c.al(match k { 0 => App(x, y), 1 => Lam(x, y), _ => Pi(x, y) })?
            } else if let Some((ty, val, body)) = expr.as_let() {
                let (t, v, b) = (c.ie(ty, nd)?, c.ie(val, nd)?, c.ie(body, nd)?);
                c.al(Let(t, v, b))?
            } else {
                match expr {
                    Ex::MData { inner } => c.ie(*inner, nd)?,
                    Ex::BVar(i) => c.al(BVar(u32::try_from(*i).k(QB)?))?,
                    Ex::Sort(l) => { let kl = c.il(*l, None, nd)?; c.sr(kl)? }
                    Ex::Const { name, us } => { let kus = us.iter().map(|&u| c.il(u, None, nd)).collect::<R<V<_>>>()?; c.cn(*name, kus)? }
                    Ex::Lit(Elit::NatVal(s)) => { rk!(is_cnat(s), QZ); c.al(Nat(s.clone()))? }
                    Ex::Lit(Elit::StrVal(s)) => c.al(Str(s.clone()))?,
                    Ex::Proj { type_name: tn, idx, struct_expr: se } => { let ks = c.ie(*se, nd)?; c.pj(*tn, *idx, ks)? }
                    _ => unreachable!(),
                }
            };
            c.emp.insert(eid, kid);
            Ok(kid)
        };
        ilv(e: E, ps: &[u32], args: &[L], d: U) => {
            let nd = d + 1;
            rk!(ps.len() == args.len(), QV);
            if ps.is_empty() { return Ok(e); }
            c.sd(d)?;
            match c.gc(e) {
                Sort(l) => { let nl = c.lv.inst(l, ps, args, 0)?; if nl == l { Ok(e) } else { c.sr(nl) } }
                Const(nm, us) => {
                    let nus: V<L> = us.iter().map(|&u| c.lv.inst(u, ps, args, 0)).collect::<R<_>>()?;
                    if nus == us { Ok(e) } else { c.cn(nm, nus) }
                }
                o => c.reb(e, o, |c, ch, _| c.ilv(ch, ps, args, nd)),
            }
        };
        cdecl_ctx(d: &Ed) -> R<Vs> => c.cdecl(d).map_err(|mut e| { e.message = c.dp(d.name) + ":" + &e.message; e });
    }
    fn drv<X>(&mut self, r: Result<(DBS, X), DCE>) -> R<X> {
        let (nb, v) = r.map_err(|e| self.mdrv(e))?;
        self.st = nb.steps;
        Ok(v)
    }
    fn stp(&mut self) -> R {
        self.st = consume_fuel(self.st, self.l.max_steps).k(QK)?;
        Ok(())
    }
    fn chkd(&self, d: U) -> R {
        check_depth_bound(d, self.l.max_depth).k(QD)
    }
    fn cbud(&mut self, d: U) -> R {
        let r = check_driver_depth_and_step(self.bud(), d).map(|b| (b, ()));
        self.drv(r)
    }
    fn lcm(&self, e: E, k: Mk) -> O<E> {
        let c = self;
        if !c.fast() {
            return None;
        }
        let EM {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = c.ex.mt(e);
        if !is_expr_closed_for_memo(lbr, fv) {
            return None;
        }
        let (q, ix) = (ck(e, k, c.ep), memo_idx(k));
        [
            (Some(&c.cc[ix]), c.ep, false),
            (c.bc.map(|b| &b[ix]), c.bep, true),
        ]
        .into_iter()
        .find_map(|(m, ep, ab)| {
            m.and_then(|mp| mp.get(&e).copied())
                .filter(|_| decide_memo_lookup(ck(e, k, ep), q, lbr, fv, ab, c.bep))
        })
    }
    fn pbi(&mut self, s: B) -> B {
        let (c, i) = (self, U::from(s));
        if let Some(x) = c.bp[i] {
            return x;
        }
        let (nm, cs, rec, dot, vf): (O<u32>, U, B, &str, fn(B, &B3) -> B) = if s {
            (c.ns[3], 1, false, "String", verify_pinned_string_digest)
        } else {
            (c.ns[0], 2, true, "Nat", verify_pinned_nat_digest)
        };
        let sok = nm.and_then(|id| c.indo(id)).is_some_and(|x| {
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
        let ok =
            c.g.lk(dot)
                .and_then(|id| c.g.tdig_id(id).ok())
                .is_some_and(|d| vf(sok, &d));
        c.bp[i] = Some(ok);
        ok
    }
    fn pno(&mut self, oi: U) -> B {
        let c = self;
        if !c.pbi(false) {
            return false;
        }
        if let Some(x) = c.op[oi] {
            return x;
        }
        let ok =
            c.g.lk(NAT_OPS[oi].0)
                .and_then(|id| c.g.tdig_id(id).ok())
                .is_some_and(|d| verify_pinned_nat_op_digest(oi as u8, true, &d));
        c.op[oi] = Some(ok);
        ok
    }
    fn reb(&mut self, o: E, k: KE, mut f: impl FnMut(&mut Self, E, B) -> R<E>) -> R<E> {
        let c = self;
        match k {
            App(a, b) | Lam(a, b) | Pi(a, b) => {
                let (na, nb) = (f(c, a, false)?, f(c, b, !matches!(k, App(_, _)))?);
                if (na, nb) == (a, b) {
                    Ok(o)
                } else {
                    c.al(match k {
                        App(_, _) => App(na, nb),
                        Lam(_, _) => Lam(na, nb),
                        _ => Pi(na, nb),
                    })
                }
            }
            Let(t, v, b) => {
                let (nt, nv, nb) = (f(c, t, false)?, f(c, v, false)?, f(c, b, true)?);
                if (nt, nv, nb) == (t, v, b) {
                    Ok(o)
                } else {
                    c.al(Let(nt, nv, nb))
                }
            }
            Proj(tn, i, s) => {
                let ns = f(c, s, false)?;
                if ns == s {
                    Ok(o)
                } else {
                    c.pj(tn, i, ns)
                }
            }
            _ => Ok(o),
        }
    }
    fn rwo(&mut self, e: E, m: Or<'_>, off: u32, d: U, memo: &mut M<(E, u32), E>) -> R<E> {
        use SubstBVarAction as A;
        let (c, nd) = (self, d + 1);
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
    fn svd<X>(&mut self, f: impl FnOnce(&mut Self) -> R<X>) -> R<X> {
        let n = self.lc.len();
        let r = f(self);
        self.lc.truncate(n);
        r
    }
    fn wloc<X>(&mut self, ty: E, val: O<E>, f: impl FnOnce(&mut Self, u32, E) -> R<X>) -> R<X> {
        self.svd(|c| {
            let (fid, fv) = c.ploc(ty, val)?;
            f(c, fid, fv)
        })
    }
    fn rnop(&mut self, nm: u32, a: &[E], d: U) -> R<O<E>> {
        use NatBuiltinOutcome::*;
        let (c, nd) = (self, d + 1);
        let oi = on!((a.len() == 2)
            .then(|| NAT_OPS.iter().position(|&(x, _)| c.g.nm(nm, x)))
            .flatten());
        rn!(c.pno(oi));
        let (x, y) = (on!(c.enat(a[0], nd)?), on!(c.enat(a[1], nd)?));
        match eval_pinned_nat_builtin(NAT_OPS[oi].1, true, x, y) {
            BoolVal(fl) => c.ns[if fl { 4 } else { 5 }]
                .map(|n| c.cn(n, vec![]))
                .transpose(),
            NatVal(v) => Ok(Some(c.al(Nat(v.to_string()))?)),
            FallbackToCic => Ok(None),
        }
    }
    fn enlit(&mut self, e: E) -> R<O<E>> {
        let c = self;
        let Nat(s) = c.gc(e) else {
            return Ok(None);
        };
        let cn = is_cnat(&s);
        match guard_nat_lit_expand(cn, cn && c.pbi(false)) {
            Err(_) => return kf(QZ),
            Ok(false) => return Ok(None),
            Ok(true) => {}
        }
        if s == "0" {
            return c.ns[1].map(|z| c.cn(z, vec![])).transpose();
        }
        let sc = on!(c.ns[2]);
        let mut bs = s.into_bytes();
        for b in bs.iter_mut().rev() {
            if *b > b'0' {
                *b -= 1;
                break;
            }
            *b = b'9';
        }
        let pr = on!(String::from_utf8(if bs.len() > 1 && bs[0] == b'0' {
            bs[1..].to_vec()
        } else {
            bs
        })
        .ok());
        let (se, pe) = (c.cn(sc, vec![])?, c.al(Nat(pr))?);
        Ok(Some(c.ap(se, pe)?))
    }
    fn esct(&mut self, inm: u32, maj: E, d: U) -> R<O<E>> {
        let c = self;
        let ind = on!(c.indo(inm));
        let st = is_st(&ind);
        let ct = on!(st.then(|| c.ctoro(ind.cs[0])).flatten());
        let mw = c.iw(maj, false, d + 1)?;
        let (mp, (th, ta)) = (c.iprop(mw, d)?, c.dc(mw));
        let (ti, tus) = on!(c.cnst(th));
        if !guard_struct_eta_expand(st, mp, ti == inm, ta.len(), ind.np) {
            return Ok(None);
        }
        let mut r = c.cna(ind.cs[0], tus, &ta)?;
        for i in 0..ct.nf {
            let p = c.pj(inm, i, maj)?;
            r = c.ap(r, p)?;
        }
        Ok(Some(r))
    }
    fn rrec(&mut self, rd: &'a Ed, us: &[L], a: &[E], d: U) -> R<O<E>> {
        let (c, nd) = (self, d + 1);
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
        let lay = compute_rec_reduction_layout(np, nm, nmin, ni, a.len(), lp(rd).len(), us.len())
            .k(QV)?;
        let RecReductionLayout {
            pm_end: pe,
            major_idx: mi,
            tail_start: ts,
        } = on!(lay);
        let vm = check_inductive_recursor_major_bounds(np, nm, nmin, ni, a.len()).k(QR)?;
        rk!(vm == mi, QR);
        let mraw = a[vm];
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let (r0, mw) = (&rules[0], c.iw(mraw, false, nd)?);
            if let Some((inm, ius)) = c.cnst(c.dc(mw).0) {
                if inm == all[0] && c.g.gd(r0.ctor).is_some_and(|cd| lp(cd).len() == ius.len()) {
                    let ca = c.cna(r0.ctor, ius, &a[..np as U])?;
                    let ct = c.inf(ca, false, nd)?;
                    if guard_k_like_reduction(k, 1, 0, 1, true, true, c.deq(ct, mw, nd)?) {
                        return Ok(Some(c.arr(
                            rd,
                            r0.rhs,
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
        let ia = validate_iota_ctor_args(np, rule.nfields, ma.len());
        let (fs, fe) = on!(ia);
        Ok(Some(c.arr(
            rd,
            rule.rhs,
            us,
            [&a[..pe], &ma[fs..fe], &a[ts..]],
            nd,
        )?))
    }
    fn rq(&mut self, qk: Qk, a: &[E], d: U) -> R<O<E>> {
        let c = self;
        let cqk = [Cqk::Type, Cqk::Ctor, Cqk::Lift, Cqk::Ind][qk.tag() as U];
        let l1 = guard_quot_reduction(cqk, a.len(), true, 3);
        let l1 = on!(l1);
        let (mh, ma) = c.wa(a[l1.major_idx], d + 1)?;
        let iqc = matches!(
            *c.get(mh),
            Const(n, _) if c.g.gd(n).is_some_and(|d| matches!(d.detail, DD::Quot { quot_kind: Qk::Ctor }))
        );
        let l2 = guard_quot_reduction(cqk, a.len(), iqc, ma.len());
        let l2 = on!(l2);
        let o = c.ap(a[l2.f_idx], ma[2])?;
        Ok(Some(c.aps(o, &a[l2.tail_start..])?))
    }
    fn swh(&mut self, d: U, inp: WI) -> R<WA> {
        let r = whnf_driver_step(self.bud(), d, inp);
        self.drv(r)
    }
    fn wca(&mut self, e: E, d: U) -> R<(E, B)> {
        use WA::*;
        let (c, nd) = (self, d + 1);
        let (hd, a) = c.dc(e);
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
        let dd = cd.map(|d| &d.detail);
        let act = c.swh(
            d,
            WI::App {
                head_is_lam: hl,
                lam_chain_len: lc,
                args_len: a.len(),
                head_is_rec: dd.is_some_and(|d| d.as_rec().is_some()),
                head_is_quot: matches!(dd, Some(DD::Quot { quot_kind: _ })),
                head_is_def_no_us: matches!(dd, Some(DD::Def { hints: _ }))
                    && ch.as_ref().is_some_and(|(_, u)| u.is_empty()),
                head_changed: hw != hd,
            },
        )?;
        let red = match (act, ch, cd) {
            (ReduceBetaBatch { applied }, _, _) => {
                let i = c.rwo(lb, Or::I(&a[..applied]), 0, nd, &mut M::new())?;
                return Ok((c.aps(i, &a[applied..])?, true));
            }
            (TryReduceRec, Some((_, us)), Some(decl)) => c.rrec(decl, &us, &a, nd)?,
            (TryReduceQuot, _, Some(decl)) => match decl.detail {
                DD::Quot { quot_kind } => c.rq(quot_kind, &a, nd)?,
                _ => None,
            },
            (TryReduceNatBuiltin, Some((n, _)), _) if c.fast() => c.rnop(n, &a, nd)?,
            (RebuildAppWithNewHead, _, _) => return Ok((c.aps(hw, &a)?, false)),
            (TryReduceRec | TryReduceQuot | TryReduceNatBuiltin, _, _) => None,
            _ => return Ok((e, false)),
        };
        Ok(match red {
            Some(r) => (r, true),
            None => (if hw != hd { c.aps(hw, &a)? } else { e }, false),
        })
    }
    fn wc(&mut self, mut e: E, d: U) -> R<E> {
        use {WA::*, WI::*};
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
                    lv.filter(|_| matches!(a, ReduceZetaFVar))
                        .map_or((e, false), |v| (v, true))
                }
                Let(_, v, b) => {
                    c.swh(d, LetE)?;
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
                    r.filter(|_| matches!(act, ReduceProj))
                        .map_or((e, false), |v| (v, true))
                }
                App(_, _) => c.wca(e, d)?,
                _ => {
                    c.swh(d, WeakHeadValue)?;
                    (e, false)
                }
            };
            if !ct {
                return Ok(nx);
            }
            e = nx;
        }
    }
    fn udef(&mut self, e: E, ctx: Uc, d: U) -> R<O<E>> {
        let c = self;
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
        let nd = d + 1;
        let vk = c.ie(vid, nd)?;
        let vi = c.ilv(vk, lp(decl), &us, nd)?;
        Ok(Some(c.aps(vi, &a)?))
    }
    fn rmem(&mut self, k: E, m: EM, v: E, kind: Mk) {
        let c = self;
        if !c.fast() {
            return;
        }
        let ixs: &[U] = if matches!(kind, Mk::CheckedType) {
            &[1, 2]
        } else {
            &[memo_idx(kind)]
        };
        if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(
            m.loose_bvar_range,
            m.has_fvar,
            DriverMemoVerdict::VerifiedExpr(v.0),
        ) {
            for &i in ixs {
                c.cc[i].insert(k, E(id));
            }
        } else if m.loose_bvar_range == 0 {
            for &i in ixs {
                if c.dc[i].len() < 65_536 {
                    c.dc[i].insert(k, v);
                }
            }
        }
    }
    fn wh(&mut self, orig: E, d: U) -> R<E> {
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
    fn cppf(&mut self, sp: B, fty: E, d: U) -> R {
        let ip = !sp || self.iprop(fty, d)?;
        check_proj_prop_field_guard(sp, ip).k(QE)
    }
    fn ilit(&mut self, s: B, ns: O<&str>) -> R<E> {
        let c = self;
        let nm = c.ns[if s { 3 } else { 0 }];
        let pr = nm.is_some_and(|n| c.g.gd(n).is_some());
        let pin = pr && c.pbi(s);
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
        c.cn(nm.k(QU)?, vec![])
    }
    fn iproj(&mut self, tn: u32, idx: u64, se: E, ch: B, d: U) -> R<E> {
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
        .map_err(|r| {
            kerr(
                if matches!(r, ICE::LevelArityMismatch) {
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
    fn inf(&mut self, e: E, ch: B, d: U) -> R<E> {
        let (c, nd) = (self, d + 1);
        let (mk, m) = (
            if ch {
                Mk::CheckedType
            } else {
                Mk::InferredType
            },
            c.ex.mt(e),
        );
        let (co, ck) = (c.lcm(e, mk), ck(e, mk, c.ep));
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
            return Ok(E(id));
        }
        if c.fast() && m.loose_bvar_range == 0 {
            if let Some(&x) = if ch {
                c.dc[1].get(&e)
            } else {
                c.dc[2].get(&e).or_else(|| c.dc[1].get(&e))
            } {
                return Ok(x);
            }
        }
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
    fn sdeq(&mut self, d: U, inp: DI) -> R<DA> {
        let r = is_def_eq_driver_step(self.bud(), d, self.lv.bs(), &self.lv.n, inp);
        self.drv(r)
    }
    fn dfuel(&mut self, t: E, s: E, ta: U, sa: U, heq: B) -> R<B> {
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
    fn etas(&mut self, cs: E, os: E, d: U) -> R<B> {
        let (c, nd) = (self, d + 1);
        let (h, a) = c.dc(cs);
        let Const(cn, _) = *c.get(h) else {
            return Ok(false);
        };
        let (ct, ind) = onf!(c.ctoro(cn).and_then(|x| c.indo(x.ind).map(|i| (x, i))));
        let st = is_st(&ind);
        let g1 = guard_struct_eta_def_eq(st, a.len(), ct.np, ct.nf, true);
        rf!(g1.is_some());
        let (t1, t2) = (c.inf(cs, false, nd)?, c.inf(os, false, nd)?);
        let g2 = guard_struct_eta_def_eq(st, a.len(), ct.np, ct.nf, c.deq(t1, t2, nd)?);
        let ps = onf!(g2);
        for i in 0..ct.nf {
            let p = c.pj(ct.ind, i, os)?;
            rf!(c.deq(a[ps + i as U], p, nd)?);
        }
        Ok(true)
    }
    fn dequ(&mut self, ti: E, si: E, d: U) -> R<B> {
        use {DA::*, DI::*};
        let (c, nd) = (self, d + 1);
        if let ReturnBool(b) = c.fdeq(d, ti, si, None)? {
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
                    rf!(c.deq(d1, d2, nd)?);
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
                LazyDelta {
                    same_const_head_and_arity: shd,
                    levels_and_args_eq: eqa,
                    left_hint: lh,
                    right_hint: rh,
                },
            )? {
                ReturnBool(b) => return Ok(b),
                act @ (UnfoldLeftDelta | UnfoldRightDelta) => {
                    let (dst, ctx) = if matches!(act, UnfoldLeftDelta) {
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
                FullWhnfRetry {
                    lhs_changed: tw != t,
                    rhs_changed: sw != s
                }
            )?,
            RetryAfterFullWhnf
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
    fn cquot(&mut self, d: &Ed, qk: Qk, tk: E) -> R {
        let (c, e) = (self, QQ);
        check_quot_decl_header_and_arity(
            qk.tag(),
            c.g.nm(d.name, qk.expected_name()),
            lp(d).len(),
            hv(d),
        )
        .k(e)?;
        c.es0(tk)?;
        let (prop, u) = (c.sr(L(0))?, c.lv.pm(lp(d)[0])?);
        let su = c.sr(u)?;
        let mut b = [E(0); 5];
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
                    let mut ts = |d: &Ed| -> R<(E, L, E)> {
                        let (t, l) = (c.ie0(d.type_expr)?, c.lv.pm(lp(d)[0])?);
                        Ok((t, l, c.sr(l)?))
                    };
                    let ((etk, _, sueq), (rtk, ur, sur)) = (ts(eq.d)?, ts(rf.d)?);
                    let era = c.cna(eq_nm, vec![ur], &[b1, b0, b0])?;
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
    fn cind(&mut self, d: &Ed, tk: E) -> R<Vs> {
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
            let ia: S3 = all.iter().copied().collect();
            'scan: for &sib in all {
                for &cn in c.ind(sib, e)?.cs {
                    if let Some(ct) = c.ctoro(cn) {
                        if c.svd(|ch| {
                            let (cur, md) = (ch.ie0(ct.d.type_expr)?, ch.l.max_depth);
                            let cap = |v| U::try_from(v).unwrap_or(0).min(md);
                            let Ok((fs, _, _)) = ch
                                .opis(cur, cap(ct.np), false, QR)
                                .and_then(|(_, _, x)| ch.opis(x, cap(ct.nf), false, QR))
                            else {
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
    fn csp(&mut self, ft: E, ib: &S3, pf: &[E], ilps: &[u32], d: U) -> R<B> {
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
    fn cctor(&mut self, d: &Ed, tk: E) -> R<Vs> {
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
        let (ib, mut fb): (S3, S3) = (ind.all.iter().copied().collect(), S::from([d.name]));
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
                    && ra.len() == pf.len().saturating_add(ind.ni as U)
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
        il: &[L],
        pf: &[E],
        rf: impl FnOnce(&mut Self, &[E], E) -> R<E>,
    ) -> R<E> {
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
    fn crec(&mut self, d: &Ed, tk: E, alps: &S3) -> R<Vs> {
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
        let pre = rns.strip_suffix(".rec").k(e)?;
        let ti = all.iter().position(|&x| c.dp(x) == pre).k(e)?;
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
        let em = validate_rec_telescope_and_elim(ri, lp(d), lp(tgt.d)).map_err(|r| {
            kerr(
                if matches!(r, ICE::IllegalPropElim) {
                    QE
                } else {
                    e
                },
                "",
            )
        })?;
        let po = matches!(em, RecElimMode::PropOnly);
        check_prop_large_elim_sound(!idnz, po, all.len(), tgt.cs.len(), sub).k(QE)?;
        let el = if po { L(0) } else { c.lv.pm(lp(d)[0])? };
        for (&ec, r) in tgt.cs.iter().zip(rules) {
            rk!(r.ctor == ec && c.ctoro(r.ctor).k(e)?.nf == r.nfields, e);
        }
        c.es0(tk)?;
        let (ilp, rlp, ib) = (
            c.alps(lp(tgt.d))?,
            c.alps(lp(d))?,
            all.iter().copied().collect::<S3>(),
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
            let pr: V<IB> = pb.iter().chain(&mb).chain(&mnb).copied().collect();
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
                                c3.g.lk(&(c3.dp(rin) + ".rec")).k(e)?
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
                .collect::<R<VE>>()?;
            Ok((ety, er))
        })?;
        rk!(c.dq0(tk, ety)?, e);
        let pmc = np.saturating_add(nm).saturating_add(nmin) as U;
        for (rule, &er) in rules.iter().zip(&ers) {
            c.vlps(rule.rhs, alps)?;
            let x = c.ie0(rule.rhs)?;
            c.inf(x, true, 0)?;
            rk!(c.dq0(x, er)?, e);
            rk!(
                c.svd(|ch| {
                    let (mut ca, mut ce) = (x, er);
                    for _ in 0..pmc.saturating_add(rule.nfields as U) {
                        let (&Lam(t1, b1), &Lam(t2, b2)) = (ch.get(ca), ch.get(ce)) else {
                            return Ok(false);
                        };
                        rf!(ch.dq0(t1, t2)?);
                        let (_, fv) = ch.pl(t1)?;
                        (ca, ce) = (ch.i1(b1, fv)?, ch.i1(b2, fv)?);
                    }
                    ch.aeq(ca, ce, 0)
                })?,
                e
            );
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
        use Ek::*;
        let c = self;
        for m in &mut c.dc {
            m.clear();
        }
        c.dq.clear();
        let lpc = chk_lps(lp(d), c.l.max_depth.max(MAX_NOSTD_EXPR_DEPTH)).k(QP)?;
        let alw: S3 = lp(d)[..lpc].iter().copied().collect();
        for v in once(d.type_expr).chain(d.value_expr) {
            c.vlps(v, &alw)?;
        }
        let tk = c.ie0(d.type_expr)?;
        match d.kind {
            Axiom => {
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
                c.rd(
                    d,
                    Dcp::Axiom {
                        ax_name_bytes: vax.name().as_bytes(),
                        actual_digest: vax.digest(),
                        ty_is_sort: true,
                    },
                )
            }
            Thm | Def | Opaque => {
                let tl = c.es0(tk)?;
                if d.kind == Thm {
                    rk!(c.lv.z(tl)?, QN);
                }
                let vk = c.ie0(d.value_expr.k(QT)?)?;
                let vt = c.inf(vk, true, 0)?;
                let (ty_is_sort, has_value_expr, val_ty_def_eq_ty) = (true, true, c.dq0(vt, tk)?);
                c.rd(
                    d,
                    match d.kind {
                        Thm => Dcp::Thm {
                            ty_is_sort,
                            ty_sort_level: tl.0,
                            level_fuel: 256,
                            has_value_expr,
                            val_ty_def_eq_ty,
                        },
                        Opaque => Dcp::Opaque {
                            ty_is_sort,
                            has_value_expr,
                            val_ty_def_eq_ty,
                        },
                        _ => Dcp::Def {
                            ty_is_sort,
                            has_value_expr,
                            val_ty_def_eq_ty,
                        },
                    },
                )
            }
            Quot => {
                let DD::Quot { quot_kind: qk } = d.detail else {
                    return kf(QQ);
                };
                c.cquot(d, qk, tk)?;
                c.rd(
                    d,
                    Dcp::Quot {
                        quot_kind: [Dqk::Type, Dqk::Ctor, Dqk::Lift, Dqk::Ind][qk.tag() as U],
                        has_value_expr: hv(d),
                        quot_eq_single_ctor_valid: true,
                        ty_is_sort: true,
                        quot_shape_valid: true,
                    },
                )
            }
            Ind => c.cind(d, tk),
            Ctor => c.cctor(d, tk),
            Rec => c.crec(d, tk, &alw),
        }
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum VS {
    U,
    I,
    D,
}
fn cdeps_k<X: EV + ?Sized>(env: &X, es: impl IntoIterator<Item = u64>, lt: B, raw: &mut S3) -> R {
    for e in es {
        cdeps(env, e, lt, raw).map_err(|err| kerr(QU, err.message))?;
    }
    Ok(())
}
fn cnt_dk(k: Ek, ct: &mut U, cd: &mut U) {
    *ct += U::from(k == Ek::Thm);
    *cd += U::from(matches!(k, Ek::Def | Ek::Opaque));
}
pub(super) fn push_dd(det: &DD, ds: &mut V3, es: &mut V<u64>) {
    if let Some((_, all, cs, _)) = det.as_ind() {
        ds.extend(all.iter().chain(cs).copied());
    } else if let Some((ind, _, _, _)) = det.as_ctor() {
        ds.push(ind);
    } else if let Some((all, _, rs)) = det.as_rec() {
        ds.extend(all.iter().copied());
        for &Rr {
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
    let im = |m| {
        env.dc(m)
            .is_some_and(|d| matches!(d.kind, Ek::Ind | Ek::Ctor | Ek::Rec))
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
pub(super) fn topo_dfs<F: FnMut(u32) -> R<V3>>(
    roots: &[u32],
    rep_of: &M<u32, u32>,
    bm: &M<u32, V3>,
    max_d: U,
    mut cdeps: F,
) -> R<V<V3>> {
    let (mut st, mut out, mut tot, g) = (M::new(), vec![], 0usize, |m: &M<u32, VS>, k| {
        m.get(&k).copied().unwrap_or(VS::U)
    });
    for &rn in roots {
        let rr = *rep_of.get(&rn).unwrap_or(&rn);
        if g(&st, rr) == VS::D {
            continue;
        }
        let rdeps = cdeps(rr)?;
        st.insert(rr, VS::I);
        let mut stk = vec![(rr, rdeps, 0usize)];
        while let Some((rep, deps, nx)) = stk.last_mut() {
            if *nx < deps.len() {
                let nr = deps[*nx];
                *nx += 1;
                match g(&st, nr) {
                    VS::D => continue,
                    VS::I => return kf(QY),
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
pub(super) fn push_unique(v: &mut V3, x: u32) {
    if !v.contains(&x) {
        v.push(x);
    }
}
pub(super) fn scc_kind_rank(k: O<Ek>) -> u8 {
    match k {
        Some(Ek::Ind) => 0,
        Some(Ek::Ctor) => 1,
        Some(Ek::Rec) => 2,
        _ => 3,
    }
}
pub(super) fn mdrv_err(err: DCE, ax: &'static str, dm: B) -> Ne {
    use DCE::*;
    let (g, gd) = (|a, b| if dm { a } else { b }, |a| if dm { a } else { QT });
    let c = match err {
        DepthExceeded => QD,
        FuelExhausted | InvalidLimits => QK,
        UniverseArityMismatch => QV,
        InvalidNatLit => QZ,
        UnboundBVar => QB,
        UnknownConst => QU,
        NotAType => QS,
        NotAFunction => QF,
        TheoremNotProp => QN,
        ForbiddenAxiom | ForgedAxiomDigest => ax,
        InvalidProj => QJ,
        IllegalPropElim => QE,
        InvalidQuot => QQ,
        InvalidInd => QI,
        UnpinnedNestedInductive => g(E_DELTA_UNPINNED_NESTED_INDUCTIVE, QI),
        UnpinnedLiteralType => g(QZ, QI),
        InvalidCtor | NonStrictlyPositive => QC,
        InvalidRec => QR,
        DuplicateLevelParam => QP,
        ArenaCapacityExceeded => QA,
        DeclLimitExceeded => QM,
        DeltaBaseHashMismatch | DeltaBaseCountMismatch => gd(E_DELTA_BASE_CLOSURE_MISMATCH),
        DeltaDuplicateDecl => gd(E_DELTA_DUPLICATE_DECL),
        DeltaShadowsBaseDecl => gd(E_DELTA_SHADOWS_BASE_DECL),
        StatementBindingInvalid => gd(E_NOSTD_OPTB_STMT_MISMATCH),
        DeltaDagCycle => gd(QY),
        TypeMismatch | InvalidDecl => QT,
    };
    kerr(c, c)
}
pub(super) fn fill_singletons(
    ord: &[u32],
    has: impl Fn(u32) -> B,
    rep: &mut M<u32, u32>,
    bm: &mut M<u32, V3>,
) {
    for &nm in ord {
        if !rep.contains_key(&nm) && has(nm) {
            rep.insert(nm, nm);
            bm.insert(nm, vec![nm]);
        }
    }
}
fn topo_multi(dag: &Dag, roots: &[u32], l: &Kl) -> R<V<V3>> {
    let (g, ord) = (|x| dag.get_decl(x), dag.decl_order());
    let dt = |x| g(x).map(|d| &d.detail);
    let ind = |x| dt(x).and_then(DD::as_ind);
    rk!(
        !roots.is_empty() && roots.iter().all(|&r| g(r).is_some()),
        QU
    );
    let (mut rep, mut bm, mut ibp) = (M::new(), M::new(), M::<u32, (V3, V3)>::new());
    for &nm in ord {
        let Some((_, all, cs, _)) = ind(nm) else {
            continue;
        };
        let Some(&p) = all.first().filter(|_| {
            all.contains(&nm)
                && all
                    .iter()
                    .all(|&s| ind(s).is_some_and(|(_, sa, _, _)| sa == all))
        }) else {
            continue;
        };
        let (ball, ms) = ibp.entry(p).or_insert_with(|| (all.to_vec(), vec![]));
        rk!(ball.as_slice() == all, QI);
        for x in all.iter().copied().chain(cs.iter().copied().filter(|&c| {
            dt(c)
                .and_then(DD::as_ctor)
                .is_some_and(|(i, _, _, _)| i == nm)
        })) {
            push_unique(ms, x);
        }
    }
    for &nm in ord {
        if let Some((all, _, _)) = dt(nm).and_then(DD::as_rec) {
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
    fill_singletons(ord, |_| true, &mut rep, &mut bm);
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
pub fn check_export_dag_kernel_with_observer<T: UnfoldObserver>(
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
        cnt_dk(d.kind, &mut ct, &mut cdf);
    }
    Ok(Nkr {
        target_root: root.into(),
        checked_decls: cd,
        checked_theorems: ct,
        checked_defs: cdf,
        axioms_used: ax_mask(am),
        steps_used: ch.st,
        expr_nodes_allocated: ch.ex.len(),
    })
}
pub struct BaseEnvCheckpoint {
    closure_blake3: B3,
    base_decl_names: S<String>,
    vids: S3,
    sids: V3,
    bmask: u8,
    bam: M<u32, u8>,
    xnm: M<String, u32>,
    bd: Dag,
    lv: FLA,
    ex: FEA,
    lm: M<u64, L>,
    em: M<u64, E>,
    cc: Caches,
    bp: [B; 2],
    op: [B; 8],
    axioms_used: V<String>,
    checked_theorems: U,
    checked_defs: U,
    steps_used: u64,
}
impl_getters!(BaseEnvCheckpoint {
    copy closure_blake3: B3,
    copy checked_theorems: U,
    copy checked_defs: U,
    copy steps_used: u64,
    ref base_decl_names: S<String>,
    ref axioms_used: [String],
});
impl Bcp {
    im! {
        b;
        pub base_decl_count() -> U => b.base_decl_names.len();
        pub expr_nodes_allocated() -> U => b.ex.nodes.len();
        lk_disp(d: &str) -> O<u32> => if d.is_empty() { Some(0) } else { b.bd.lk(d).or_else(|| b.xnm.get(d).copied()) };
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
        copy base_decl_count: U,
        copy delta_checked_decls: U,
        copy delta_checked_theorems: U,
        copy delta_checked_defs: U,
        ref axioms_used: V<String> => [String],
        raw target_axioms_used: O<V<String>>,
        copy meaning_closure_blake3: O<B3>,
        copy steps_used: u64,
        copy delta_expr_nodes_allocated: U,
        copy total_expr_nodes_in_env: U,
        copy delta_wire_bytes: U,
    }
}
impl Bdr {
    im! {
        b;
        pub target_axioms_used() -> O<&[String]> => b.target_axioms_used.as_deref();
        pub target_root() -> O<&str> => b.target_root.as_deref();
    }
}
pub(super) fn dlim(
    Kl {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    }: Kl,
) -> DL {
    DL {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    }
}
fn vlim(l: &Kl) -> R {
    validate_driver_limits(dlim(*l)).k(QK)
}
fn ax_bit(nm: &str) -> O<u8> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .position(|&a| a == nm)
        .map(|i| 1u8 << i)
}
pub fn checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> R<Bcp> {
    checkpoint_base_env_with_mode(n, r, m, l, Em::Standard)
}
pub fn checkpoint_base_env_with_mode(n: &[u8], r: Bcr<'_>, m: U, l: &Kl, em: Em) -> R<Bcp> {
    checkpoint_base_dag_with_mode(mk!(Dag::parse_ndjson(n, m))?, r, l, em)
}
pub fn checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> R<Bcp> {
    checkpoint_base_dag_with_mode(d, r, l, Em::Standard)
}
pub fn checkpoint_base_dag_with_mode(bd: Dag, roots: Bcr<'_>, l: &Kl, mode: Em) -> R<Bcp> {
    vlim(l)?;
    let rids: V3 = match roots {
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
    let (mut vids, mut base_decl_names, mut xnm, mut bmask, mut checked_theorems, mut checked_defs) =
        (S::new(), S::new(), M::new(), 0u8, 0, 0);
    let (lv, ex, lm, em, cc, bp, op, steps_used) = {
        let mut ch = KC::new(Kes::Full(&bd), *l, mode, NoOp, None, 0);
        for &nm in topo.iter().flatten() {
            let d = bd.get_decl(nm).k(QU)?;
            for v in once(d.type_expr).chain(d.value_expr) {
                rk!((v & D_IBIT) == 0, QA);
            }
            bmask |= ch.cdecl_ctx(d)?.permitted_axiom_bit;
            vids.insert(nm);
            for &id in once(&nm).chain(lp(d)) {
                rk!((id & D_NBIT) == 0, QA);
                let s = bd.dp(id);
                if bd.lk(&s).is_none() {
                    xnm.insert(s, id);
                }
            }
            cnt_dk(d.kind, &mut checked_theorems, &mut checked_defs);
            base_decl_names.insert(bd.dp(nm));
        }
        for &eid in ch.lm.keys().chain(ch.emp.keys()) {
            rk!((eid & D_IBIT) == 0, QA);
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
    let gm = |m: &M<_, u8>, k| m.get(&k).copied().unwrap_or(0);
    let (mut bam, mut dc) = (M::new(), M::new());
    for blk in &topo {
        for &d in blk {
            let decl = bd.get_decl(d).k(QU)?;
            let mut raw = S::new();
            cdeps_k(
                &bd,
                once(decl.type_expr).chain(decl.value_expr),
                false,
                &mut raw,
            )?;
            let deps: V3 = raw
                .into_iter()
                .filter(|x| *x != d && vids.contains(x))
                .collect();
            let sm = if decl.kind == Ek::Axiom {
                ax_bit(&bd.dp(d)).k(QX)?
            } else {
                0
            };
            bam.insert(d, deps.iter().fold(sm, |m, &x| m | gm(&bam, x)));
            dc.insert(d, deps);
        }
        if blk.len() <= 1 {
            continue;
        }
        while blk.iter().fold(false, |ch, &d| {
            let o = gm(&bam, d);
            let m = dc[&d].iter().fold(o, |a, &x| a | gm(&bam, x));
            (o != m && {
                bam.insert(d, m);
                true
            }) || ch
        }) {}
    }
    let closure_blake3 = mk!(compute_base_closure_blake3(&bd, &base_decl_names))?;
    let sids = vids.iter().copied().collect();
    Ok(Bcp {
        closure_blake3,
        base_decl_names,
        vids,
        sids,
        bmask,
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
        axioms_used: ax_mask(bmask),
        checked_theorems,
        checked_defs,
        steps_used,
    })
}
mod delta_verify;
pub use delta_verify::*;
macro_rules! fwd_k {
    ($($m:ident $(<$g:ident: $b:path>)? ($($a:ident : $t:ty),*) -> $r:ty => $f:ident ($($p:ident),* $(; $($q:ident),*)?));+ $(;)?) => {
        impl crate::ports::NoStdLeanKernel {
            $(pub fn $m$(<$g: $b>)?(&self, $($a: $t),*) -> R<$r> {
                $f($($p,)* self.eval_mode() $($(, $q)*)?)
            })+
        }
    };
}
fwd_k!(
    checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: U, l: &Kl) -> Bcp => checkpoint_base_env_with_mode(n, r, m, l);
    checkpoint_base_dag(d: Dag, r: Bcr<'_>, l: &Kl) -> Bcp => checkpoint_base_dag_with_mode(d, r, l);
    verify_binary_delta_export(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr => verify_binary_delta_export_with_mode(b, d, p);
    verify_binary_delta_export_with_observer<T: UnfoldObserver>(b: &Bcp, d: &[u8], p: &Dvp, o: &mut T) -> Bdr
        => verify_binary_delta_export_with_observer(b, d, p; o);
    verify_binary_delta_export_with_code_binding(b: &Bcp, d: &[u8], p: &Dvp, x: &DeltaCodeBinding, c: &[u8]) -> Bdr
        => verify_binary_delta_export_with_code_binding(b, d, p; x, c);
    verify_delta_against_base_checkpoint(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr => verify_binary_delta_export_with_mode(b, d, p);
);
