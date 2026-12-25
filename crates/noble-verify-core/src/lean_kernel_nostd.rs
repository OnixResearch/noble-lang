#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).
use crate::{
    binary_delta_export::{
        compute_base_closure_blake3, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL,
        E_DELTA_FORBIDDEN_AXIOM, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE,
        MAX_DELTA_WIRE_BYTES,
    },
    option_b_dag::*,
    recipe::{define_coded_error, impl_getters, pub_structs, sealed_record},
};
use alloc::{
    collections::{BTreeMap as Map, BTreeSet as Set},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::cmp::Ordering as Ord;
use noble_pcc_elf_core::{
    dag_scc_core::{is_valid_struct_proj_target, validate_quot_eq_single_ctor},
    lean_kernel_arena_core::*,
    lean_kernel_ind_core::{driver::*, *},
    lean_kernel_level_core::{is_definitely_nonzero as vl_nz, level_leq as vl_leq, *},
    lean_kernel_whnf_core::*,
    tcb_parsers::export_dag_parse_core::{
        check_export_dag_level_param_count_and_unique, ExportDagParseCoreError,
    },
};
use ExportDeclDetail as DD;
use ExportDeclKind as DK;
macro_rules! req_k {
    ($c:expr, $k:expr, $m:expr) => {
        if !($c) {
            return kfail($k, $m);
        }
    };
}
macro_rules! kcodes {
    ($($a:ident = $c:ident),* $(,)?) => {
        $(
            pub const $c: &str = stringify!($c);
            const $a: &str = $c;
        )*
    };
}
kcodes!(
    E_UNK = E_KERNEL_UNKNOWN_CONST,
    E_CYC = E_KERNEL_CYCLIC_DECL,
    E_FAX = E_KERNEL_FORBIDDEN_AXIOM,
    E_ULP = E_KERNEL_UNBOUND_LEVEL_PARAM,
    E_LAR = E_KERNEL_LEVEL_ARITY_MISMATCH,
    E_UNIV = E_KERNEL_UNIVERSE_ARITY_MISMATCH,
    E_TY = E_KERNEL_TYPE_MISMATCH,
    E_TNP = E_KERNEL_THEOREM_NOT_PROP,
    E_NTY = E_KERNEL_NOT_A_TYPE,
    E_NFN = E_KERNEL_NOT_A_FUNCTION,
    E_PROJ = E_KERNEL_INVALID_PROJ,
    E_PELIM = E_KERNEL_ILLEGAL_PROP_ELIM,
    E_NAT = E_KERNEL_INVALID_NAT_LIT,
    E_QUOT = E_KERNEL_INVALID_QUOT,
    E_IND = E_KERNEL_INVALID_IND,
    E_CTOR = E_KERNEL_INVALID_CTOR,
    E_REC = E_KERNEL_INVALID_REC,
    E_BVAR = E_KERNEL_UNBOUND_BVAR,
    E_FUEL = E_KERNEL_FUEL_EXHAUSTED,
    E_DEPTH = E_KERNEL_DEPTH_EXCEEDED,
    E_ALLOC = E_KERNEL_ALLOC_EXCEEDED,
    E_DLIM = E_KERNEL_DECL_LIMIT_EXCEEDED,
);
const NAT_OPS: [(&str, CoreNatBuiltinOp); 8] = [
    ("Nat.add", CoreNatBuiltinOp::Add),
    ("Nat.sub", CoreNatBuiltinOp::Sub),
    ("Nat.mul", CoreNatBuiltinOp::Mul),
    ("Nat.div", CoreNatBuiltinOp::Div),
    ("Nat.mod", CoreNatBuiltinOp::Mod),
    ("Nat.pow", CoreNatBuiltinOp::Pow),
    ("Nat.beq", CoreNatBuiltinOp::Beq),
    ("Nat.ble", CoreNatBuiltinOp::Ble),
];
type Ne = NoStdKernelError;
type KRes<T> = Result<T, Ne>;
type IndB = (u32, EId, EId);
type Caches = [Map<EId, EId>; 3];
type B3 = [u8; 32];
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
#[inline]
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
        target_root: Option<String>,
        expected_statement: Option<OptionBNoStdExprAst>,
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
    #[inline]
    fn on_delta_unfold(&mut self, d: &str, c: Uc) {
        (**self).on_delta_unfold(d, c);
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoOpUnfoldObserver;
impl UnfoldObserver for NoOpUnfoldObserver {
    const IS_NOOP: bool = true;
    #[inline(always)]
    fn on_delta_unfold(&mut self, _: &str, _: Uc) {}
}
sealed_record! {
    pub struct RecordingUnfoldObserver {
        ref events: Vec<DeltaUnfoldEvent> => [DeltaUnfoldEvent],
        copy max_events: usize,
        copy total_unfolds: u64,
        copy dropped_events: u64,
    }
}
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: usize) -> Self {
        Self {
            events: Vec::new(),
            max_events,
            total_unfolds: 0,
            dropped_events: 0,
        }
    }
    pub fn unfolded_decl_names(&self) -> Set<String> {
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
#[inline]
pub fn guard_delta_unfold_observed<O: UnfoldObserver>(
    o: &mut O,
    dn: &str,
    ctx: Uc,
    is_def: bool,
    has_val: bool,
    lps: usize,
    us: usize,
) -> Result<bool, WhnfCoreError> {
    let sh = guard_delta_unfold(is_def, has_val, lps, us)?;
    if sh && !O::IS_NOOP {
        o.on_delta_unfold(dn, ctx);
    }
    Ok(sh)
}
define_coded_error!(NoStdKernelError);
#[inline]
pub(super) fn kerr(code: &'static str, msg: impl Into<String>) -> Ne {
    Ne::new(code, msg)
}
#[inline]
fn kfail<T>(code: &'static str, msg: impl Into<String>) -> KRes<T> {
    Err(kerr(code, msg))
}
trait KErrExt<T>: Sized {
    fn into_opt(self) -> Option<T>;
    #[inline]
    fn km(self, c: &'static str, m: &str) -> KRes<T> {
        self.into_opt().ok_or_else(|| kerr(c, m))
    }
}
impl<T> KErrExt<T> for Option<T> {
    #[inline]
    fn into_opt(self) -> Option<T> {
        self
    }
}
impl<T, E> KErrExt<T> for Result<T, E> {
    #[inline]
    fn into_opt(self) -> Option<T> {
        self.ok()
    }
}
#[inline]
fn to_us(v: u64, c: &'static str) -> KRes<usize> {
    usize::try_from(v).km(c, "u64 ovf")
}
sealed_record! {
    pub struct NoStdKernelReport {
        ref target_root: String => str,
        copy checked_decls: usize,
        copy checked_theorems: usize,
        copy checked_defs: usize,
        ref axioms_used: Vec<String> => [String],
        copy steps_used: u64,
        copy expr_nodes_allocated: usize,
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct LId(u32);
mod cic_w {
    use super::{
        check_ind_is_rec_and_siblings_exact, check_pi_sort_predicativity_sound,
        check_prop_large_elim_sound, check_rec_k_flag_exact, check_sort_no_girard_self_typing,
        IndCoreError, LId, LeanKernelLevelError,
    };
    macro_rules! cw {
        ($n:ident, $t:ty, $e:ty, ($($a:ident: $at:ty),*), $c:expr, $v:expr) => {
            #[derive(Clone, Copy)]
            pub(super) struct $n($t);
            impl $n {
                pub(super) const fn ver($($a: $at),*) -> Result<Self, $e> {
                    match $c {
                        Ok(()) => Ok(Self($v)),
                        Err(e) => Err(e),
                    }
                }
                pub(super) const fn v(self) -> $t {
                    self.0
                }
            }
        };
    }
    cw!(VRk, bool, IndCoreError, (ip: bool, b: usize, c: usize, s: bool, d: bool), check_rec_k_flag_exact(ip, b, c, s, d), d);
    cw!(VIm, bool, IndCoreError, (d: bool, s: bool, n: bool, h: bool), check_ind_is_rec_and_siblings_exact(d, s, n, h), d);
    cw!(VLe, bool, IndCoreError, (ip: bool, e: bool, b: usize, c: usize, f: bool), check_prop_large_elim_sound(ip, e, b, c, f), e);
    cw!(VPs, LId, LeanKernelLevelError, (dp: bool, cp: bool, rp: bool, rm: bool, s: LId), check_pi_sort_predicativity_sound(dp, cp, rp, rm), s);
    cw!(VSt, LId, LeanKernelLevelError, (s: LId, t: LId), check_sort_no_girard_self_typing(s.0, t.0), t);
}
use cic_w::{VIm, VLe, VPs, VRk, VSt};
fn mle(err: LeanKernelLevelError) -> Ne {
    use LeanKernelLevelError as E;
    match err {
        E::FuelExhausted
        | E::DepthExceeded
        | E::InvalidLevelId
        | E::LevelDagCycle
        | E::OffsetOverflow => kerr(E_DEPTH, format!("lvl:{err:?}")),
        _ => kerr(E_CYC, "lvl overlay"),
    }
}
fn lslot<'a, T>(b: Option<&'a [T]>, d: &'a [T], id: u32) -> &'a T {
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
    n: Vec<LevelNode>,
    i: Map<LevelNode, LId>,
}
struct LA<'b> {
    b: Option<&'b FLA>,
    n: Vec<LevelNode>,
    i: Map<LevelNode, LId>,
    m: usize,
}
impl<'b> LA<'b> {
    fn new(b: Option<&'b FLA>, m: usize) -> Self {
        match b {
            Some(_) => Self {
                b,
                n: Vec::with_capacity(32),
                i: Map::new(),
                m,
            },
            None => {
                let z = level_node_zero();
                Self {
                    b: None,
                    n: vec![z],
                    i: Map::from([(z, LId(0))]),
                    m,
                }
            }
        }
    }
    fn frz(self) -> FLA {
        FLA {
            n: self.n,
            i: self.i,
        }
    }
    fn bs(&self) -> &[LevelNode] {
        self.b.map_or(&[], |b| b.n.as_slice())
    }
    fn get(&self, id: LId) -> LevelNode {
        *lslot(self.b.map(|b| b.n.as_slice()), &self.n, id.0)
    }
    fn al(&mut self, nd: LevelNode) -> KRes<LId> {
        if let Some(&id) = self
            .b
            .and_then(|b| b.i.get(&nd))
            .or_else(|| self.i.get(&nd))
        {
            return Ok(id);
        }
        let id = check_arena_alloc_capacity(self.bs().len(), self.n.len(), self.m)
            .km(E_ALLOC, "lvl cap")?;
        self.n.push(nd);
        self.i.insert(nd, LId(id));
        Ok(LId(id))
    }
    fn sc(&mut self, a: LId) -> KRes<LId> {
        self.al(level_node_succ(a.0))
    }
    fn pm(&mut self, p: u32) -> KRes<LId> {
        self.al(level_node_param(p))
    }
    fn off(&mut self, mut b: LId, o: u32) -> KRes<LId> {
        for _ in 0..o {
            b = self.sc(b)?;
        }
        Ok(b)
    }
    fn nz(&self, id: LId, d: usize) -> bool {
        vl_nz(self.bs(), &self.n, id.0, 65usize.saturating_sub(d) as u32).unwrap_or(false)
    }
    fn max(&mut self, a: LId, b: LId) -> KRes<LId> {
        use MaxReduction as M;
        match classify_max_rule(self.bs(), &self.n, a.0, b.0, 256).map_err(mle)? {
            M::First => Ok(a),
            M::Second => Ok(b),
            M::KeepMax => self.al(level_node_max(a.0, b.0)),
            M::ShiftCommon {
                base_a: ba,
                rem_a: ra,
                base_b: bb,
                rem_b: rb,
                common: c,
            } => {
                let (ar, br) = (self.off(LId(ba), ra)?, self.off(LId(bb), rb)?);
                let m = self.max(ar, br)?;
                self.off(m, c)
            }
        }
    }
    fn imax(&mut self, a: LId, b: LId) -> KRes<LId> {
        use IMaxReduction as I;
        match classify_imax_rule(self.bs(), &self.n, a.0, b.0, 256).map_err(mle)? {
            I::Zero => Ok(LId(0)),
            I::Second => Ok(b),
            I::MaxOfBoth => self.max(a, b),
            I::KeepIMax => self.al(level_node_imax(a.0, b.0)),
        }
    }
    fn ip(&self, id: LId, d: usize) -> Option<u32> {
        use LevelNodeKind as K;
        if d > 64 {
            return None;
        }
        let LevelNode { kind, a, b } = self.get(id);
        match kind {
            K::Zero | K::Param => None,
            K::Succ => self.ip(LId(a), d + 1),
            K::Max => self.ip(LId(a), d + 1).or_else(|| self.ip(LId(b), d + 1)),
            K::IMax => match self.get(LId(b)) {
                LevelNode {
                    kind: K::Param,
                    a: p,
                    b: _,
                } => Some(p),
                _ => self.ip(LId(b), d + 1).or_else(|| self.ip(LId(a), d + 1)),
            },
        }
    }
    fn leq(&mut self, a: LId, b: LId, bal: i64, d: usize) -> KRes<bool> {
        req_k!(d <= 96, E_DEPTH, "lvl cmp");
        if a == b && bal >= 0 {
            return Ok(true);
        }
        if let Some(p) = self.ip(a, 0).or_else(|| self.ip(b, 0)) {
            let (a0, b0) = (
                self.inst(a, &[p], &[LId(0)], 0)?,
                self.inst(b, &[p], &[LId(0)], 0)?,
            );
            if !self.leq(a0, b0, bal, d + 1)? {
                return Ok(false);
            }
            let pn = self.pm(p)?;
            let sp = self.sc(pn)?;
            let (a1, b1) = (self.inst(a, &[p], &[sp], 0)?, self.inst(b, &[p], &[sp], 0)?);
            return self.leq(a1, b1, bal, d + 1);
        }
        vl_leq(
            self.bs(),
            &self.n,
            a.0,
            b.0,
            bal,
            97usize.saturating_sub(d) as u32,
        )
        .map_err(mle)
    }
    fn eq(&mut self, a: LId, b: LId) -> KRes<bool> {
        Ok(a == b || (self.leq(a, b, 0, 0)? && self.leq(b, a, 0, 0)?))
    }
    fn z(&mut self, a: LId) -> KRes<bool> {
        if self.ip(a, 0).is_none() {
            is_strict_prop_sort(self.bs(), &self.n, a.0, 97).map_err(mle)
        } else {
            self.eq(a, LId(0))
        }
    }
    fn inst(&mut self, id: LId, ps: &[u32], args: &[LId], d: usize) -> KRes<LId> {
        use LevelNodeKind as K;
        req_k!(ps.len() == args.len(), E_UNIV, "lvl arity");
        if ps.is_empty() {
            return Ok(id);
        }
        req_k!(d <= 128, E_DEPTH, "lvl depth");
        let LevelNode { kind, a, b } = self.get(id);
        match kind {
            K::Zero => Ok(id),
            K::Param => Ok(ps.iter().position(|&p| p == a).map_or(id, |i| args[i])),
            K::Succ => {
                let na = self.inst(LId(a), ps, args, d + 1)?;
                self.sc(na)
            }
            K::Max | K::IMax => {
                let (na, nb) = (
                    self.inst(LId(a), ps, args, d + 1)?,
                    self.inst(LId(b), ps, args, d + 1)?,
                );
                if matches!(kind, K::Max) {
                    self.max(na, nb)
                } else {
                    self.imax(na, nb)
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
    Const(u32, Vec<LId>),
    App(EId, EId),
    Lam(EId, EId),
    Pi(EId, EId),
    Let(EId, EId, EId),
    Nat(String),
    Str(String),
    Proj(u32, u64, EId),
}
#[inline]
const fn sm64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}
#[inline]
const fn mix(s: u64, v: u64) -> u64 {
    sm64(s ^ sm64(v))
}
fn mix32(s: u64, vs: &[u32]) -> u64 {
    vs.iter().fold(s, |h, &v| mix(h, u64::from(v)))
}
fn hstr(seed: u64, s: &str) -> u64 {
    sm64(
        s.as_bytes()
            .iter()
            .fold(mix(seed, s.len() as u64), |h, &b| {
                h.wrapping_mul(0x1000_0000_01b3) ^ u64::from(b)
            }),
    )
}
fn hke(e: &KE) -> u64 {
    match e {
        KE::BVar(i) => mix(0x101, u64::from(*i)),
        KE::FVar(i) => mix(0x202, u64::from(*i)),
        KE::Sort(l) => mix(0x303, u64::from(l.0)),
        KE::Const(n, us) => us
            .iter()
            .fold(mix(mix(0x404, u64::from(*n)), us.len() as u64), |h, u| {
                mix(h, u64::from(u.0))
            }),
        KE::App(f, a) => mix32(0x505, &[f.0, a.0]),
        KE::Lam(t, b) => mix32(0x606, &[t.0, b.0]),
        KE::Pi(t, b) => mix32(0x707, &[t.0, b.0]),
        KE::Let(t, v, b) => mix32(0x808, &[t.0, v.0, b.0]),
        KE::Nat(s) => hstr(0x909, s),
        KE::Str(s) => hstr(0xa0a, s),
        KE::Proj(tn, idx, s) => mix(mix(mix(0xb0b, u64::from(*tn)), *idx), u64::from(s.0)),
    }
}
#[inline]
fn chk_sent(idx: usize) -> KRes<u32> {
    req_k!(idx < (HASHCONS_EMPTY_SLOT as usize), E_ALLOC, "sentinel");
    Ok(idx as u32)
}
struct Hi {
    s: Vec<u32>,
    mp: usize,
}
impl Hi {
    fn new(cap: usize) -> Self {
        let len = if cap == 0 {
            0
        } else {
            cap.max(HASHCONS_MIN_TABLE_CAP)
                .checked_next_power_of_two()
                .unwrap_or(HASHCONS_MIN_TABLE_CAP)
        };
        Self {
            s: vec![HASHCONS_EMPTY_SLOT; len],
            mp: HASHCONS_MAX_PROBES,
        }
    }
    fn probe(
        s: &[u32],
        mp: usize,
        h: u64,
        mut f: impl FnMut(u32) -> KRes<Option<EId>>,
    ) -> KRes<(usize, Option<EId>)> {
        let (len, mut sl) = (
            s.len(),
            open_addr_initial_slot(h, s.len()).km(E_ALLOC, "hash0")?,
        );
        for _ in 0..mp.min(len) {
            let e = s[sl];
            if e == HASHCONS_EMPTY_SLOT {
                return Ok((sl, None));
            }
            if let Some(hit) = f(e)? {
                return Ok((sl, Some(hit)));
            }
            sl = open_addr_advance_slot(sl, len).km(E_ALLOC, "slot")?;
        }
        kfail(E_ALLOC, "probe cap")
    }
    fn lk(&self, ns: &[EN], bl: usize, e: &KE, h: u64) -> KRes<Option<EId>> {
        if self.s.is_empty() {
            return Ok(None);
        }
        Ok(Self::probe(&self.s, self.mp, h, |ent| {
            let li = ent as usize;
            req_k!(li < ns.len(), E_ALLOC, "hash OOB");
            if ns[li].e == *e {
                return Ok(Some(EId(chk_sent(bl.checked_add(li).km(E_ALLOC, "gid")?)?)));
            }
            Ok(None)
        })?
        .1)
    }
    fn res(&mut self, ns: &[EN], h: u64, max: usize) -> KRes<usize> {
        if open_addr_should_grow(ns.len(), self.s.len()) {
            let mc = max
                .saturating_mul(2)
                .max(HASHCONS_MIN_TABLE_CAP)
                .checked_next_power_of_two()
                .km(E_ALLOC, "hcap")?;
            let nc = if self.s.is_empty() {
                HASHCONS_MIN_TABLE_CAP.min(mc)
            } else {
                self.s.len().checked_mul(2).km(E_ALLOC, "hgrow")?.min(mc)
            };
            req_k!(nc > self.s.len() && ns.len() < nc, E_ALLOC, "hcap");
            let mut nxt = vec![HASHCONS_EMPTY_SLOT; nc];
            for (i, n) in ns.iter().enumerate() {
                let v = chk_sent(i)?;
                let sl = Self::probe(&nxt, self.mp, hke(&n.e), |_| Ok(None))?.0;
                nxt[sl] = v;
            }
            self.s = nxt;
        }
        Ok(Self::probe(&self.s, self.mp, h, |_| Ok(None))?.0)
    }
}
struct EN {
    e: KE,
    lbr: u32,
    fv: bool,
}
struct FEA {
    nodes: Vec<EN>,
    it: Hi,
}
struct EA<'b> {
    b: Option<&'b FEA>,
    nodes: Vec<EN>,
    it: Hi,
    m: usize,
}
impl<'b> EA<'b> {
    fn new(b: Option<&'b FEA>, m: usize) -> Self {
        Self {
            b,
            nodes: Vec::with_capacity(if b.is_some() { 128 } else { 256 }),
            it: Hi::new(HASHCONS_MIN_TABLE_CAP),
            m,
        }
    }
    fn frz(self) -> FEA {
        FEA {
            nodes: self.nodes,
            it: self.it,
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
    fn meta(&self, id: EId) -> ExprMeta {
        let n = self.nd(id);
        ExprMeta {
            loose_bvar_range: n.lbr,
            has_fvar: n.fv,
        }
    }
    fn get(&self, id: EId) -> &KE {
        &self.nd(id).e
    }
    fn al(&mut self, e: KE) -> KRes<EId> {
        use ExprNodeKind as NK;
        let h = hke(&e);
        if let Some(b) = self.b {
            if let Some(x) = b.it.lk(&b.nodes, 0, &e, h)? {
                return Ok(x);
            }
        }
        let (bl, max) = (self.base_len(), self.m);
        if let Some(x) = self.it.lk(&self.nodes, bl, &e, h)? {
            return Ok(x);
        }
        let id = check_arena_alloc_capacity(bl, self.nodes.len(), max).km(E_ALLOC, "expr cap")?;
        let li = chk_sent(self.nodes.len())?;
        req_k!(id != HASHCONS_EMPTY_SLOT, E_ALLOC, "sentinel");
        let z = ExprMeta {
            loose_bvar_range: 0,
            has_fvar: false,
        };
        let (k, bv, c1, c2, c3) = match &e {
            KE::BVar(i) => (NK::BVar, *i, z, z, z),
            KE::FVar(_) => (NK::FVar, 0, z, z, z),
            KE::Sort(_) => (NK::Sort, 0, z, z, z),
            KE::Const(_, _) => (NK::Const, 0, z, z, z),
            KE::Nat(_) => (NK::LitNat, 0, z, z, z),
            KE::Str(_) => (NK::LitStr, 0, z, z, z),
            KE::App(f, a) => (NK::App, 0, self.meta(*f), self.meta(*a), z),
            KE::Lam(t, b) => (NK::Lam, 0, self.meta(*t), self.meta(*b), z),
            KE::Pi(t, b) => (NK::ForallE, 0, self.meta(*t), self.meta(*b), z),
            KE::Let(t, v, b) => (NK::LetE, 0, self.meta(*t), self.meta(*v), self.meta(*b)),
            KE::Proj(_, _, s) => (NK::Proj, 0, self.meta(*s), z, z),
        };
        let ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = compute_expr_meta(k, bv, c1, c2, c3).km(E_ALLOC, "meta ovf")?;
        let sl = self.it.res(&self.nodes, h, max)?;
        self.nodes.push(EN { e, lbr, fv });
        self.it.s[sl] = li;
        Ok(EId(id))
    }
    fn bind(&mut self, lam: bool, t: EId, b: EId) -> KRes<EId> {
        self.al(if lam { KE::Lam(t, b) } else { KE::Pi(t, b) })
    }
    fn apps(&mut self, mut f: EId, args: &[EId]) -> KRes<EId> {
        for &a in args {
            f = self.al(KE::App(f, a))?;
        }
        Ok(f)
    }
    fn decomp(&self, mut e: EId) -> (EId, Vec<EId>) {
        let mut a = Vec::new();
        while let KE::App(f, x) = *self.get(e) {
            a.push(x);
            e = f;
        }
        a.reverse();
        (e, a)
    }
}
#[derive(Clone, Copy)]
struct LD {
    id: u32,
    ty: EId,
    val: Option<EId>,
}
#[inline]
fn is_cnat(s: &str) -> bool {
    is_canonical_decimal_nat_bytes(s.as_bytes())
}
const DELTA_NAME_BIT: u32 = 1u32 << 31;
const DELTA_ID_BIT: u64 = 1u64 << 63;
fn dec_dec(s: &str) -> Option<String> {
    if !is_cnat(s) || s == "0" {
        return None;
    }
    let mut d: Vec<u8> = s.bytes().collect();
    for b in d.iter_mut().rev() {
        if *b > b'0' {
            *b -= 1;
            break;
        }
        *b = b'9';
    }
    Some(match d.iter().position(|&b| b != b'0') {
        Some(i) => core::str::from_utf8(&d[i..]).ok()?.into(),
        None => "0".into(),
    })
}
fn split_dsegs(s: &str) -> Vec<(u8, &str, u64)> {
    if s.is_empty() {
        Vec::new()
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
    FullDag(&'a ExportDag),
    DeltaOverlay {
        checkpoint: &'a Bcp,
        overlay: &'a Deo,
    },
}
impl<'a> Kes<'a> {
    #[inline]
    fn delta(self) -> Option<(&'a Bcp, &'a Deo)> {
        match self {
            Self::FullDag(_) => None,
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => Some((checkpoint, overlay)),
        }
    }
    fn bd(self) -> &'a ExportDag {
        match self {
            Self::FullDag(d) => d,
            Self::DeltaOverlay {
                checkpoint,
                overlay: _,
            } => &checkpoint.base_dag,
        }
    }
    fn dname(self, n: u32) -> Option<&'a str> {
        let (_, ov) = self.delta().filter(|_| (n & DELTA_NAME_BIT) != 0)?;
        Some(
            ov.delta_names
                .get((n & !DELTA_NAME_BIT) as usize)
                .map_or("", String::as_str),
        )
    }
    fn get_expr(self, id: u64) -> Option<&'a ExportExpr> {
        if let Some((_, ov)) = self.delta().filter(|_| (id & DELTA_ID_BIT) != 0) {
            ov.exprs.get(usize::try_from(id & !DELTA_ID_BIT).ok()?)
        } else {
            self.bd().get_expr(id)
        }
    }
    fn get_decl(self, n: u32) -> Option<&'a ExportDecl> {
        match self.delta() {
            None => self.bd().get_decl(n),
            Some((cp, ov)) => ov.decls.get(&n).or_else(|| {
                cp.verified_base_decl_ids
                    .contains(&n)
                    .then(|| cp.base_dag.get_decl(n))
                    .flatten()
            }),
        }
    }
    fn base_only(self, n: u32) -> bool {
        self.delta().is_none_or(|(cp, ov)| {
            !ov.decls.contains_key(&n) && cp.verified_base_decl_ids.contains(&n)
        })
    }
    fn pin_nest(self, n: u32) -> bool {
        self.base_only(n) && self.bd().is_pinned_lean435_nested_decl(n)
    }
    fn collect_expr_const_deps(self, r: u64, deps: &mut Set<u32>) -> KRes<()> {
        collect_expr_deps_in_env(&self, r, false, deps).map_err(|e| kerr(E_UNK, e.message))
    }
    fn compute_transitive_decl_digest_by_id(self, id: u32) -> KRes<B3> {
        if self.base_only(id) {
            let bd = self.bd();
            bd.compute_transitive_decl_digest(&bd.names().display(id))
                .map_err(|e| kerr(e.code, e.message))
        } else {
            Ok(compute_transitive_decl_digest_in_env(
                &self,
                id,
                &mut ExportDeclDigestCtx::new(),
                &mut Map::new(),
                &mut Map::new(),
                0,
                false,
            )
            .map_err(|e| kerr(E_UNK, e.message))?
            .0)
        }
    }
    fn tdig_str(self, nm: &str) -> Result<B3, OptionBNoStdError> {
        let id = self.lookup_dotted_view(nm).ok_or_else(|| {
            OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("absent `{nm}`"))
        })?;
        self.compute_transitive_decl_digest_by_id(id)
            .map_err(|e| OptionBNoStdError::new(e.code, e.message))
    }
}
impl AstEnvView for Kes<'_> {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> {
        if let Some((_, ov)) = self.delta().filter(|_| (id & DELTA_ID_BIT) != 0) {
            ov.levels
                .get(usize::try_from(id & !DELTA_ID_BIT).ok()?)
                .copied()
        } else {
            self.bd().get_level(id)
        }
    }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> {
        self.get_expr(id)
    }
    fn get_decl_view(&self, n: u32) -> Option<&ExportDecl> {
        self.get_decl(n)
    }
    fn inductive_siblings_view(&self, n: u32) -> Option<&[u32]> {
        match self.delta() {
            None => self.bd().inductive_siblings(n),
            Some((cp, ov)) => ov
                .inductive_siblings
                .get(&n)
                .map(Vec::as_slice)
                .or_else(|| {
                    cp.verified_base_decl_ids
                        .contains(&n)
                        .then(|| cp.base_dag.inductive_siblings(n))
                        .flatten()
                }),
        }
    }
    fn name_matches_dotted(&self, n: u32, e: &str) -> bool {
        self.dname(n)
            .map_or_else(|| self.bd().names().matches_dotted_str(n, e), |s| s == e)
    }
    fn lookup_dotted_view(&self, d: &str) -> Option<u32> {
        match self.delta() {
            None => self.bd().names().lookup_dotted(d),
            Some((cp, ov)) => cp
                .lookup_name_by_display(d)
                .or_else(|| ov.delta_name_by_display.get(d).copied()),
        }
    }
    fn display_name_view(&self, n: u32) -> String {
        self.dname(n)
            .map_or_else(|| self.bd().names().display(n), ToString::to_string)
    }
    fn hash_name_view(&self, n: u32, h: &mut blake3::Hasher) {
        if let Some(d) = self.dname(n) {
            let ss = split_dsegs(d);
            h.update(&(ss.len() as u64).to_le_bytes());
            for (k, s, v) in ss {
                h.update(&[k]);
                if k == 2 {
                    h.update(&v.to_le_bytes());
                } else {
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                }
            }
            return;
        }
        self.bd().names().hash_into(n, h);
    }
    fn cmp_names_view(&self, a: u32, b: u32) -> Ord {
        if a == b {
            return Ord::Equal;
        }
        if self.delta().is_none() || ((a | b) & DELTA_NAME_BIT) == 0 {
            return self.bd().names().cmp_names(a, b);
        }
        let (da, db) = (self.display_name_view(a), self.display_name_view(b));
        let (sa, sb) = (split_dsegs(&da), split_dsegs(&db));
        for (&(ka, xa, na), &(kb, xb, nb)) in sa.iter().zip(&sb) {
            let o = cmp_name_seg(ka, xa, na, kb, xb, nb);
            if o != Ord::Equal {
                return o;
            }
        }
        sa.len().cmp(&sb.len())
    }
    fn cached_expr_digest_view(&self, id: u64) -> Option<B3> {
        (self.delta().is_none() || (id & DELTA_ID_BIT) == 0)
            .then(|| self.bd().expr_merkle_digest(id).ok())
            .flatten()
    }
}
struct DeltaEnvOverlay {
    delta_names: Vec<String>,
    delta_name_by_display: Map<String, u32>,
    levels: Vec<ExportLevel>,
    exprs: Vec<ExportExpr>,
    decls: Map<u32, ExportDecl>,
    decl_order: Vec<u32>,
    inductive_siblings: Map<u32, Vec<u32>>,
}
struct KernelChecker<'a, O: UnfoldObserver = NoOpUnfoldObserver> {
    g: Kes<'a>,
    lim: Kl,
    em: Em,
    obs: O,
    steps: u64,
    lv: LA<'a>,
    exprs: EA<'a>,
    blm: Option<&'a Map<u64, LId>>,
    bem: Option<&'a Map<u64, EId>>,
    lm: Map<u64, LId>,
    emp: Map<u64, EId>,
    lc: Vec<LD>,
    nfv: u32,
    bc: Option<&'a Caches>,
    cc: Caches,
    dc: Caches,
    dq: Set<(EId, EId)>,
    ns: [Option<u32>; 6],
    bp: [Option<bool>; 2],
    op: [Option<bool>; 8],
    ep: u64,
    bep: u64,
}
#[derive(Clone, Copy)]
enum OffsetRewrite<'s> {
    I(&'s [EId]),
    A(u32),
}
struct IR<'a> {
    d: &'a ExportDecl,
    np: u64,
    ni: u64,
    all: &'a [u32],
    cs: &'a [u32],
    rec: bool,
    refl: bool,
    nn: u64,
}
struct CR<'a> {
    d: &'a ExportDecl,
    ind: u32,
    ci: u64,
    np: u64,
    nf: u64,
}
fn lk_ec<V: Copy>(b: Option<&Map<u64, V>>, d: &Map<u64, V>, id: u64) -> Option<V> {
    ((id & DELTA_ID_BIT) == 0)
        .then(|| b.and_then(|m| m.get(&id).copied()))
        .flatten()
        .or_else(|| d.get(&id).copied())
}
#[inline]
fn is_st(i: &IR<'_>) -> bool {
    is_valid_struct_proj_target(i.rec, i.ni, i.cs.len(), i.all.len(), i.nn)
}
#[inline]
fn ostep(e: EId, ok: bool, c: Option<EId>) -> (EId, bool) {
    if ok {
        c.map_or((e, false), |v| (v, true))
    } else {
        (e, false)
    }
}
impl<'a, O: UnfoldObserver> KernelChecker<'a, O> {
    fn from_parts(
        env: Kes<'a>,
        lim: Kl,
        em: Em,
        obs: O,
        cp: Option<&'a Bcp>,
        ov_len: usize,
    ) -> Self {
        let op = cp.map_or([None; 8], |c| c.nat_op_pin_ok.map(|v| v.then_some(true)));
        let (bep, ep) = match cp {
            Some(c) => {
                let b = c.closure_blake3;
                let be = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
                (
                    be,
                    be ^ (ov_len as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1,
                )
            }
            None => (0, 1),
        };
        let ns = [
            "Nat",
            "Nat.zero",
            "Nat.succ",
            "String",
            "Bool.true",
            "Bool.false",
        ]
        .map(|s| env.lookup_dotted_view(s));
        Self {
            g: env,
            lim,
            em,
            obs,
            steps: 0,
            lv: LA::new(cp.map(|c| &c.levels), lim.max_expr_nodes),
            exprs: EA::new(cp.map(|c| &c.exprs), lim.max_expr_nodes),
            blm: cp.map(|c| &c.export_level_map),
            bem: cp.map(|c| &c.export_expr_map),
            lm: Map::new(),
            emp: Map::new(),
            lc: Vec::with_capacity(64),
            nfv: 1,
            bc: cp
                .filter(|_| em.uses_memos_and_fastpaths())
                .map(|c| &c.closed_caches),
            cc: Default::default(),
            dc: Default::default(),
            dq: Set::new(),
            ns,
            bp: [
                cp.and_then(|c| c.nat_pin_ok.then_some(true)),
                cp.and_then(|c| c.string_pin_ok.then_some(true)),
            ],
            op,
            ep,
            bep,
        }
    }
    #[inline]
    fn fast(&self) -> bool {
        self.em.uses_memos_and_fastpaths()
    }
    #[inline]
    fn get(&self, id: EId) -> &KE {
        self.exprs.get(id)
    }
    #[inline]
    fn al(&mut self, e: KE) -> KRes<EId> {
        self.exprs.al(e)
    }
    #[inline]
    fn ap(&mut self, f: EId, a: EId) -> KRes<EId> {
        self.al(KE::App(f, a))
    }
    #[inline]
    fn aps(&mut self, f: EId, a: &[EId]) -> KRes<EId> {
        self.exprs.apps(f, a)
    }
    #[inline]
    fn ap1(&mut self, f: EId, a: &[EId], l: EId) -> KRes<EId> {
        let r = self.aps(f, a)?;
        self.ap(r, l)
    }
    #[inline]
    fn cn(&mut self, n: u32, us: Vec<LId>) -> KRes<EId> {
        self.al(KE::Const(n, us))
    }
    #[inline]
    fn cna(&mut self, n: u32, us: Vec<LId>, a: &[EId]) -> KRes<EId> {
        let c = self.cn(n, us)?;
        self.aps(c, a)
    }
    #[inline]
    fn sr(&mut self, l: LId) -> KRes<EId> {
        self.al(KE::Sort(l))
    }
    #[inline]
    fn pj(&mut self, tn: u32, idx: u64, se: EId) -> KRes<EId> {
        self.al(KE::Proj(tn, idx, se))
    }
    #[inline]
    fn dp(&self, n: u32) -> String {
        self.g.display_name_view(n)
    }
    #[inline]
    fn dc(&self, e: EId) -> (EId, Vec<EId>) {
        self.exprs.decomp(e)
    }
    #[inline]
    fn loc(&self, id: u32) -> Option<LD> {
        self.lc.iter().rev().find(|ld| ld.id == id).copied()
    }
    #[inline]
    fn ck(&self, e: EId, k: Mk, ep: u64) -> ClosedTermCacheKey {
        ClosedTermCacheKey {
            env_epoch: ep,
            univ_context_hash: 0,
            expr_id: e.0,
            kind: k,
        }
    }
    fn indo(&self, n: u32) -> Option<IR<'a>> {
        let d = self.g.get_decl(n)?;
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
    fn ctoro(&self, n: u32) -> Option<CR<'a>> {
        let d = self.g.get_decl(n)?;
        let (ind, ci, np, nf) = d.detail.as_ctor()?;
        Some(CR { d, ind, ci, np, nf })
    }
    fn ind(&self, n: u32, c: &'static str) -> KRes<IR<'a>> {
        self.indo(n).km(c, "bad Ind")
    }
    #[inline]
    fn bud(&self) -> DriverBudgetState {
        DriverBudgetState {
            steps: self.steps,
            max_steps: self.lim.max_steps,
            max_depth: self.lim.max_depth,
        }
    }
    #[inline]
    fn axc(&self) -> &'static str {
        if self.g.delta().is_some() {
            E_DELTA_FORBIDDEN_AXIOM
        } else {
            E_FAX
        }
    }
    #[inline]
    fn isd(&self, n: u32) -> bool {
        self.g
            .delta()
            .is_some_and(|(_, ov)| ov.decls.contains_key(&n))
    }
    #[inline]
    fn mdrv(&self, e: DriverCoreError) -> Ne {
        map_driver_core_err(e, &self.lim, self.axc(), false)
    }
    #[inline]
    fn stp(&mut self) -> KRes<()> {
        self.steps = consume_fuel(self.steps, self.lim.max_steps).km(E_FUEL, "fuel")?;
        Ok(())
    }
    #[inline]
    fn chkd(&self, d: usize) -> KRes<()> {
        check_depth_bound(d, self.lim.max_depth).km(E_DEPTH, "depth")
    }
    #[inline]
    fn sd(&mut self, d: usize) -> KRes<()> {
        self.chkd(d)?;
        self.stp()
    }
    #[inline]
    fn cbud(&mut self, d: usize) -> KRes<()> {
        self.steps = check_driver_depth_and_step(self.bud(), d)
            .map_err(|e| self.mdrv(e))?
            .steps;
        Ok(())
    }
    #[inline]
    fn lcm(&self, e: EId, k: Mk) -> Option<EId> {
        if !self.fast() {
            return None;
        }
        let ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = self.exprs.meta(e);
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
        let (nm, cs, rec, dot, vf): (Option<u32>, usize, bool, &str, fn(bool, &B3) -> bool) = if s {
            (self.ns[3], 1, false, "String", verify_pinned_string_digest)
        } else {
            (self.ns[0], 2, true, "Nat", verify_pinned_nat_digest)
        };
        let sok = nm.and_then(|id| self.indo(id)).is_some_and(|x| {
            x.d.level_params.is_empty()
                && x.np == 0
                && x.ni == 0
                && !x.refl
                && x.nn == 0
                && x.cs.len() == cs
                && x.rec == rec
        });
        let ok = self.g.tdig_str(dot).is_ok_and(|d| vf(sok, &d));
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
            .is_ok_and(|d| verify_pinned_nat_op_digest(oi as u8, true, &d));
        self.op[oi] = Some(ok);
        ok
    }
    fn il(&mut self, eid: u64, alw: Option<&Set<u32>>, d: usize) -> KRes<LId> {
        self.sd(d)?;
        if alw.is_none() {
            if let Some(k) = lk_ec(self.blm, &self.lm, eid) {
                return Ok(k);
            }
        }
        let raw = self.g.get_level_view(eid).km(E_UNK, "dangling lvl")?;
        let nd = d + 1;
        let kid = match raw {
            ExportLevel::Zero => LId(0),
            ExportLevel::Succ(a) => {
                let ka = self.il(a, alw, nd)?;
                self.lv.sc(ka)?
            }
            ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => {
                let (ka, kb) = (self.il(a, alw, nd)?, self.il(b, alw, nd)?);
                if matches!(raw, ExportLevel::Max(_, _)) {
                    self.lv.max(ka, kb)?
                } else {
                    self.lv.imax(ka, kb)?
                }
            }
            ExportLevel::Param(nm) => {
                req_k!(alw.is_none_or(|a| a.contains(&nm)), E_ULP, "unbound lp");
                self.lv.pm(nm)?
            }
        };
        if alw.is_none() {
            self.lm.insert(eid, kid);
        }
        Ok(kid)
    }
    fn vlps(&mut self, r: u64, alw: &Set<u32>) -> KRes<()> {
        let (mut st, mut vis) = (vec![r], Set::new());
        while let Some(id) = st.pop() {
            if !vis.insert(id) {
                continue;
            }
            self.stp()?;
            let e = self.g.get_expr(id).km(E_UNK, "dangling expr")?;
            match e {
                ExportExpr::Sort(l) => {
                    self.il(*l, Some(alw), 0)?;
                }
                ExportExpr::Const { name: _, us } => {
                    us.iter()
                        .try_for_each(|&u| self.il(u, Some(alw), 0).map(|_| ()))?;
                }
                ExportExpr::Lit(ExportLit::NatVal(s)) if !is_cnat(s) => {
                    return kfail(E_NAT, "bad natVal")
                }
                _ => push_export_expr_children(e, &mut st),
            }
        }
        Ok(())
    }
    fn ie(&mut self, eid: u64, d: usize) -> KRes<EId> {
        use ExportExpr as EE;
        self.sd(d)?;
        if let Some(k) = lk_ec(self.bem, &self.emp, eid) {
            return Ok(k);
        }
        let expr = self.g.get_expr(eid).km(E_UNK, "dangling expr")?;
        let nd = d + 1;
        let kid = match expr {
            EE::MData { inner } => self.ie(*inner, nd)?,
            EE::BVar(i) => self.al(KE::BVar(u32::try_from(*i).km(E_BVAR, "BVar")?))?,
            EE::Sort(l) => {
                let kl = self.il(*l, None, nd)?;
                self.sr(kl)?
            }
            EE::Const { name, us } => {
                let kus = us
                    .iter()
                    .map(|&u| self.il(u, None, nd))
                    .collect::<KRes<Vec<_>>>()?;
                self.cn(*name, kus)?
            }
            EE::App {
                fn_expr: a,
                arg_expr: b,
            }
            | EE::Lam {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            }
            | EE::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            } => {
                let (x, y) = (self.ie(*a, nd)?, self.ie(*b, nd)?);
                self.al(match expr {
                    EE::App {
                        fn_expr: _,
                        arg_expr: _,
                    } => KE::App(x, y),
                    EE::Lam {
                        binder_name: _,
                        binder_info: _,
                        ty: _,
                        body: _,
                    } => KE::Lam(x, y),
                    _ => KE::Pi(x, y),
                })?
            }
            EE::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                let (t, v, b) = (self.ie(*ty, nd)?, self.ie(*val, nd)?, self.ie(*body, nd)?);
                self.al(KE::Let(t, v, b))?
            }
            EE::Lit(ExportLit::NatVal(s)) => {
                req_k!(is_cnat(s), E_NAT, "bad natVal");
                self.al(KE::Nat(s.clone()))?
            }
            EE::Lit(ExportLit::StrVal(s)) => self.al(KE::Str(s.clone()))?,
            EE::Proj {
                type_name: tn,
                idx,
                struct_expr: se,
            } => {
                let ks = self.ie(*se, nd)?;
                self.pj(*tn, *idx, ks)?
            }
        };
        self.emp.insert(eid, kid);
        Ok(kid)
    }
    fn i1(&mut self, e: EId, v: EId) -> KRes<EId> {
        self.rwo(e, Or::I(&[v]), 0, 0, &mut Map::new())
    }
    fn a1(&mut self, e: EId, fid: u32, d: usize) -> KRes<EId> {
        self.rwo(e, Or::A(fid), 0, d, &mut Map::new())
    }
    fn reb(
        &mut self,
        o: EId,
        k: KE,
        mut f: impl FnMut(&mut Self, EId, bool) -> KRes<EId>,
    ) -> KRes<EId> {
        match k {
            KE::App(a, b) | KE::Lam(a, b) | KE::Pi(a, b) => {
                let (na, nb) = (f(self, a, false)?, f(self, b, !matches!(k, KE::App(_, _)))?);
                if (na, nb) == (a, b) {
                    return Ok(o);
                }
                self.al(match k {
                    KE::App(_, _) => KE::App(na, nb),
                    KE::Lam(_, _) => KE::Lam(na, nb),
                    _ => KE::Pi(na, nb),
                })
            }
            KE::Let(t, v, b) => {
                let (nt, nv, nb) = (f(self, t, false)?, f(self, v, false)?, f(self, b, true)?);
                if (nt, nv, nb) == (t, v, b) {
                    Ok(o)
                } else {
                    self.al(KE::Let(nt, nv, nb))
                }
            }
            KE::Proj(tn, i, s) => {
                let ns = f(self, s, false)?;
                if ns == s {
                    Ok(o)
                } else {
                    self.pj(tn, i, ns)
                }
            }
            KE::BVar(_) | KE::FVar(_) | KE::Sort(_) | KE::Const(_, _) | KE::Nat(_) | KE::Str(_) => {
                Ok(o)
            }
        }
    }
    fn rbv(&mut self, e: EId, i: u32, m: Or<'_>, off: u32) -> KRes<EId> {
        use SubstBVarAction as S;
        match m {
            Or::I(s) => {
                match classify_instantiate_rev_bvar(i, off, s.len()).km(E_ALLOC, "BVar subst")? {
                    S::KeepBound => {
                        check_bvar_within_depth(i, off).km(E_BVAR, "BVar > off")?;
                        Ok(e)
                    }
                    S::ReplaceWithSubst { subst_pos: p } => Ok(s[p]),
                    S::ShiftDown { new_idx: n } => self.al(KE::BVar(n)),
                }
            }
            Or::A(_) => {
                let sh = shift_bvar_up_for_abstract(i, off).km(E_ALLOC, "BVar shift")?;
                if sh == i {
                    Ok(e)
                } else {
                    self.al(KE::BVar(sh))
                }
            }
        }
    }
    fn rwo(
        &mut self,
        e: EId,
        m: Or<'_>,
        off: u32,
        d: usize,
        memo: &mut Map<(EId, u32), EId>,
    ) -> KRes<EId> {
        let ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = self.exprs.meta(e);
        if self.fast() {
            let sk = match m {
                Or::I(s) => can_skip_instantiate(lbr, off, s.len()),
                Or::A(_) => can_skip_abstract_fvar(fv, lbr, off),
            };
            if sk {
                return Ok(e);
            }
            if let Some(&c) = memo.get(&(e, off)) {
                return Ok(c);
            }
        } else if matches!(m, Or::I(s) if s.is_empty()) {
            return Ok(e);
        }
        self.cbud(d)?;
        let nd = d + 1;
        let res = match self.get(e).clone() {
            KE::BVar(i) => self.rbv(e, i, m, off)?,
            KE::FVar(id) => match m {
                Or::A(fid) if id == fid => self.al(KE::BVar(off))?,
                _ => e,
            },
            o => self.reb(e, o, |c, ch, bump| {
                let no = if bump {
                    checked_next_binder_offset(off).km(E_DEPTH, "off")?
                } else {
                    off
                };
                c.rwo(ch, m, no, nd, memo)
            })?,
        };
        if self.fast() && memo.len() < 65_536 {
            memo.insert((e, off), res);
        }
        Ok(res)
    }
    fn ilv(&mut self, e: EId, ps: &[u32], args: &[LId], d: usize) -> KRes<EId> {
        req_k!(ps.len() == args.len(), E_UNIV, "expr lvl arity");
        if ps.is_empty() {
            return Ok(e);
        }
        self.sd(d)?;
        let nd = d + 1;
        match self.get(e).clone() {
            KE::Sort(l) => {
                let nl = self.lv.inst(l, ps, args, 0)?;
                if nl == l {
                    Ok(e)
                } else {
                    self.sr(nl)
                }
            }
            KE::Const(nm, us) => {
                let (mut ch, mut nus) = (false, Vec::with_capacity(us.len()));
                for u in us {
                    let nu = self.lv.inst(u, ps, args, 0)?;
                    ch |= nu != u;
                    nus.push(nu);
                }
                if !ch {
                    Ok(e)
                } else {
                    self.cn(nm, nus)
                }
            }
            o => self.reb(e, o, |c, ch, _| c.ilv(ch, ps, args, nd)),
        }
    }
    fn ploc(&mut self, ty: EId, val: Option<EId>) -> KRes<(u32, EId)> {
        let id = self.nfv;
        self.nfv = self.nfv.checked_add(1).km(E_ALLOC, "FVar")?;
        self.lc.push(LD { id, ty, val });
        Ok((id, self.al(KE::FVar(id))?))
    }
    fn svd<T>(&mut self, f: impl FnOnce(&mut Self) -> KRes<T>) -> KRes<T> {
        let n = self.lc.len();
        let r = f(self);
        self.lc.truncate(n);
        r
    }
    fn wloc<T>(
        &mut self,
        ty: EId,
        val: Option<EId>,
        f: impl FnOnce(&mut Self, u32, EId) -> KRes<T>,
    ) -> KRes<T> {
        self.svd(|c| {
            let (fid, fv) = c.ploc(ty, val)?;
            f(c, fid, fv)
        })
    }
    fn opi(&mut self, cur: EId, c: &'static str, d: usize) -> KRes<(EId, EId)> {
        let w = self.wh(cur, d)?;
        match *self.get(w) {
            KE::Pi(t, b) => Ok((t, b)),
            _ => kfail(c, "need Pi"),
        }
    }
    fn alps(&mut self, lps: &[u32]) -> KRes<Vec<LId>> {
        lps.iter().map(|&lp| self.lv.pm(lp)).collect()
    }
    fn enat(&mut self, e: EId, d: usize) -> KRes<Option<u128>> {
        let w = self.wh(e, d + 1)?;
        match self.get(w).clone() {
            KE::Nat(s) => Ok(is_cnat(&s).then(|| s.parse::<u128>().ok()).flatten()),
            KE::Const(n, us) if us.is_empty() && Some(n) == self.ns[1] => Ok(Some(0)),
            KE::App(f, a) if matches!(self.get(f), KE::Const(n, us) if us.is_empty() && Some(*n) == self.ns[2]) => {
                Ok(self.enat(a, d + 1)?.and_then(|n| n.checked_add(1)))
            }
            _ => Ok(None),
        }
    }
    fn rnop(&mut self, nm: u32, a: &[EId], d: usize) -> KRes<Option<EId>> {
        if a.len() != 2 {
            return Ok(None);
        }
        let Some(oi) = NAT_OPS
            .iter()
            .position(|&(x, _)| self.g.name_matches_dotted(nm, x))
        else {
            return Ok(None);
        };
        if !self.pno(oi) {
            return Ok(None);
        }
        let (Some(x), Some(y)) = (self.enat(a[0], d + 1)?, self.enat(a[1], d + 1)?) else {
            return Ok(None);
        };
        match eval_pinned_nat_builtin(NAT_OPS[oi].1, true, x, y) {
            NatBuiltinOutcome::BoolVal(fl) => self.ns[if fl { 4 } else { 5 }]
                .map(|n| self.cn(n, Vec::new()))
                .transpose(),
            NatBuiltinOutcome::NatVal(v) => Ok(Some(self.al(KE::Nat(v.to_string()))?)),
            NatBuiltinOutcome::FallbackToCic => Ok(None),
        }
    }
    fn enlit(&mut self, e: EId) -> KRes<Option<EId>> {
        let KE::Nat(s) = self.get(e).clone() else {
            return Ok(None);
        };
        let c = is_cnat(&s);
        match guard_nat_lit_expand(c, c && self.pbi(false)) {
            Err(_) => return kfail(E_NAT, "bad natVal"),
            Ok(false) => return Ok(None),
            Ok(true) => {}
        }
        if s == "0" {
            return self.ns[1].map(|z| self.cn(z, Vec::new())).transpose();
        }
        let (Some(sc), Some(pr)) = (self.ns[2], dec_dec(&s)) else {
            return Ok(None);
        };
        let (s_e, p_e) = (self.cn(sc, Vec::new())?, self.al(KE::Nat(pr))?);
        Ok(Some(self.ap(s_e, p_e)?))
    }
    fn esct(&mut self, inm: u32, maj: EId, d: usize) -> KRes<Option<EId>> {
        let Some(ind) = self.indo(inm) else {
            return Ok(None);
        };
        let st = is_st(&ind);
        let Some(c) = st.then(|| self.ctoro(ind.cs[0])).flatten() else {
            return Ok(None);
        };
        let mw = self.iw(maj, false, d + 1)?;
        let (mp, (th, ta)) = (self.iprop(mw, d)?, self.dc(mw));
        let KE::Const(ti, tus) = self.get(th).clone() else {
            return Ok(None);
        };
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
    fn arr(
        &mut self,
        rd: &'a ExportDecl,
        rhs: u64,
        us: &[LId],
        p: &[EId],
        f: &[EId],
        t: &[EId],
        d: usize,
    ) -> KRes<EId> {
        let rr = self.ie(rhs, d)?;
        let r = self.ilv(rr, &rd.level_params, us, d)?;
        let o = self.aps(r, p)?;
        let o = self.aps(o, f)?;
        self.aps(o, t)
    }
    fn rrec(&mut self, rd: &'a ExportDecl, us: &[LId], a: &[EId], d: usize) -> KRes<Option<EId>> {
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
        }) = compute_rec_reduction_layout(
            np,
            nm,
            nmin,
            ni,
            a.len(),
            rd.level_params.len(),
            us.len(),
        )
        .km(E_UNIV, "rec univ")?
        else {
            return Ok(None);
        };
        let vm = check_inductive_recursor_major_bounds(np, nm, nmin, ni, a.len())
            .km(E_REC, "rec major")?;
        req_k!(vm == mi, E_REC, "rec major");
        let (mraw, nd) = (a[vm], d + 1);
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let mw = self.iw(mraw, false, nd)?;
            if let KE::Const(inm, ius) = self.get(self.dc(mw).0).clone() {
                if inm == all[0]
                    && self
                        .g
                        .get_decl(rules[0].ctor)
                        .is_some_and(|cd| cd.level_params.len() == ius.len())
                {
                    let ca = self.cna(rules[0].ctor, ius, &a[..np as usize])?;
                    let ct = self.inf(ca, false, nd)?;
                    if guard_k_like_reduction(
                        k,
                        rules.len(),
                        rules[0].nfields,
                        all.len(),
                        true,
                        true,
                        self.deq(ct, mw, nd)?,
                    ) {
                        return Ok(Some(self.arr(
                            rd,
                            rules[0].rhs,
                            us,
                            &a[..pe],
                            &[],
                            &a[ts..],
                            nd,
                        )?));
                    }
                }
            }
        }
        let mut maj = self.wh(mraw, nd)?;
        if let Some(ex) = self.enlit(maj)? {
            maj = ex;
        }
        let (mut mh, mut ma) = self.dc(maj);
        if !matches!(self.get(mh), KE::Const(n, _) if rules.iter().any(|r| r.ctor == *n))
            && all.len() == 1
        {
            if let Some(et) = self.esct(all[0], maj, nd)? {
                (mh, ma) = self.dc(et);
            }
        }
        let KE::Const(cn, _) = *self.get(mh) else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| r.ctor == cn) else {
            return Ok(None);
        };
        let Some((fs, fe)) = validate_iota_ctor_args(np, rule.nfields, ma.len()) else {
            return Ok(None);
        };
        Ok(Some(self.arr(
            rd,
            rule.rhs,
            us,
            &a[..pe],
            &ma[fs..fe],
            &a[ts..],
            nd,
        )?))
    }
    fn rq(&mut self, qk: Qk, a: &[EId], d: usize) -> KRes<Option<EId>> {
        let cqk = match qk {
            Qk::Type => CoreQuotKind::Type,
            Qk::Ctor => CoreQuotKind::Ctor,
            Qk::Lift => CoreQuotKind::Lift,
            Qk::Ind => CoreQuotKind::Ind,
        };
        let Some(QuotReductionLayout {
            f_idx: _,
            major_idx: mi,
            tail_start: _,
        }) = guard_quot_reduction(cqk, a.len(), true, 3)
        else {
            return Ok(None);
        };
        let (mh, ma) = self.wa(a[mi], d + 1)?;
        let iqc = matches!(
            *self.get(mh),
            KE::Const(n, _) if self.g.get_decl(n).is_some_and(|d| matches!(d.detail, DD::Quot { quot_kind: Qk::Ctor }))
        );
        let Some(QuotReductionLayout {
            f_idx: fi,
            major_idx: _,
            tail_start: ts,
        }) = guard_quot_reduction(cqk, a.len(), iqc, ma.len())
        else {
            return Ok(None);
        };
        let o = self.ap(a[fi], ma[2])?;
        Ok(Some(self.aps(o, &a[ts..])?))
    }
    fn wa(&mut self, e: EId, d: usize) -> KRes<(EId, Vec<EId>)> {
        let w = self.wh(e, d)?;
        Ok(self.dc(w))
    }
    fn iw(&mut self, e: EId, c: bool, d: usize) -> KRes<EId> {
        let t = self.inf(e, c, d)?;
        self.wh(t, d)
    }
    fn rproj(&mut self, tn: u32, idx: u64, se: EId, d: usize) -> KRes<Option<EId>> {
        let (h, a) = self.wa(se, d + 1)?;
        let KE::Const(cn, _) = *self.get(h) else {
            return Ok(None);
        };
        Ok(self
            .ctoro(cn)
            .and_then(|c| guard_proj_reduction(c.ind, tn, idx, c.np, c.nf, a.len()))
            .map(|p| a[p]))
    }
    #[inline]
    fn swh(&mut self, d: usize, inp: WhnfStepInput) -> KRes<WhnfStepAction> {
        let (nb, act) = whnf_driver_step(self.bud(), d, inp).map_err(|e| self.mdrv(e))?;
        self.steps = nb.steps;
        Ok(act)
    }
    fn wca(&mut self, e: EId, d: usize) -> KRes<(EId, bool)> {
        use WhnfStepAction as WA;
        let (nd, (hd, a)) = (d + 1, self.dc(e));
        let hw = self.wc(hd, nd)?;
        let (mut lc, mut lb, hl) = (0usize, hw, matches!(self.get(hw), KE::Lam(_, _)));
        if hl {
            let mb = if self.fast() { a.len() } else { a.len().min(1) };
            while lc < mb {
                if let KE::Lam(_, b) = *self.get(lb) {
                    lb = b;
                    lc += 1;
                } else {
                    break;
                }
            }
        }
        let ch = match self.get(hw).clone() {
            KE::Const(n, us) => Some((n, us)),
            _ => None,
        };
        let cd = ch.as_ref().and_then(|(n, _)| self.g.get_decl(*n));
        let (hr, hq, hd_) = match (cd, ch.as_ref().is_some_and(|(_, u)| u.is_empty())) {
            (Some(d), _) if d.detail.as_rec().is_some() => (true, false, false),
            (Some(d), _) if matches!(d.detail, DD::Quot { quot_kind: _ }) => (false, true, false),
            (Some(d), true) if matches!(d.detail, DD::Def { hints: _ }) => (false, false, true),
            _ => (false, false, false),
        };
        let act = self.swh(
            d,
            WhnfStepInput::App {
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
                let i = self.rwo(lb, Or::I(&a[..applied]), 0, nd, &mut Map::new())?;
                return Ok((self.aps(i, &a[applied..])?, true));
            }
            (WA::TryReduceRec, Some((_, us)), Some(decl)) => self.rrec(decl, &us, &a, nd)?,
            (WA::TryReduceQuot, _, Some(decl)) => match decl.detail {
                DD::Quot { quot_kind } => self.rq(quot_kind, &a, nd)?,
                _ => None,
            },
            (WA::TryReduceNatBuiltin, Some((n, _)), _) if self.fast() => self.rnop(n, &a, nd)?,
            (WA::RebuildAppWithNewHead, _, _) => return Ok((self.aps(hw, &a)?, false)),
            (WA::TryReduceRec | WA::TryReduceQuot | WA::TryReduceNatBuiltin, _, _) => None,
            _ => return Ok((e, false)),
        };
        Ok(match red {
            Some(r) => (r, true),
            None => (if hw != hd { self.aps(hw, &a)? } else { e }, false),
        })
    }
    fn wc(&mut self, mut e: EId, d: usize) -> KRes<EId> {
        use WhnfStepAction as WA;
        use WhnfStepInput as WI;
        self.chkd(d)?;
        loop {
            let (nx, ct) = match self.get(e).clone() {
                KE::FVar(id) => {
                    let lv = self.loc(id).and_then(|x| x.val);
                    let a = self.swh(
                        d,
                        WI::FVar {
                            has_local_val: lv.is_some(),
                        },
                    )?;
                    ostep(e, matches!(a, WA::ReduceZetaFVar), lv)
                }
                KE::Let(_, v, b) => {
                    self.swh(d, WI::LetE)?;
                    (self.i1(b, v)?, true)
                }
                KE::Proj(tn, i, se) => {
                    let r = self.rproj(tn, i, se, d + 1)?;
                    let a = self.swh(
                        d,
                        WI::Proj {
                            reduced: r.is_some(),
                        },
                    )?;
                    ostep(e, matches!(a, WA::ReduceProj), r)
                }
                KE::App(_, _) => self.wca(e, d)?,
                _ => {
                    self.swh(d, WI::WeakHeadValue)?;
                    (e, false)
                }
            };
            if !ct {
                return Ok(nx);
            }
            e = nx;
        }
    }
    fn udef(&mut self, e: EId, ctx: Uc, d: usize) -> KRes<Option<EId>> {
        let (h, a) = self.dc(e);
        let KE::Const(nm, us) = self.get(h).clone() else {
            return Ok(None);
        };
        let Some(decl) = self.g.get_decl(nm) else {
            return Ok(None);
        };
        let (id, hv, el, au) = (
            decl.kind == DK::Def,
            decl.value_expr.is_some(),
            decl.level_params.len(),
            us.len(),
        );
        let ok = if O::IS_NOOP {
            guard_delta_unfold(id, hv, el, au)
        } else {
            let dn = self.dp(nm);
            guard_delta_unfold_observed(&mut self.obs, &dn, ctx, id, hv, el, au)
        }
        .km(E_UNIV, "def univ")?;
        let Some(vid) = ok.then_some(decl.value_expr).flatten() else {
            return Ok(None);
        };
        let nd = d + 1;
        let vk = self.ie(vid, nd)?;
        let vi = self.ilv(vk, &decl.level_params, &us, nd)?;
        Ok(Some(self.aps(vi, &a)?))
    }
    fn rmem(&mut self, k: EId, m: ExprMeta, v: EId, kind: Mk) {
        if !self.fast() {
            return;
        }
        let (ix, ic) = (memo_idx(kind), matches!(kind, Mk::CheckedType));
        if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(
            m.loose_bvar_range,
            m.has_fvar,
            DriverMemoVerdict::VerifiedExpr(v.0),
        ) {
            let cid = EId(id);
            self.cc[ix].insert(k, cid);
            if ic {
                self.cc[2].insert(k, cid);
            }
            return;
        }
        if m.loose_bvar_range == 0 {
            if self.dc[ix].len() < 65_536 {
                self.dc[ix].insert(k, v);
            }
            if ic && self.dc[2].len() < 65_536 {
                self.dc[2].insert(k, v);
            }
        }
    }
    fn wh(&mut self, orig: EId, d: usize) -> KRes<EId> {
        let (ns, nd) =
            check_whnf_step_budget_and_depth(self.steps, self.lim.max_steps, d, self.lim.max_depth)
                .map_err(|e| match e {
                    WhnfCoreError::DepthExceeded => kerr(E_DEPTH, "depth"),
                    _ => kerr(E_FUEL, "fuel"),
                })?;
        self.steps = ns;
        if let Some(c) = self.lcm(orig, Mk::ClosedWhnf) {
            return Ok(c);
        }
        let m = self.exprs.meta(orig);
        if self.fast() && m.loose_bvar_range == 0 {
            if let Some(&c) = self.dc[0].get(&orig) {
                return Ok(c);
            }
        }
        let mut e = self.wc(orig, nd)?;
        while let Some(u) = self.udef(e, Uc::Whnf, nd)? {
            e = self.wc(u, nd)?;
        }
        self.rmem(orig, m, e, Mk::ClosedWhnf);
        Ok(e)
    }
    fn iws(&mut self, ty: EId, c: bool, d: usize) -> KRes<Option<LId>> {
        let sw = self.iw(ty, c, d + 1)?;
        Ok(match *self.get(sw) {
            KE::Sort(u) => Some(u),
            _ => None,
        })
    }
    fn esort(&mut self, ty: EId, d: usize) -> KRes<LId> {
        self.iws(ty, true, d)?.km(E_NTY, "need Sort")
    }
    fn iprop(&mut self, ty: EId, d: usize) -> KRes<bool> {
        match self.iws(ty, false, d)? {
            Some(u) => self.lv.z(u),
            None => Ok(false),
        }
    }
    fn cppf(&mut self, sp: bool, fty: EId, d: usize) -> KRes<()> {
        let ip = !sp || self.iprop(fty, d)?;
        check_proj_prop_field_guard(sp, ip).km(E_PELIM, "Prop proj")
    }
    fn iba(&mut self, ty: EId, val: Option<EId>, body: EId, ch: bool, nd: usize) -> KRes<EId> {
        self.wloc(ty, val, |c, fid, fv| {
            let op = c.i1(body, fv)?;
            let bt = c.inf(op, ch, nd)?;
            c.a1(bt, fid, nd)
        })
    }
    fn ilit(&mut self, s: bool, ns: Option<&str>) -> KRes<EId> {
        let nm = self.ns[if s { 3 } else { 0 }];
        let pr = nm.is_some_and(|n| self.g.get_decl(n).is_some());
        let pin = pr && self.pbi(s);
        let chk = match ns {
            Some(x) => check_nat_literal_typing(x.as_bytes(), pr, pin),
            None => check_string_literal_typing(pr, pin),
        };
        if let Err(err) = chk {
            return kfail(
                match err {
                    IndCoreError::InvalidNatLit => E_NAT,
                    _ if !pr => E_UNK,
                    _ => E_IND,
                },
                "bad lit",
            );
        }
        self.cn(nm.km(E_UNK, "no lit ty")?, Vec::new())
    }
    fn ilet(&mut self, ty: EId, val: EId, body: EId, ch: bool, nd: usize) -> KRes<EId> {
        if ch {
            self.esort(ty, nd)?;
            let vt = self.inf(val, true, nd)?;
            let eq = self.deq(vt, ty, nd)?;
            check_let_typing(true, true, eq).km(E_TY, "LetE")?;
        }
        let abs = self.iba(ty, Some(val), body, ch, nd)?;
        self.i1(abs, val)
    }
    fn iproj(&mut self, tn: u32, idx: u64, se: EId, ch: bool, d: usize) -> KRes<EId> {
        let (e, nd) = (E_PROJ, d + 1);
        let stw = self.iw(se, ch, nd)?;
        let (hd, ta) = self.dc(stw);
        let KE::Const(inm, ius) = self.get(hd).clone() else {
            return kfail(e, "Proj");
        };
        let ind = self.ind(inm, e)?;
        req_k!(!ind.cs.is_empty(), e, "Proj ctor");
        let ct = self.ctoro(ind.cs[0]).km(e, "Proj ctor")?;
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
            ctor_lps_len: ct.d.level_params.len(),
        })
        .map_err(|err| {
            kerr(
                if matches!(err, IndCoreError::LevelArityMismatch) {
                    E_UNIV
                } else {
                    e
                },
                "Proj",
            )
        })?;
        let raw = self.ie(ct.d.type_expr, nd)?;
        let cur = self.ilv(raw, &ct.d.level_params, &ius, nd)?;
        let (mut cur, sp) = (self.ppis(cur, &ta, e, nd)?, self.iprop(stw, nd)?);
        for pi in 0..idx {
            let (pt, body) = self.opi(cur, e, nd)?;
            self.cppf(sp, pt, nd)?;
            let pp = self.pj(tn, pi, se)?;
            cur = self.i1(body, pp)?;
        }
        let (ft, _) = self.opi(cur, e, nd)?;
        self.cppf(sp, ft, nd)?;
        Ok(ft)
    }
    fn inf(&mut self, e: EId, ch: bool, d: usize) -> KRes<EId> {
        let mk = if ch {
            Mk::CheckedType
        } else {
            Mk::InferredType
        };
        let m = self.exprs.meta(e);
        let co = self.lcm(e, mk);
        let ck = self.ck(e, mk, self.ep);
        let (nb, act) = infer_type_driver_step(
            self.bud(),
            d,
            InferStepInput::Enter {
                has_cached_hit: co.is_some(),
                cached_expr_id: co.map_or(0, |c| c.0),
                entry_key: ck,
                query_key: ck,
                query_loose_bvar_range: m.loose_bvar_range,
                query_has_fvar: m.has_fvar,
                allow_base_overlay: true,
                base_env_epoch: self.bep,
            },
        )
        .map_err(|err| self.mdrv(err))?;
        self.steps = nb.steps;
        if let InferStepAction::ReturnCached(id) = act {
            return Ok(EId(id));
        }
        if self.fast() && m.loose_bvar_range == 0 {
            let hit = if ch {
                self.dc[1].get(&e)
            } else {
                self.dc[2].get(&e).or_else(|| self.dc[1].get(&e))
            };
            if let Some(&c) = hit {
                return Ok(c);
            }
        }
        let nd = d + 1;
        let res = match self.get(e).clone() {
            KE::BVar(_) => return kfail(E_BVAR, "BVar"),
            KE::FVar(id) => self.loc(id).km(E_BVAR, "FVar")?.ty,
            KE::Sort(u) => {
                let nx = check_sort_typing_level_bound(
                    u.0,
                    self.lv.bs().len(),
                    self.lv.n.len(),
                    self.lv.m,
                )
                .map_err(mle)?;
                let su = self.lv.sc(u)?;
                req_k!(self.lv.n.len() <= nx, E_ALLOC, "Sort");
                self.sr(VSt::ver(u, su).map_err(mle)?.v())?
            }
            KE::Nat(ref s) => self.ilit(false, Some(s))?,
            KE::Str(_) => self.ilit(true, None)?,
            KE::Const(nm, us) => {
                let dcl = self.g.get_decl(nm).km(E_UNK, "undecl")?;
                check_const_universe_arity(dcl.level_params.len(), us.len())
                    .km(E_LAR, "univ arity")?;
                let tk = self.ie(dcl.type_expr, nd)?;
                self.ilv(tk, &dcl.level_params, &us, nd)?
            }
            KE::App(f, a) => {
                let ftw = self.iw(f, ch, nd)?;
                let KE::Pi(dom, cod) = *self.get(ftw) else {
                    return kfail(E_NFN, "not Pi");
                };
                let aok = !ch || {
                    let at = self.inf(a, true, nd)?;
                    self.deq(at, dom, nd)?
                };
                check_app_typing(true, ch, aok).km(E_TY, "app arg")?;
                self.i1(cod, a)?
            }
            KE::Lam(ty, body) => {
                if ch {
                    self.esort(ty, nd)?;
                }
                let abs = self.iba(ty, None, body, ch, nd)?;
                self.al(KE::Pi(ty, abs))?
            }
            KE::Pi(ty, body) => {
                let u = self.iws(ty, ch, d)?;
                let v = if u.is_some() {
                    self.wloc(ty, None, |c, _, fv| {
                        let op = c.i1(body, fv)?;
                        c.iws(op, ch, d)
                    })?
                } else {
                    None
                };
                check_pi_typing(u.is_some(), v.is_some()).km(E_NTY, "Pi Sort")?;
                let (u, v) = u.zip(v).km(E_NTY, "Pi Sort")?;
                let im = self.lv.imax(u, v)?;
                let (dp, cp, rp) = (self.lv.z(u)?, self.lv.z(v)?, self.lv.z(im)?);
                let rm =
                    self.lv.leq(v, im, 0, 0)? && (!self.lv.nz(v, 0) || self.lv.leq(u, im, 0, 0)?);
                self.sr(VPs::ver(dp, cp, rp, rm, im).map_err(mle)?.v())?
            }
            KE::Let(ty, val, body) => self.ilet(ty, val, body, ch, nd)?,
            KE::Proj(tn, idx, se) => self.iproj(tn, idx, se, ch, d)?,
        };
        self.rmem(e, m, res, mk);
        Ok(res)
    }
    fn lleq(&mut self, a: &[LId], b: &[LId]) -> KRes<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (&x, &y) in a.iter().zip(b) {
            if !self.lv.eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn uhint(&self, e: EId) -> Option<CoreReducibilityHint> {
        let KE::Const(nm, _) = *self.get(self.dc(e).0) else {
            return None;
        };
        match self.g.get_decl(nm)?.detail {
            DD::Def {
                hints: ReducibilityHint::Abbrev,
            } => Some(CoreReducibilityHint::Abbrev),
            DD::Def {
                hints: ReducibilityHint::Regular(h),
            } => Some(CoreReducibilityHint::Regular(h)),
            DD::Def {
                hints: ReducibilityHint::Opaque,
            } => Some(CoreReducibilityHint::Opaque),
            _ => None,
        }
    }
    fn adeq(&mut self, a: &[EId], b: &[EId], d: usize) -> KRes<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (&x, &y) in a.iter().zip(b) {
            if !self.deq(x, y, d)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    #[inline]
    fn sdeq(&mut self, d: usize, inp: DefEqStepInput) -> KRes<DefEqStepAction> {
        let (nb, act) = is_def_eq_driver_step(self.bud(), d, self.lv.bs(), &self.lv.n, inp)
            .map_err(|e| self.mdrv(e))?;
        self.steps = nb.steps;
        Ok(act)
    }
    #[inline]
    fn fdeq(&mut self, d: usize, t: EId, s: EId, sort: Option<LId>) -> KRes<DefEqStepAction> {
        self.sdeq(
            d,
            DefEqStepInput::FastCheck {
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
    #[inline]
    fn dfuel(&mut self, t: EId, s: EId, ta: usize, sa: usize, heq: bool) -> KRes<bool> {
        let (ns, m) = check_def_eq_fuel_and_structural_match(
            self.steps,
            self.lim.max_steps,
            t.0,
            s.0,
            ta,
            sa,
            heq,
        )
        .km(E_FUEL, "fuel")?;
        self.steps = ns;
        Ok(m)
    }
    fn pirr(&mut self, t: EId, s: EId, d: usize) -> KRes<Option<bool>> {
        let sp = |e: &KE| matches!(e, KE::Sort(_) | KE::Pi(_, _));
        if sp(self.get(t)) || sp(self.get(s)) {
            return Ok(None);
        }
        let (nd, tt) = (d + 1, self.inf(t, false, d + 1)?);
        let Some(u) = self.iws(tt, false, d)? else {
            return Ok(None);
        };
        match self.fdeq(d, t, s, Some(u))? {
            DefEqStepAction::ReturnBool(b) => Ok(Some(b)),
            DefEqStepAction::ApplyProofIrrelCheckTypes => {
                let st = self.inf(s, false, nd)?;
                Ok(Some(self.deq(tt, st, nd)?))
            }
            _ => Ok(None),
        }
    }
    fn etas(&mut self, cs: EId, os: EId, d: usize) -> KRes<bool> {
        let (h, a) = self.dc(cs);
        let KE::Const(cn, _) = *self.get(h) else {
            return Ok(false);
        };
        let Some((c, ind)) = self
            .ctoro(cn)
            .and_then(|c| self.indo(c.ind).map(|i| (c, i)))
        else {
            return Ok(false);
        };
        let st = is_st(&ind);
        if guard_struct_eta_def_eq(st, a.len(), c.np, c.nf, true).is_none() {
            return Ok(false);
        }
        let nd = d + 1;
        let (t1, t2) = (self.inf(cs, false, nd)?, self.inf(os, false, nd)?);
        let Some(ps) = guard_struct_eta_def_eq(st, a.len(), c.np, c.nf, self.deq(t1, t2, nd)?)
        else {
            return Ok(false);
        };
        for i in 0..c.nf {
            let p = self.pj(c.ind, i, os)?;
            if !self.deq(a[ps + i as usize], p, nd)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn deq(&mut self, t: EId, s: EId, d: usize) -> KRes<bool> {
        let p = if t <= s { (t, s) } else { (s, t) };
        if self.fast() && self.dq.contains(&p) {
            return Ok(true);
        }
        let eq = self.dequ(t, s, d)?;
        if eq
            && self.fast()
            && self.dq.len() < 65_536
            && self.exprs.meta(t).loose_bvar_range == 0
            && self.exprs.meta(s).loose_bvar_range == 0
        {
            self.dq.insert(p);
        }
        Ok(eq)
    }
    fn dequ(&mut self, ti: EId, si: EId, d: usize) -> KRes<bool> {
        use DefEqStepAction as DA;
        use DefEqStepInput as DI;
        let nd = d + 1;
        if let DA::ReturnBool(b) = self.fdeq(d, ti, si, None)? {
            return Ok(b);
        }
        let (mut t, mut s, mut red) = (ti, si, false);
        loop {
            if red && self.dfuel(t, s, 0, 0, false)? {
                return Ok(true);
            }
            if let Some(ir) = self.pirr(t, s, nd)? {
                return Ok(ir);
            }
            if !red {
                (t, s, red) = (self.wc(t, nd)?, self.wc(s, nd)?, true);
                continue;
            }
            match (self.get(t).clone(), self.get(s).clone()) {
                (KE::Sort(u1), KE::Sort(u2)) => return self.lv.eq(u1, u2),
                (KE::Nat(a), KE::Nat(b)) | (KE::Str(a), KE::Str(b)) => return Ok(a == b),
                (KE::Nat(_), KE::Str(_)) | (KE::Str(_), KE::Nat(_)) => return Ok(false),
                (KE::Nat(_), _) | (_, KE::Nat(_)) => {
                    let dst = if matches!(self.get(t), KE::Nat(_)) {
                        &mut t
                    } else {
                        &mut s
                    };
                    if let Some(ex) = self.enlit(*dst)? {
                        *dst = ex;
                        continue;
                    }
                }
                (KE::Lam(t1, b1), KE::Lam(t2, b2)) | (KE::Pi(t1, b1), KE::Pi(t2, b2)) => {
                    return Ok(self.deq(t1, t2, nd)?
                        && self.wloc(t1, None, |c, _, fv| {
                            let (o1, o2) = (c.i1(b1, fv)?, c.i1(b2, fv)?);
                            c.deq(o1, o2, nd)
                        })?);
                }
                (KE::Lam(ty, body), _) | (_, KE::Lam(ty, body)) => {
                    let ll = matches!(self.get(t), KE::Lam(_, _));
                    let oth = if ll { s } else { t };
                    let ow = self.iw(oth, false, nd)?;
                    let KE::Pi(od, _) = *self.get(ow) else {
                        return Ok(false);
                    };
                    let (d1, d2) = if ll { (ty, od) } else { (od, ty) };
                    if !self.deq(d1, d2, nd)? {
                        return Ok(false);
                    }
                    return self.wloc(ty, None, |c, _, fv| {
                        let (ob, oa) = (c.i1(body, fv)?, c.ap(oth, fv)?);
                        let (x, y) = if ll { (ob, oa) } else { (oa, ob) };
                        c.deq(x, y, nd)
                    });
                }
                _ => {}
            }
            let ((lh, rh), (th, ta), (sh, sa), mut shd, mut eqa) = (
                (self.uhint(t), self.uhint(s)),
                self.dc(t),
                self.dc(s),
                false,
                false,
            );
            if (self.fast() || lh.is_none()) && ta.len() == sa.len() {
                if let (KE::Const(n1, u1), KE::Const(n2, u2)) =
                    (self.get(th).clone(), self.get(sh).clone())
                {
                    if n1 == n2 {
                        shd = true;
                        eqa = self.lleq(&u1, &u2)? && self.adeq(&ta, &sa, nd + 1)?;
                    }
                }
            }
            match self.sdeq(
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
                    if let Some(u) = self.udef(*dst, ctx, nd)? {
                        *dst = self.wc(u, nd)?;
                        continue;
                    }
                }
                _ => {}
            }
            break;
        }
        let (tw, sw) = (self.wh(t, nd)?, self.wh(s, nd)?);
        let rt = self.sdeq(
            d,
            DI::FullWhnfRetry {
                lhs_changed: tw != t,
                rhs_changed: sw != s,
            },
        )?;
        if matches!(rt, DA::RetryAfterFullWhnf) {
            return self.deq(tw, sw, nd);
        }
        let ((th, ta), (sh, sa)) = (self.dc(t), self.dc(s));
        let heq = ta.len() == sa.len()
            && match (self.get(th).clone(), self.get(sh).clone()) {
                (KE::FVar(a), KE::FVar(b)) | (KE::BVar(a), KE::BVar(b)) => a == b,
                (KE::Const(n1, u1), KE::Const(n2, u2)) => n1 == n2 && self.lleq(&u1, &u2)?,
                (KE::Proj(t1, i1, e1), KE::Proj(t2, i2, e2)) => {
                    t1 == t2 && i1 == i2 && self.deq(e1, e2, nd)?
                }
                _ => false,
            };
        Ok(
            (self.dfuel(t, s, ta.len(), sa.len(), heq)? && self.adeq(&ta, &sa, nd + 1)?)
                || self.etas(t, s, nd)?
                || self.etas(s, t, nd)?,
        )
    }
    fn aeq(&mut self, a: EId, b: EId, d: usize) -> KRes<bool> {
        self.sd(d)?;
        if a == b {
            return Ok(true);
        }
        let (nd, ps) = (
            d + 1,
            match (self.get(a).clone(), self.get(b).clone()) {
                (KE::BVar(x), KE::BVar(y)) | (KE::FVar(x), KE::FVar(y)) => return Ok(x == y),
                (KE::Sort(x), KE::Sort(y)) => return self.lv.eq(x, y),
                (KE::Const(n1, u1), KE::Const(n2, u2)) => {
                    return Ok(n1 == n2 && self.lleq(&u1, &u2)?);
                }
                (KE::Nat(x), KE::Nat(y)) | (KE::Str(x), KE::Str(y)) => return Ok(x == y),
                (KE::App(a1, b1), KE::App(a2, b2))
                | (KE::Lam(a1, b1), KE::Lam(a2, b2))
                | (KE::Pi(a1, b1), KE::Pi(a2, b2)) => [Some((a1, a2)), Some((b1, b2)), None],
                (KE::Let(t1, v1, b1), KE::Let(t2, v2, b2)) => {
                    [Some((t1, t2)), Some((v1, v2)), Some((b1, b2))]
                }
                (KE::Proj(t1, i1, s1), KE::Proj(t2, i2, s2)) if t1 == t2 && i1 == i2 => {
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
    fn mnt(&mut self, r: EId, tgts: &Set<u32>, iall: Option<&[u32]>, depth: usize) -> KRes<bool> {
        let (mut vis, mut wl) = (Set::new(), vec![(r, depth)]);
        while let Some((e, d)) = wl.pop() {
            self.chkd(d)?;
            if !vis.insert(e) {
                continue;
            }
            self.stp()?;
            let nd = d + 1;
            match *self.get(e) {
                KE::Const(nm, _) => {
                    let ir = iall.is_some_and(|ba| {
                        self.g
                            .get_decl(nm)
                            .and_then(|d| d.detail.as_rec())
                            .is_some_and(|(ra, _, _)| ra.iter().any(|r| ba.contains(r)))
                    });
                    if tgts.contains(&nm) || ir {
                        return Ok(true);
                    }
                }
                KE::Proj(tn, _, s) => {
                    if tgts.contains(&tn) {
                        return Ok(true);
                    }
                    wl.push((s, nd));
                }
                KE::App(f, a) | KE::Lam(f, a) | KE::Pi(f, a) => wl.extend([(a, nd), (f, nd)]),
                KE::Let(t, v, b) => wl.extend([(b, nd), (v, nd), (t, nd)]),
                KE::BVar(_) | KE::FVar(_) | KE::Sort(_) | KE::Nat(_) | KE::Str(_) => {}
            }
        }
        Ok(false)
    }
    fn mkb(&mut self, bs: &[IndB], mut body: EId, lam: bool) -> KRes<EId> {
        for &(fid, _, dom) in bs.iter().rev() {
            let abs = self.a1(body, fid, 0)?;
            body = self.exprs.bind(lam, dom, abs)?;
        }
        Ok(body)
    }
    fn mkp(&mut self, tys: &[EId], mut body: EId) -> KRes<EId> {
        for &ty in tys.iter().rev() {
            body = self.al(KE::Pi(ty, body))?;
        }
        Ok(body)
    }
    fn rdd(&mut self, d: &ExportDecl, pay: Dcp<'_>) -> Result<Vs, DriverCoreError> {
        let (nb, s) = check_decl_driver(
            self.bud(),
            self.lv.bs(),
            &self.lv.n,
            DeclCheckInput {
                decl_name: d.name,
                level_params_unique: true,
                level_params_len: d.level_params.len(),
                expr_level_params_valid: true,
                payload: pay,
            },
        )?;
        self.steps = nb.steps;
        Ok(s)
    }
    fn rd(&mut self, d: &ExportDecl, pay: Dcp<'_>) -> KRes<Vs> {
        self.rdd(d, pay).map_err(|e| self.mdrv(e))
    }
    fn lmlps(&mut self, us: &[LId], lps: &[u32]) -> KRes<bool> {
        let e = self.alps(lps)?;
        self.lleq(us, &e)
    }
    fn pnest(&self, n: u32, nn: u64) -> bool {
        nn != 0 && self.g.pin_nest(n)
    }
    fn cpt(&mut self, mut cur: EId, ps: &[IndB], cs: bool, c: &'static str) -> KRes<EId> {
        for &(_, pfv, pdom) in ps {
            let (dom, body) = self.opi(cur, c, 0)?;
            if cs {
                self.esort(dom, 0)?;
            }
            req_k!(self.deq(dom, pdom, 0)?, c, "param");
            cur = self.i1(body, pfv)?;
        }
        Ok(cur)
    }
    fn ppis(&mut self, mut cur: EId, a: &[EId], c: &'static str, d: usize) -> KRes<EId> {
        for &x in a {
            let (_, body) = self.opi(cur, c, d)?;
            cur = self.i1(body, x)?;
        }
        Ok(cur)
    }
    fn pb(&mut self, ty: EId, bs: &mut Vec<IndB>, fvs: &mut Vec<EId>) -> KRes<EId> {
        let (fid, fv) = self.ploc(ty, None)?;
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
    ) -> KRes<(Vec<IndB>, Vec<EId>, EId)> {
        let (mut bs, mut fvs) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for _ in 0..n {
            let (dom, body) = self.opi(cur, c, 0)?;
            if es {
                self.esort(dom, 0)?;
            }
            let fv = self.pb(dom, &mut bs, &mut fvs)?;
            cur = self.i1(body, fv)?;
        }
        Ok((bs, fvs, cur))
    }
    fn oipl(&mut self, id: &ExportDecl, c: &'static str) -> KRes<(Vec<IndB>, Vec<EId>, LId)> {
        let DD::Ind {
            num_params: np,
            num_indices: ni,
            all: _,
            ctors: _,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = id.detail
        else {
            return kfail(c, "not Ind");
        };
        let (np, ni) = (to_us(np, c)?, to_us(ni, c)?);
        req_k!(np.saturating_add(ni) <= self.lim.max_depth, c, "ind arity");
        let rt = self.ie(id.type_expr, 0)?;
        let (ps, pfvs, cur) = self.opis(rt, np, true, c)?;
        let lvl = self.svd(|ch| {
            let (_, _, mut t) = ch.opis(cur, ni, true, c)?;
            t = ch.wh(t, 0)?;
            match *ch.get(t) {
                KE::Sort(u) => Ok(u),
                _ => kfail(c, "ind Sort"),
            }
        })?;
        Ok((ps, pfvs, lvl))
    }
    fn rqc(&mut self, nm: &str, ek: Qk, u: LId) -> KRes<EId> {
        let q = self.g.lookup_dotted_view(nm).km(E_QUOT, "no Quot")?;
        let ok = self
            .g
            .get_decl(q)
            .is_some_and(|qd| matches!(qd.detail, DD::Quot { quot_kind } if quot_kind == ek));
        req_k!(ok, E_QUOT, "bad Quot");
        self.cn(q, vec![u])
    }
    fn cquot(&mut self, decl: &ExportDecl, qk: Qk, tk: EId) -> KRes<()> {
        let e = E_QUOT;
        check_quot_decl_header_and_arity(
            qk.tag(),
            self.g.name_matches_dotted(decl.name, qk.expected_name()),
            decl.level_params.len(),
            decl.value_expr.is_some(),
        )
        .km(e, "bad Quot")?;
        self.esort(tk, 0)?;
        let (prop, u) = (self.sr(LId(0))?, self.lv.pm(decl.level_params[0])?);
        let su = self.sr(u)?;
        let mut b = [EId(0); 5];
        for i in 0..5 {
            b[i] = self.al(KE::BVar(i as u32))?;
        }
        let [b0, b1, b2, b3, b4] = b;
        let rt = self.mkp(&[b0, b1], prop)?;
        let exp = match qk {
            Qk::Type => self.mkp(&[su, rt], su)?,
            Qk::Ctor => {
                let qc = self.rqc("Quot", Qk::Type, u)?;
                let r = self.aps(qc, &[b2, b1])?;
                self.mkp(&[su, rt, b1], r)?
            }
            Qk::Lift => {
                let qc = self.rqc("Quot", Qk::Type, u)?;
                let eq_nm = self.g.lookup_dotted_view("Eq").km(e, "no Eq")?;
                let eq = self.ind(eq_nm, e)?;
                let rnm = validate_quot_eq_single_ctor(eq.cs).km(e, "Eq ctor")?;
                let rf = self.ctoro(rnm).km(e, "Eq.refl")?;
                req_k!(
                    eq.d.value_expr.is_none()
                        && eq.d.level_params.len() == 1
                        && eq.np == 2
                        && eq.ni == 1
                        && eq.all == [eq_nm]
                        && !eq.rec
                        && !eq.refl
                        && eq.nn == 0
                        && self.g.name_matches_dotted(rnm, "Eq.refl")
                        && rf.d.value_expr.is_none()
                        && rf.d.level_params.len() == 1
                        && rf.ind == eq_nm
                        && rf.ci == 0
                        && rf.np == 2
                        && rf.nf == 0,
                    e,
                    "bad Eq"
                );
                let (etk, ueq, rtk, ur) = (
                    self.ie(eq.d.type_expr, 0)?,
                    self.lv.pm(eq.d.level_params[0])?,
                    self.ie(rf.d.type_expr, 0)?,
                    self.lv.pm(rf.d.level_params[0])?,
                );
                let (sueq, sur, era) = (
                    self.sr(ueq)?,
                    self.sr(ur)?,
                    self.cna(eq_nm, vec![ur], &[b1, b0, b0])?,
                );
                let (eeq, erf) = (self.mkp(&[sueq, b0, b1], prop)?, self.mkp(&[sur, b0], era)?);
                req_k!(self.aeq(etk, eeq, 0)? && self.aeq(rtk, erf, 0)?, e, "Eq ty");
                let vl = self.lv.pm(decl.level_params[1])?;
                let (sv, ft, rab, fa, fb) = (
                    self.sr(vl)?,
                    self.mkp(&[b2], b1)?,
                    self.aps(b4, &[b1, b0])?,
                    self.ap(b3, b2)?,
                    self.ap(b3, b1)?,
                );
                let eqf = self.cna(eq_nm, vec![vl], &[b4, fa, fb])?;
                let (ht, qt) = (self.mkp(&[b3, b4, rab], eqf)?, self.aps(qc, &[b4, b3])?);
                self.mkp(&[su, rt, sv, ft, ht, qt], b3)?
            }
            Qk::Ind => {
                let qc = self.rqc("Quot", Qk::Type, u)?;
                let qmc = self.rqc("Quot.mk", Qk::Ctor, u)?;
                let (q10, qma, q32, bq) = (
                    self.aps(qc, &[b1, b0])?,
                    self.aps(qmc, &[b3, b2, b0])?,
                    self.aps(qc, &[b3, b2])?,
                    self.ap(b2, b0)?,
                );
                let (bt, bqm) = (self.mkp(&[q10], prop)?, self.ap(b1, qma)?);
                let mt = self.mkp(&[b2], bqm)?;
                self.mkp(&[su, rt, bt, mt, q32], bq)?
            }
        };
        req_k!(self.aeq(tk, exp, 0)?, e, "quot ty");
        Ok(())
    }
    fn cmi(&mut self, c: &CR<'_>, iall: &Set<u32>) -> KRes<bool> {
        self.svd(|ch| {
            let cur = ch.ie(c.d.type_expr, 0)?;
            let np = usize::try_from(c.np).unwrap_or(0).min(ch.lim.max_depth);
            let Ok((_, _, cur)) = ch.opis(cur, np, false, E_REC) else {
                return Ok(false);
            };
            let nf = usize::try_from(c.nf).unwrap_or(0).min(ch.lim.max_depth);
            let Ok((fs, _, _)) = ch.opis(cur, nf, false, E_REC) else {
                return Ok(false);
            };
            for &(_, _, ft) in &fs {
                let wf = ch.wh(ft, 0)?;
                if ch.mnt(wf, iall, None, 0)? {
                    return Ok(true);
                }
            }
            Ok(false)
        })
    }
    fn cbs(&self, sib: u32, excl: Option<&Set<u32>>, out: &mut Set<u32>) {
        if let Some(s) = self.indo(sib) {
            out.extend(s.cs.iter().copied());
        }
        if let Some(ms) = self.g.inductive_siblings_view(sib) {
            out.extend(
                ms.iter()
                    .copied()
                    .filter(|m| excl.is_none_or(|x| !x.contains(m))),
            );
        }
    }
    fn cind(&mut self, d: &ExportDecl, tk: EId) -> KRes<Vs> {
        let e = E_IND;
        let DD::Ind {
            num_params: np,
            num_indices: _,
            ref all,
            ctors: ref cs,
            is_rec: ir,
            is_reflexive: _,
            num_nested: nn,
        } = d.detail
        else {
            return kfail(e, "not Ind");
        };
        let (isd, ipn) = (self.isd(d.name), self.pnest(d.name, nn));
        validate_ind_all_mutual_scc(d.name, all, d.value_expr.is_some(), nn, ir, isd, ipn)
            .km(e, "ind SCC")?;
        let (mut bn, mut sm, mut seen, mut hrec) = (Set::new(), true, Set::new(), false);
        for &sib in all {
            bn.insert(sib);
            let s = self.ind(sib, e)?;
            let sp = self.pnest(sib, s.nn);
            sm &= s.rec == ir;
            req_k!(
                s.d.level_params == d.level_params
                    && s.np == np
                    && s.all == all.as_slice()
                    && s.nn == nn
                    && verify_nested_inductive_admission(s.nn, s.rec, self.isd(sib), sp, sp)
                        .is_ok(),
                e,
                "sib"
            );
            self.cbs(sib, None, &mut bn);
        }
        req_k!(!self.mnt(tk, &bn, Some(all), 0)?, e, "self ref");
        self.esort(tk, 0)?;
        self.svd(|ch| {
            let (ps, _, il) = ch.oipl(d, e)?;
            for &sib in all.iter().filter(|&&s| s != d.name) {
                let s = ch.ind(sib, e)?;
                let ni = to_us(s.ni, e)?;
                ch.svd(|c2| {
                    let sr = c2.ie(s.d.type_expr, 0)?;
                    let sc = c2.cpt(sr, &ps, false, e)?;
                    let (_, _, mut t) = c2.opis(sc, ni, false, e)?;
                    t = c2.wh(t, 0)?;
                    match *c2.exprs.get(t) {
                        KE::Sort(su) if c2.lv.eq(su, il)? => Ok(()),
                        _ => kfail(e, "sib sort"),
                    }
                })?;
            }
            Ok(())
        })?;
        for (i, &cn) in cs.iter().enumerate() {
            let c = self.ctoro(cn).km(e, "ctor")?;
            req_k!(
                seen.insert(cn)
                    && c.ind == d.name
                    && c.ci == i as u64
                    && c.np == np
                    && c.d.level_params == d.level_params,
                e,
                "ctor meta"
            );
        }
        if sm && ir && nn == 0 {
            let iall: Set<u32> = all.iter().copied().collect();
            'scan: for &sib in all {
                for &cn in self.indo(sib).map_or(&[][..], |s| s.cs) {
                    if let Some(c) = self.ctoro(cn) {
                        if self.cmi(&c, &iall)? {
                            hrec = true;
                            break 'scan;
                        }
                    }
                }
            }
        }
        let vr = VIm::ver(ir, sm, nn != 0, hrec).km(e, "isRec")?;
        self.rd(
            d,
            Dcp::Ind {
                self_name: d.name,
                all,
                has_value_expr: d.value_expr.is_some(),
                num_nested: nn,
                is_rec: vr.v(),
                is_delta_decl: isd,
                is_pinned_nested: ipn,
                ty_is_sort: true,
            },
        )
    }
    fn csp(&mut self, ft: EId, ib: &Set<u32>, pfvs: &[EId], ilps: &[u32], d: usize) -> KRes<bool> {
        let e = E_CTOR;
        self.cbud(d)?;
        let nd = d + 1;
        let Some(w) = (if self.mnt(ft, ib, None, 0)? {
            let w = self.wh(ft, nd)?;
            self.mnt(w, ib, None, 0)?.then_some(w)
        } else {
            None
        }) else {
            return Ok(
                check_strictly_positive_step(StrictPosOccurrence::NoIndMention).unwrap_or(false),
            );
        };
        if let KE::Pi(dom, body) = *self.get(w) {
            let dm = self.mnt(dom, ib, None, 0)?;
            check_strictly_positive_step(StrictPosOccurrence::ForallArrow {
                dom_mentions_ind: dm,
            })
            .km(e, "non-pos arrow")?;
            return self.wloc(dom, None, |c, _, fv| {
                let op = c.i1(body, fv)?;
                c.csp(op, ib, pfvs, ilps, nd)
            });
        }
        let (hd, a) = self.dc(w);
        let KE::Const(inm, us) = self.get(hd).clone() else {
            return kfail(e, "non-pos head");
        };
        req_k!(ib.contains(&inm), e, "non-pos Ind");
        let tgt = self.ind(inm, e)?;
        let aus = self.lmlps(&us, ilps)?;
        let ap = a.len() >= pfvs.len()
            && (pfvs.len() as u64) == tgt.np
            && self.adeq(&a[..pfvs.len()], pfvs, nd)?;
        let mut ai = false;
        for &x in a.get(pfvs.len()..).unwrap_or(&[]) {
            if self.mnt(x, ib, None, 0)? {
                ai = true;
                break;
            }
        }
        check_strictly_positive_step(StrictPosOccurrence::AppliedHead {
            head_is_const: true,
            head_in_ind_all: true,
            us_len: us.len(),
            ind_lps_len: ilps.len(),
            all_us_eq_params: aus,
            args_len: a.len(),
            target_num_params: tgt.np,
            target_num_indices: tgt.ni,
            param_fvs_len: pfvs.len(),
            all_params_def_eq: ap,
            any_index_mentions_ind: ai,
        })
        .km(e, "strict pos")
    }
    fn cctor(&mut self, d: &ExportDecl, tk: EId) -> KRes<Vs> {
        let e = E_CTOR;
        let (inm, cidx, np, nfields) = d.detail.as_ctor().km(e, "not Ctor")?;
        let ind = self.ind(inm, e)?;
        let (cpin, ipin, isd) = (
            self.pnest(d.name, ind.nn),
            self.pnest(inm, ind.nn),
            self.isd(d.name),
        );
        let (nf, ipn) = validate_ctor_telescope_and_metadata(
            d.value_expr.is_some(),
            d.name,
            cidx,
            np,
            nfields,
            &d.level_params,
            ind.np,
            ind.cs,
            &ind.d.level_params,
            ind.rec,
            self.lim.max_depth,
            ind.nn,
            isd,
            cpin,
            ipin,
        )
        .km(e, "ctor meta")?;
        let (ib, mut fb): (Set<u32>, Set<u32>) =
            (ind.all.iter().copied().collect(), Set::from([d.name]));
        for &sib in ind.all {
            self.cbs(sib, Some(&ib), &mut fb);
        }
        req_k!(!self.mnt(tk, &fb, Some(ind.all), 0)?, e, "self ref");
        self.esort(tk, 0)?;
        self.svd(|ch| {
            let (ip, pfvs, il) = ch.oipl(ind.d, e)?;
            let (ipr, mut cur) = (ch.lv.z(il)?, ch.cpt(tk, &ip, true, e)?);
            for _ in 0..nf {
                let (ft, body) = ch.opi(cur, e, 0)?;
                let fs = ch.esort(ft, 0)?;
                req_k!(ipr || ch.lv.leq(fs, il, 0, 0)?, e, "field univ");
                req_k!(
                    !(ipn || ch.csp(ft, &ib, &pfvs, &ind.d.level_params, 0)?) || ind.rec,
                    e,
                    "non-rec Ind"
                );
                let (_, fv) = ch.ploc(ft, None)?;
                cur = ch.i1(body, fv)?;
            }
            let (rh, ra) = ch.wa(cur, 0)?;
            let KE::Const(rnm, rus) = ch.get(rh).clone() else {
                return kfail(e, "ctor ret");
            };
            req_k!(
                rnm == inm
                    && ch.lmlps(&rus, &ind.d.level_params)?
                    && ra.len() == pfvs.len().saturating_add(ind.ni as usize),
                e,
                "ctor ret"
            );
            req_k!(ch.adeq(&ra[..pfvs.len()], &pfvs, 0)?, e, "ctor param");
            for &ia in &ra[pfvs.len()..] {
                req_k!(!ch.mnt(ia, &ib, None, 0)?, e, "ctor idx");
            }
            Ok(())
        })?;
        self.rd(
            d,
            Dcp::Ctor {
                has_value_expr: d.value_expr.is_some(),
                ctor_name: d.name,
                cidx,
                ctor_num_params: np,
                ctor_num_fields: nfields,
                ctor_lps: &d.level_params,
                ind_num_params: ind.np,
                ind_ctors: ind.cs,
                ind_lps: &ind.d.level_params,
                ind_is_rec: ind.rec,
                max_depth: self.lim.max_depth,
                num_nested: ind.nn,
                is_delta_decl: isd,
                ctor_pinned_nested: cpin,
                ind_pinned_nested: ipin,
                ty_is_sort: true,
                strict_positivity_ok: true,
            },
        )
    }
    fn isse(&mut self, ind: &IR<'a>) -> KRes<bool> {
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
            let (ip, pfvs, _) = ch.oipl(ind.d, E_REC)?;
            let cr = ch.ie(c.d.type_expr, 0)?;
            let Ok(cur) = ch.ppis(cr, &pfvs, E_REC, 0) else {
                return Ok(false);
            };
            let nf = usize::try_from(c.nf).unwrap_or(usize::MAX);
            let Ok((fs, _, cur)) = ch.opis(cur, nf, false, E_REC) else {
                return Ok(false);
            };
            let (_, ra) = ch.wa(cur, 0)?;
            let ri = ra.get(ip.len()..).unwrap_or(&[]);
            for &(fid, _, ft) in &fs {
                if !ch.iprop(ft, 0)?
                    && !ri
                        .iter()
                        .any(|&a| matches!(*ch.get(a), KE::FVar(id) if id == fid))
                {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }
    fn orcf(&mut self, cnm: u32, pfvs: &[EId]) -> KRes<(Vec<IndB>, Vec<EId>, EId)> {
        let c = self.ctoro(cnm).km(E_REC, "rec ctor")?;
        let nf = to_us(c.nf, E_REC)?;
        let cc = self.ie(c.d.type_expr, 0)?;
        let cc = self.ppis(cc, pfvs, E_REC, 0)?;
        self.opis(cc, nf, false, E_REC)
    }
    fn crihs<T>(
        &mut self,
        fb: &[IndB],
        ib: &Set<u32>,
        pl: usize,
        mut bld: impl FnMut(&mut Self, &[IndB], u32, &[EId], EId) -> KRes<T>,
    ) -> KRes<Vec<T>> {
        let mut out = Vec::new();
        for &(_, fv, ft) in fb {
            if !self.mnt(ft, ib, None, 0)? {
                continue;
            }
            out.push(self.svd(|c3| {
                let (mut ex, mut efvs, mut cur) = (Vec::new(), Vec::new(), ft);
                loop {
                    cur = c3.wh(cur, 0)?;
                    let KE::Pi(dom, body) = *c3.get(cur) else {
                        break;
                    };
                    let lf = c3.pb(dom, &mut ex, &mut efvs)?;
                    cur = c3.i1(body, lf)?;
                }
                let (fh, fa) = c3.dc(cur);
                let KE::Const(rin, _) = *c3.get(fh) else {
                    return kfail(E_REC, "rec field");
                };
                let af = c3.aps(fv, &efvs)?;
                let idxs = fa.get(pl..).km(E_REC, "rec field")?;
                bld(c3, &ex, rin, idxs, af)
            })?);
        }
        Ok(out)
    }
    fn bimp(
        &mut self,
        id: &ExportDecl,
        inm: u32,
        nidx: u64,
        ilps: &[LId],
        pfvs: &[EId],
        rf: impl FnOnce(&mut Self, &[EId], EId) -> KRes<EId>,
    ) -> KRes<EId> {
        self.svd(|c2| {
            let cur = c2.ie(id.type_expr, 0)?;
            let cur = c2.ppis(cur, pfvs, E_REC, 0)?;
            let (mut tail, ifvs, _) = c2.opis(cur, to_us(nidx, E_REC)?, false, E_REC)?;
            let ip = c2.cna(inm, ilps.to_vec(), pfvs)?;
            let mty = c2.aps(ip, &ifvs)?;
            let (mid, mfv) = c2.ploc(mty, None)?;
            let ret = rf(c2, &ifvs, mfv)?;
            tail.push((mid, mfv, mty));
            c2.mkb(&tail, ret, false)
        })
    }
    fn crec(&mut self, d: &ExportDecl, tk: EId, alps: &Set<u32>) -> KRes<Vs> {
        let e = E_REC;
        req_k!(d.value_expr.is_none(), e, "rec val");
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
            return kfail(e, "not Rec");
        };
        req_k!(!all.is_empty(), e, "rec all");
        let (rpin, ppin) = (self.g.pin_nest(d.name), self.g.pin_nest(all[0]));
        if rpin
            && ppin
            && verify_nested_inductive_admission(1, true, self.isd(d.name), rpin, ppin).is_ok()
        {
            self.esort(tk, 0)?;
            for r in rules {
                self.vlps(r.rhs, alps)?;
                let rk = self.ie(r.rhs, 0)?;
                self.inf(rk, true, 0)?;
            }
            self.cbud(0)?;
            return Ok(Vs {
                name: d.name,
                kind: DriverDeclKind::Rec,
                permitted_axiom_bit: 0,
                is_monomorphic: d.level_params.is_empty(),
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            });
        }
        let rns = self.dp(d.name);
        let tidx = all
            .iter()
            .position(|&x| rns == format!("{}.rec", self.dp(x)))
            .km(e, "rec name")?;
        let (tinm, mut tmin) = (all[tidx], 0u64);
        let tgt = self.ind(tinm, e)?;
        req_k!(tgt.nn == 0 && tgt.all == all.as_slice(), e, "rec all");
        for &snm in all {
            let s = self.ind(snm, e)?;
            req_k!(s.np == tgt.np && s.nn == 0, e, "rec sib");
            tmin = tmin.saturating_add(s.cs.len() as u64);
        }
        let il = self.svd(|c| Ok(c.oipl(tgt.d, e)?.2))?;
        let (ipr, idnz, sub, ks) = (
            self.lv.z(il)?,
            self.lv.nz(il, 0),
            self.isse(&tgt)?,
            tgt.cs.len() == 1 && self.ctoro(tgt.cs[0]).is_some_and(|c| c.nf == 0),
        );
        let vk = VRk::ver(ipr, all.len(), tgt.cs.len(), ks, k).km(e, "k flag")?;
        let rinp = RecTelescopeInput {
            has_value_expr: d.value_expr.is_some(),
            all_len: all.len(),
            num_params: np,
            ind_num_params: tgt.np,
            num_indices: ni,
            ind_num_indices: tgt.ni,
            num_motives: nm,
            num_minors: nmin,
            total_minors: tmin,
            rules_len: rules.len(),
            target_ctors_len: tgt.cs.len(),
            ind_is_prop: ipr,
            can_large_elim: idnz || sub,
            k_flag: vk.v(),
            k_single_ctor_zero_fields: ks,
        };
        let emode = validate_rec_telescope_and_elim(rinp, &d.level_params, &tgt.d.level_params)
            .map_err(|err| {
                kerr(
                    if matches!(err, IndCoreError::IllegalPropElim) {
                        E_PELIM
                    } else {
                        e
                    },
                    "rec tele",
                )
            })?;
        let vle = VLe::ver(
            !idnz,
            matches!(emode, RecElimMode::PropOnly),
            all.len(),
            tgt.cs.len(),
            sub,
        )
        .km(E_PELIM, "large elim")?;
        let elvl = if vle.v() {
            LId(0)
        } else {
            self.lv.pm(d.level_params[0])?
        };
        for (
            &ec,
            &ExportRecRule {
                ctor,
                nfields,
                rhs: _,
            },
        ) in tgt.cs.iter().zip(rules)
        {
            req_k!(
                ctor == ec && self.ctoro(ctor).km(e, "rule")?.nf == nfields,
                e,
                "rec rule"
            );
        }
        self.esort(tk, 0)?;
        let (ilpsk, rlpsk, ib) = (
            self.alps(&tgt.d.level_params)?,
            self.alps(&d.level_params)?,
            all.iter().copied().collect::<Set<u32>>(),
        );
        let (ety, erhss) = self.svd(|ch| {
            let (pb, pfvs, _) = ch.oipl(tgt.d, e)?;
            let (mut mb, mut mfvs, es, mut mnb, mut mnfvs, mut tsp) = (
                Vec::with_capacity(all.len()),
                Vec::with_capacity(all.len()),
                ch.sr(elvl)?,
                Vec::new(),
                Vec::new(),
                Vec::with_capacity(tgt.cs.len()),
            );
            for &snm in all {
                let s = ch.ind(snm, e)?;
                let mt = ch.bimp(s.d, snm, s.ni, &ilpsk, &pfvs, |_, _, _| Ok(es))?;
                ch.pb(mt, &mut mb, &mut mfvs)?;
            }
            for (sidx, &snm) in all.iter().enumerate() {
                for &cnm in ch.ind(snm, e)?.cs {
                    let mty = ch.svd(|c2| {
                        let (fb, ffvs, cc) = c2.orcf(cnm, &pfvs)?;
                        let ihts = c2.crihs(&fb, &ib, pfvs.len(), |c3, ex, rin, ridx, af| {
                            let mi = all.iter().position(|&a| a == rin).km(e, "rec OOB")?;
                            let b = c3.ap1(mfvs[mi], ridx, af)?;
                            c3.mkb(ex, b, false)
                        })?;
                        let mut ihb = Vec::with_capacity(ihts.len());
                        for iht in ihts {
                            let (iid, ifv) = c2.ploc(iht, None)?;
                            ihb.push((iid, ifv, iht));
                        }
                        let (_, ra) = c2.wa(cc, 0)?;
                        let ridx = ra.get(pfvs.len()..).km(e, "ctor ret")?;
                        let cp = c2.cna(cnm, ilpsk.clone(), &pfvs)?;
                        let ca = c2.aps(cp, &ffvs)?;
                        let mr = c2.ap1(mfvs[sidx], ridx, ca)?;
                        let wih = c2.mkb(&ihb, mr, false)?;
                        c2.mkb(&fb, wih, false)
                    })?;
                    let fv = ch.pb(mty, &mut mnb, &mut mnfvs)?;
                    if sidx == tidx {
                        tsp.push((fv, cnm));
                    }
                }
            }
            let suf = ch.bimp(tgt.d, tinm, tgt.ni, &ilpsk, &pfvs, |c2, idxs, mfv| {
                c2.ap1(mfvs[tidx], idxs, mfv)
            })?;
            let pref: Vec<IndB> = pb.iter().chain(&mb).chain(&mnb).copied().collect();
            let ety = ch.mkb(&pref, suf, false)?;
            let erhs = tsp
                .iter()
                .map(|&(mfv, cnm)| {
                    let inner = ch.svd(|c2| {
                        let (fb, ffvs, _) = c2.orcf(cnm, &pfvs)?;
                        let iht = c2.crihs(&fb, &ib, pfvs.len(), |c3, ex, rin, ridx, af| {
                            let rcn = if rin == tinm {
                                d.name
                            } else {
                                c3.g.lookup_dotted_view(&format!("{}.rec", c3.dp(rin)))
                                    .km(e, "no sib rec")?
                            };
                            let mut rc = c3.cn(rcn, rlpsk.clone())?;
                            for sl in [&pfvs[..], &mfvs[..], &mnfvs[..], ridx] {
                                rc = c3.aps(rc, sl)?;
                            }
                            let rc = c3.ap(rc, af)?;
                            c3.mkb(ex, rc, true)
                        })?;
                        let ba = c2.aps(mfv, &ffvs)?;
                        let ba = c2.aps(ba, &iht)?;
                        c2.mkb(&fb, ba, true)
                    })?;
                    ch.mkb(&pref, inner, true)
                })
                .collect::<KRes<Vec<_>>>()?;
            Ok((ety, erhs))
        })?;
        req_k!(self.deq(tk, ety, 0)?, e, "rec ty");
        let pmc = np.saturating_add(nm).saturating_add(nmin) as usize;
        for (rule, &erhs) in rules.iter().zip(&erhss) {
            self.vlps(rule.rhs, alps)?;
            let rk = self.ie(rule.rhs, 0)?;
            self.inf(rk, true, 0)?;
            req_k!(self.deq(rk, erhs, 0)?, e, "rec rhs");
            let lok = self.svd(|ch| {
                let (mut ca, mut ce) = (rk, erhs);
                for _ in 0..pmc.saturating_add(rule.nfields as usize) {
                    let (&KE::Lam(t1, b1), &KE::Lam(t2, b2)) = (ch.get(ca), ch.get(ce)) else {
                        return Ok(false);
                    };
                    if !ch.deq(t1, t2, 0)? {
                        return Ok(false);
                    }
                    let (_, fv) = ch.ploc(t1, None)?;
                    (ca, ce) = (ch.i1(b1, fv)?, ch.i1(b2, fv)?);
                }
                ch.aeq(ca, ce, 0)
            })?;
            req_k!(lok, e, "rec alpha");
        }
        self.rd(
            d,
            Dcp::Rec {
                inp: rinp,
                rec_lps: &d.level_params,
                ind_lps: &tgt.d.level_params,
                ty_is_sort: true,
                rules_verified: true,
            },
        )
    }
    fn cdecl(&mut self, d: &ExportDecl) -> KRes<Vs> {
        use DriverCoreError as DE;
        for m in &mut self.dc {
            m.clear();
        }
        self.dq.clear();
        let lpc = check_export_dag_level_param_count_and_unique(
            &d.level_params,
            self.lim.max_depth.max(MAX_NOSTD_EXPR_DEPTH),
        )
        .km(E_ULP, "bad lps")?;
        let alw: Set<u32> = d.level_params[..lpc].iter().copied().collect();
        self.vlps(d.type_expr, &alw)?;
        if let Some(v) = d.value_expr {
            self.vlps(v, &alw)?;
        }
        let tk = self.ie(d.type_expr, 0)?;
        match d.kind {
            DK::Axiom => {
                let (den, anm) = (self.axc(), self.dp(d.name));
                let dig = self
                    .g
                    .compute_transitive_decl_digest_by_id(d.name)
                    .map_err(|e| kerr(den, e.message))?;
                self.esort(tk, 0)?;
                let pin = NOSTD_PINNED_PERMITTED_AXIOM_PINS
                    .iter()
                    .find(|&&(a, _)| a == anm);
                let vax = VerifiedPinnedAxiom::verify(
                    anm,
                    dig,
                    pin.is_some(),
                    pin.is_some_and(|&(_, h)| decode_hex32_strict(h).is_ok_and(|p| p == dig)),
                )
                .map_err(|e| {
                    kerr(
                        den,
                        if matches!(e, ExportDagParseCoreError::InvalidRecordEnvelope) {
                            "forbidden ax"
                        } else {
                            "forged ax"
                        },
                    )
                })?;
                self.rdd(
                    d,
                    Dcp::Axiom {
                        ax_name_bytes: vax.name().as_bytes(),
                        actual_digest: vax.digest(),
                        ty_is_sort: true,
                    },
                )
                .map_err(|e| match e {
                    DE::ForgedAxiomDigest | DE::ForbiddenAxiom => kerr(den, "bad ax"),
                    o => self.mdrv(o),
                })
            }
            DK::Thm | DK::Def | DK::Opaque => {
                let tl = self.esort(tk, 0)?;
                if d.kind == DK::Thm {
                    req_k!(self.lv.z(tl)?, E_TNP, "not Prop");
                }
                let vk = self.ie(d.value_expr.km(E_TY, "no val")?, 0)?;
                let vt = self.inf(vk, true, 0)?;
                let eq = self.deq(vt, tk, 0)?;
                let pay = match d.kind {
                    DK::Thm => Dcp::Thm {
                        ty_is_sort: true,
                        ty_sort_level: tl.0,
                        level_fuel: 256,
                        has_value_expr: true,
                        val_ty_def_eq_ty: eq,
                    },
                    DK::Opaque => Dcp::Opaque {
                        ty_is_sort: true,
                        has_value_expr: true,
                        val_ty_def_eq_ty: eq,
                    },
                    _ => Dcp::Def {
                        ty_is_sort: true,
                        has_value_expr: true,
                        val_ty_def_eq_ty: eq,
                    },
                };
                self.rdd(d, pay).map_err(|e| match e {
                    DE::TheoremNotProp => kerr(E_TNP, "not Prop"),
                    DE::TypeMismatch => kerr(E_TY, "val mismatch"),
                    o => self.mdrv(o),
                })
            }
            DK::Quot => {
                let DD::Quot { quot_kind: qk } = d.detail else {
                    return kfail(E_QUOT, "not Quot");
                };
                self.cquot(d, qk, tk)?;
                self.rd(
                    d,
                    Dcp::Quot {
                        quot_kind: match qk {
                            Qk::Type => DriverQuotKind::Type,
                            Qk::Ctor => DriverQuotKind::Ctor,
                            Qk::Lift => DriverQuotKind::Lift,
                            Qk::Ind => DriverQuotKind::Ind,
                        },
                        has_value_expr: d.value_expr.is_some(),
                        quot_eq_single_ctor_valid: true,
                        ty_is_sort: true,
                        quot_shape_valid: true,
                    },
                )
            }
            DK::Ind => self.cind(d, tk),
            DK::Ctor => self.cctor(d, tk),
            DK::Rec => self.crec(d, tk, &alw),
        }
    }
    fn check_decl_with_ctx(&mut self, decl: &ExportDecl, scope: &str) -> KRes<Vs> {
        self.cdecl(decl).map_err(|mut e| {
            e.message = format!(
                "in {scope} `{}` ({}): {}",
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
pub(super) fn push_decl_detail_edges(det: &DD, ds: &mut Vec<u32>, es: &mut Vec<u64>) {
    if let Some((_, all, cs, _)) = det.as_ind() {
        ds.extend(all.iter().chain(cs).copied());
    } else if let Some((ind, _, _, _)) = det.as_ctor() {
        ds.push(ind);
    } else if let Some((all, _, rs)) = det.as_rec() {
        ds.extend(all.iter().copied());
        for &ExportRecRule {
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
pub(super) fn collect_scc_block_deps<E: AstEnvView + ?Sized>(
    env: &E,
    rep: u32,
    rep_of: &Map<u32, u32>,
    bm: &Map<u32, Vec<u32>>,
    skip: impl Fn(u32) -> bool,
    has_l: impl Fn(u32) -> bool,
    all_ind: bool,
) -> KRes<Vec<u32>> {
    let ms = bm.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
    let im = |m: u32| {
        env.get_decl_view(m)
            .is_some_and(|d| matches!(d.kind, DK::Ind | DK::Ctor | DK::Rec))
    };
    let is_ind = !ms.is_empty()
        && if all_ind {
            ms.iter().all(|&m| im(m))
        } else {
            ms.iter().any(|&m| im(m))
        };
    let (mut raw, mut xd, mut xe) = (Set::new(), Vec::new(), Vec::new());
    for &m in &ms {
        let d = env.get_decl_view(m).km(E_UNK, "decl missing")?;
        xe.push(d.type_expr);
        xe.extend(d.value_expr);
        push_decl_detail_edges(&d.detail, &mut xd, &mut xe);
    }
    raw.extend(xd);
    for e in xe {
        collect_expr_deps_in_env(env, e, true, &mut raw).map_err(|err| kerr(E_UNK, err.message))?;
    }
    let (mut dr, mut seen) = (Vec::with_capacity(raw.len()), Set::new());
    for dep in raw {
        if skip(dep) {
            continue;
        }
        req_k!(has_l(dep), E_UNK, "undecl dep");
        let drep = *rep_of.get(&dep).unwrap_or(&dep);
        if drep == rep {
            req_k!(is_ind, E_CYC, "self-cyclic");
            continue;
        }
        if seen.insert(drep) {
            dr.push(drep);
        }
    }
    Ok(dr)
}
pub(super) fn run_topo_dfs<F: FnMut(u32) -> KRes<Vec<u32>>, D: Fn(u32) -> String>(
    roots: &[u32],
    rep_of: &Map<u32, u32>,
    bm: &Map<u32, Vec<u32>>,
    max_d: usize,
    mut cdeps: F,
    disp: D,
) -> KRes<Vec<Vec<u32>>> {
    let (mut st, mut out, mut tot) = (Map::new(), Vec::new(), 0usize);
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
                    VS::I => return kfail(E_CYC, format!("cyclic `{}`", disp(nr))),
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
                req_k!(tot <= max_d, E_DLIM, "decl limit");
                out.push(ms);
            }
        }
    }
    Ok(out)
}
pub(super) fn push_unique(v: &mut Vec<u32>, x: u32) {
    if !v.contains(&x) {
        v.push(x);
    }
}
pub(super) fn scc_kind_rank(k: Option<DK>) -> u8 {
    match k {
        Some(DK::Ind) => 0,
        Some(DK::Ctor) => 1,
        Some(DK::Rec) => 2,
        _ => 3,
    }
}
pub(super) fn map_driver_core_err(
    err: DriverCoreError,
    lim: &Kl,
    ax: &'static str,
    dm: bool,
) -> Ne {
    use DriverCoreError as E;
    let d = |c| if dm { c } else { E_TY };
    kerr(
        match err {
            E::DepthExceeded => E_DEPTH,
            E::FuelExhausted | E::InvalidLimits => E_FUEL,
            E::UniverseArityMismatch => E_UNIV,
            E::InvalidNatLit => E_NAT,
            E::UnboundBVar => E_BVAR,
            E::UnknownConst => E_UNK,
            E::NotAType => E_NTY,
            E::NotAFunction => E_NFN,
            E::TheoremNotProp => E_TNP,
            E::ForbiddenAxiom | E::ForgedAxiomDigest => ax,
            E::InvalidProj => E_PROJ,
            E::IllegalPropElim => E_PELIM,
            E::InvalidQuot => E_QUOT,
            E::InvalidInd => E_IND,
            E::UnpinnedNestedInductive => {
                if dm {
                    E_DELTA_UNPINNED_NESTED_INDUCTIVE
                } else {
                    E_IND
                }
            }
            E::UnpinnedLiteralType => {
                if dm {
                    E_NAT
                } else {
                    E_IND
                }
            }
            E::InvalidCtor | E::NonStrictlyPositive => E_CTOR,
            E::InvalidRec => E_REC,
            E::DuplicateLevelParam => E_ULP,
            E::ArenaCapacityExceeded => E_ALLOC,
            E::DeclLimitExceeded => E_DLIM,
            E::DeltaBaseHashMismatch | E::DeltaBaseCountMismatch => {
                d(E_DELTA_BASE_CLOSURE_MISMATCH)
            }
            E::DeltaDuplicateDecl => d(E_DELTA_DUPLICATE_DECL),
            E::DeltaShadowsBaseDecl => d(E_DELTA_SHADOWS_BASE_DECL),
            E::StatementBindingInvalid => d(E_NOSTD_OPTB_STMT_MISMATCH),
            E::DeltaDagCycle => d(E_CYC),
            E::TypeMismatch | E::InvalidDecl => E_TY,
        },
        format!("driver({err:?}, s={}, d={})", lim.max_steps, lim.max_depth),
    )
}
fn topo_multi(dag: &ExportDag, roots: &[u32], lim: &Kl) -> KRes<Vec<Vec<u32>>> {
    req_k!(!roots.is_empty(), E_UNK, "no roots");
    for &rn in roots {
        dag.get_decl(rn).km(E_UNK, "root absent")?;
    }
    let (mut rep, mut bm, mut ibp): (
        Map<u32, u32>,
        Map<u32, Vec<u32>>,
        Map<u32, (Vec<u32>, Vec<u32>)>,
    ) = (Map::new(), Map::new(), Map::new());
    for &nm in dag.decl_order() {
        let Some((_, all, cs, _)) = dag.get_decl(nm).and_then(|d| d.detail.as_ind()) else {
            continue;
        };
        let Some(&p) = all.first().filter(|_| {
            all.contains(&nm)
                && all.iter().all(|&s| {
                    dag.get_decl(s)
                        .and_then(|d| d.detail.as_ind())
                        .is_some_and(|(_, sa, _, _)| sa == all)
                })
        }) else {
            continue;
        };
        let (ball, ms) = ibp.entry(p).or_insert_with(|| (all.to_vec(), Vec::new()));
        req_k!(ball.as_slice() == all, E_IND, "SCC");
        for &a in all {
            push_unique(ms, a);
        }
        for &c in cs {
            if dag
                .get_decl(c)
                .and_then(|d| d.detail.as_ctor())
                .is_some_and(|(i, _, _, _)| i == nm)
            {
                push_unique(ms, c);
            }
        }
    }
    for &nm in dag.decl_order() {
        if let Some((all, _, _)) = dag.get_decl(nm).and_then(|d| d.detail.as_rec()) {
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
        ms.sort_by_key(|&m| scc_kind_rank(dag.get_decl(m).map(|d| d.kind)));
        for &m in &ms {
            let md = dag.get_decl(m).km(E_IND, "SCC")?;
            let ok = md
                .detail
                .as_ind()
                .is_some_and(|(_, a, _, _)| a == ball.as_slice())
                || md
                    .detail
                    .as_rec()
                    .is_some_and(|(a, _, _)| a == ball.as_slice())
                || md
                    .detail
                    .as_ctor()
                    .is_some_and(|(i, _, _, _)| ball.contains(&i));
            req_k!(ok && rep.insert(m, p).is_none(), E_IND, "SCC");
        }
        bm.insert(p, ms);
    }
    for &nm in dag.decl_order() {
        if !rep.contains_key(&nm) {
            rep.insert(nm, nm);
            bm.insert(nm, vec![nm]);
        }
    }
    run_topo_dfs(
        roots,
        &rep,
        &bm,
        lim.max_decls,
        |r| {
            collect_scc_block_deps(
                dag,
                r,
                &rep,
                &bm,
                |_| false,
                |d| dag.get_decl(d).is_some(),
                false,
            )
        },
        |id| dag.names().display(id),
    )
}
fn tally_dk(
    k: DK,
    dp: impl FnOnce() -> String,
    th: &mut usize,
    df: &mut usize,
    ax: &mut Set<String>,
) {
    match k {
        DK::Thm => *th += 1,
        DK::Def | DK::Opaque => *df += 1,
        DK::Axiom => {
            ax.insert(dp());
        }
        _ => {}
    }
}
fn ord_axs(ax: &Set<String>) -> Vec<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| ax.contains(a))
        .map(|&a| a.to_string())
        .collect()
}
pub(super) fn axioms_from_mask(m: u8) -> Vec<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| permitted_axiom_bit(a).is_some_and(|b| (m & b) != 0))
        .map(|&a| a.to_string())
        .collect()
}
pub fn check_export_dag_kernel(dag: &ExportDag, r: &str, l: &Kl) -> KRes<Nkr> {
    check_export_dag_kernel_with_mode(dag, r, l, Em::Standard)
}
pub fn check_export_dag_kernel_with_mode(dag: &ExportDag, r: &str, l: &Kl, m: Em) -> KRes<Nkr> {
    check_export_dag_kernel_with_observer(dag, r, l, m, &mut NoOpUnfoldObserver)
}
pub fn check_export_dag_kernel_with_observer<O: UnfoldObserver>(
    dag: &ExportDag,
    root: &str,
    l: &Kl,
    m: Em,
    o: &mut O,
) -> KRes<Nkr> {
    validate_limits(l)?;
    let rn = dag.names().lookup_dotted(root).km(E_UNK, "root absent")?;
    let topo = topo_multi(dag, &[rn], l)?;
    let mut ch = KernelChecker::from_parts(Kes::FullDag(dag), *l, m, o, None, 0);
    let (mut cd, mut ct, mut cdf, mut axs) = (0, 0, 0, Set::new());
    for &nm in topo.iter().flatten() {
        let d = dag.get_decl(nm).km(E_UNK, "decl missing")?;
        ch.check_decl_with_ctx(d, "decl")?;
        cd += 1;
        tally_dk(
            d.kind,
            || dag.names().display(nm),
            &mut ct,
            &mut cdf,
            &mut axs,
        );
    }
    Ok(Nkr {
        target_root: root.to_string(),
        checked_decls: cd,
        checked_theorems: ct,
        checked_defs: cdf,
        axioms_used: ord_axs(&axs),
        steps_used: ch.steps,
        expr_nodes_allocated: ch.exprs.len(),
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseCheckpointRoots<'a> {
    AllDeclsInDag,
    ReachableFrom(&'a [&'a str]),
}
pub struct BaseEnvCheckpoint {
    closure_blake3: B3,
    base_decl_names: Set<String>,
    verified_base_decl_ids: Set<u32>,
    sorted_base_decl_ids: Vec<u32>,
    base_permitted_axiom_mask: u8,
    base_axiom_masks: Map<u32, u8>,
    extra_base_names: Map<String, u32>,
    base_dag: ExportDag,
    levels: FLA,
    exprs: FEA,
    export_level_map: Map<u64, LId>,
    export_expr_map: Map<u64, EId>,
    closed_caches: Caches,
    nat_pin_ok: bool,
    string_pin_ok: bool,
    nat_op_pin_ok: [bool; 8],
    axioms_used: Vec<String>,
    checked_theorems: usize,
    checked_defs: usize,
    steps_used: u64,
}
impl_getters!(BaseEnvCheckpoint {
    copy closure_blake3: B3,
    copy checked_theorems: usize,
    copy checked_defs: usize,
    copy steps_used: u64,
    ref base_decl_names: Set<String>,
    ref axioms_used: [String],
});
impl Bcp {
    pub fn base_decl_count(&self) -> usize {
        self.base_decl_names.len()
    }
    pub fn expr_nodes_allocated(&self) -> usize {
        self.exprs.nodes.len()
    }
    fn lookup_name_by_display(&self, d: &str) -> Option<u32> {
        if d.is_empty() {
            Some(0)
        } else {
            self.base_dag
                .names()
                .lookup_dotted(d)
                .or_else(|| self.extra_base_names.get(d).copied())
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
        raw target_root: Option<String>,
        copy base_decl_count: usize,
        copy delta_checked_decls: usize,
        copy delta_checked_theorems: usize,
        copy delta_checked_defs: usize,
        ref axioms_used: Vec<String> => [String],
        raw target_axioms_used: Option<Vec<String>>,
        copy meaning_closure_blake3: Option<B3>,
        copy steps_used: u64,
        copy delta_expr_nodes_allocated: usize,
        copy total_expr_nodes_in_env: usize,
        copy delta_wire_bytes: usize,
    }
}
impl Bdr {
    pub fn target_axioms_used(&self) -> Option<&[String]> {
        self.target_axioms_used.as_deref()
    }
    pub fn target_root(&self) -> Option<&str> {
        self.target_root.as_deref()
    }
}
fn validate_limits(l: &Kl) -> KRes<()> {
    let Kl {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = *l;
    validate_driver_limits(DriverLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    })
    .km(E_FUEL, "bad limits")
}
fn no_dbit(v: u64, b: u64) -> KRes<()> {
    req_k!((v & b) == 0, E_ALLOC, "delta bit");
    Ok(())
}
fn permitted_axiom_bit(nm: &str) -> Option<u8> {
    match nm {
        "propext" => Some(AXIOM_BIT_PROPEXT),
        "Classical.choice" => Some(AXIOM_BIT_CLASSICAL_CHOICE),
        "Quot.sound" => Some(AXIOM_BIT_QUOT_SOUND),
        _ => None,
    }
}
pub fn checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: usize, l: &Kl) -> KRes<Bcp> {
    checkpoint_base_env_with_mode(n, r, m, l, Em::Standard)
}
pub fn checkpoint_base_env_with_mode(n: &[u8], r: Bcr<'_>, m: usize, l: &Kl, em: Em) -> KRes<Bcp> {
    checkpoint_base_dag_with_mode(
        ExportDag::parse_ndjson(n, m).map_err(|e| kerr(e.code, e.message))?,
        r,
        l,
        em,
    )
}
pub fn checkpoint_base_dag(d: ExportDag, r: Bcr<'_>, l: &Kl) -> KRes<Bcp> {
    checkpoint_base_dag_with_mode(d, r, l, Em::Standard)
}
pub fn checkpoint_base_dag_with_mode(bd: ExportDag, roots: Bcr<'_>, lim: &Kl, em: Em) -> KRes<Bcp> {
    validate_limits(lim)?;
    let rids: Vec<u32> = match roots {
        Bcr::AllDeclsInDag => {
            req_k!(!bd.decl_order().is_empty(), E_UNK, "empty DAG");
            bd.decl_order().to_vec()
        }
        Bcr::ReachableFrom(rs) => {
            req_k!(!rs.is_empty(), E_UNK, "no roots");
            rs.iter()
                .map(|&r| bd.names().lookup_dotted(r).km(E_UNK, "root absent"))
                .collect::<KRes<_>>()?
        }
    };
    let topo = topo_multi(&bd, &rids, lim)?;
    let (mut vids, mut bnames, mut extra, mut axs, mut cth, mut cdf) =
        (Set::new(), Set::new(), Map::new(), Set::new(), 0, 0);
    let (lvls, exps, lmap, emap, cc, np, sp, ops, steps) = {
        let mut ch =
            KernelChecker::from_parts(Kes::FullDag(&bd), *lim, em, NoOpUnfoldObserver, None, 0);
        for &nm in topo.iter().flatten() {
            let d = bd.get_decl(nm).km(E_UNK, "base missing")?;
            no_dbit(d.type_expr, DELTA_ID_BIT)?;
            if let Some(v) = d.value_expr {
                no_dbit(v, DELTA_ID_BIT)?;
            }
            ch.check_decl_with_ctx(d, "base decl")?;
            vids.insert(nm);
            for &id in core::iter::once(&nm).chain(&d.level_params) {
                no_dbit(id as u64, DELTA_NAME_BIT as u64)?;
                let s = bd.names().display(id);
                if bd.names().lookup_dotted(&s).is_none() {
                    extra.insert(s, id);
                }
            }
            let dp = bd.names().display(nm);
            tally_dk(d.kind, || dp.clone(), &mut cth, &mut cdf, &mut axs);
            bnames.insert(dp);
        }
        for &eid in ch.lm.keys().chain(ch.emp.keys()) {
            no_dbit(eid, DELTA_ID_BIT)?;
        }
        let (np, sp) = (
            ch.ns[0].is_some_and(|n| vids.contains(&n)) && ch.pbi(false),
            ch.ns[3].is_some_and(|s| vids.contains(&s)) && ch.pbi(true),
        );
        let mut ops = [false; 8];
        if np {
            for (i, &(nm, _)) in NAT_OPS.iter().enumerate() {
                ops[i] = bd
                    .names()
                    .lookup_dotted(nm)
                    .is_some_and(|id| vids.contains(&id))
                    && ch.pno(i);
            }
        }
        (
            ch.lv.frz(),
            ch.exprs.frz(),
            ch.lm,
            ch.emp,
            ch.cc,
            np,
            sp,
            ops,
            ch.steps,
        )
    };
    let cb3 = compute_base_closure_blake3(&bd, &bnames).map_err(|e| kerr(e.code, e.message))?;
    let aused = ord_axs(&axs);
    let bmask = aused
        .iter()
        .fold(0u8, |m, a| m | permitted_axiom_bit(a).unwrap_or(0));
    let sids = vids.iter().copied().collect();
    let bam = base_ax_masks(&bd, &topo, &vids)?;
    Ok(Bcp {
        closure_blake3: cb3,
        base_decl_names: bnames,
        verified_base_decl_ids: vids,
        sorted_base_decl_ids: sids,
        base_permitted_axiom_mask: bmask,
        base_axiom_masks: bam,
        extra_base_names: extra,
        base_dag: bd,
        levels: lvls,
        exprs: exps,
        export_level_map: lmap,
        export_expr_map: emap,
        closed_caches: cc,
        nat_pin_ok: np,
        string_pin_ok: sp,
        nat_op_pin_ok: ops,
        axioms_used: aused,
        checked_theorems: cth,
        checked_defs: cdf,
        steps_used: steps,
    })
}
fn base_ax_masks(dag: &ExportDag, topo: &[Vec<u32>], ver: &Set<u32>) -> KRes<Map<u32, u8>> {
    let (mut ms, mut dc): (Map<u32, u8>, Map<u32, Vec<u32>>) = (Map::new(), Map::new());
    for blk in topo {
        for &d in blk {
            let decl = dag.get_decl(d).km(E_UNK, "base missing")?;
            let mut raw = Set::new();
            for eid in core::iter::once(decl.type_expr).chain(decl.value_expr) {
                collect_expr_deps_in_env(dag, eid, false, &mut raw)
                    .map_err(|e| kerr(E_UNK, e.message))?;
            }
            let deps: Vec<u32> = raw
                .into_iter()
                .filter(|x| *x != d && ver.contains(x))
                .collect();
            let sm = if decl.kind == DK::Axiom {
                permitted_axiom_bit(&dag.names().display(d)).km(E_FAX, "bad ax")?
            } else {
                0
            };
            let init = deps
                .iter()
                .fold(sm, |m, x| m | ms.get(x).copied().unwrap_or(0));
            ms.insert(d, init);
            dc.insert(d, deps);
        }
        if blk.len() <= 1 {
            continue;
        }
        while blk.iter().fold(false, |ch, &d| {
            let m = dc
                .get(&d)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .fold(ms.get(&d).copied().unwrap_or(0), |a, x| {
                    a | ms.get(x).copied().unwrap_or(0)
                });
            if ms.get(&d) != Some(&m) {
                ms.insert(d, m);
                true
            } else {
                ch
            }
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
            $(pub fn $m$(<$g: $b>)?(&self, $($a: $t),*) -> KRes<$r> {
                $f($($p,)* self.eval_mode() $(, $q)*)
            })+
        }
    };
}
fwd_k!(
    checkpoint_base_env(n: &[u8], r: Bcr<'_>, m: usize, l: &Kl) -> Bcp
        => checkpoint_base_env_with_mode(n, r, m, l ; );
    checkpoint_base_dag(d: ExportDag, r: Bcr<'_>, l: &Kl) -> Bcp
        => checkpoint_base_dag_with_mode(d, r, l ; );
    verify_binary_delta_export(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr
        => verify_binary_delta_export_with_mode(b, d, p ; );
    verify_binary_delta_export_with_observer<O: UnfoldObserver>(
        b: &Bcp, d: &[u8], p: &Dvp, o: &mut O
    ) -> Bdr
        => verify_binary_delta_export_with_observer(b, d, p ; o);
    verify_binary_delta_export_with_code_binding(
        b: &Bcp, d: &[u8], p: &Dvp, bd: &DeltaCodeBinding, c: &[u8]
    ) -> Bdr
        => verify_binary_delta_export_with_code_binding(b, d, p ; bd, c);
    verify_delta_against_base_checkpoint(b: &Bcp, d: &[u8], p: &Dvp) -> Bdr
        => verify_binary_delta_export_with_mode(b, d, p ; );
);
