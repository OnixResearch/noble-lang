#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).
use crate::{
    binary_delta_export::{
        compute_base_closure_blake3, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL,
        E_DELTA_FORBIDDEN_AXIOM, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE,
        MAX_DELTA_WIRE_BYTES,
    },
    option_b_dag::*,
    recipe::{define_coded_error, impl_getters},
};
use alloc::{
    collections::{BTreeMap as Map, BTreeSet as Set},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use noble_pcc_elf_core::{
    dag_scc_core::{is_valid_struct_proj_target, validate_quot_eq_single_ctor},
    lean_kernel_arena_core::*,
    lean_kernel_ind_core::{driver::*, *},
    lean_kernel_level_core::{
        is_definitely_nonzero as verus_level_is_definitely_nonzero, level_leq as verus_level_leq, *,
    },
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

type KRes<T> = Result<T, NoStdKernelError>;
type IndB = (u32, EId, EId);
type Caches = [Map<EId, EId>; 3];

#[inline]
const fn memo_idx(k: MemoCacheKind) -> usize {
    match k {
        MemoCacheKind::ClosedWhnf => 0,
        MemoCacheKind::CheckedType => 1,
        MemoCacheKind::InferredType => 2,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelCheckLimits {
    pub max_steps: u64,
    pub max_depth: usize,
    pub max_expr_nodes: usize,
    pub max_decls: usize,
}

impl KernelCheckLimits {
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

impl KernelEvalMode {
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaUnfoldEvent {
    pub decl_name: String,
    pub context: DeltaUnfoldContext,
}

pub trait UnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext);
}

impl<O: UnfoldObserver> UnfoldObserver for &mut O {
    const IS_NOOP: bool = O::IS_NOOP;
    #[inline]
    fn on_delta_unfold(&mut self, d: &str, c: DeltaUnfoldContext) {
        (**self).on_delta_unfold(d, c);
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoOpUnfoldObserver;

impl UnfoldObserver for NoOpUnfoldObserver {
    const IS_NOOP: bool = true;
    #[inline(always)]
    fn on_delta_unfold(&mut self, _: &str, _: DeltaUnfoldContext) {}
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordingUnfoldObserver {
    events: Vec<DeltaUnfoldEvent>,
    max_events: usize,
    total_unfolds: u64,
    dropped_events: u64,
}

impl_getters!(RecordingUnfoldObserver {
    copy max_events: usize,
    copy total_unfolds: u64,
    copy dropped_events: u64,
    ref events: [DeltaUnfoldEvent],
});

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
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext) {
        self.total_unfolds = self.total_unfolds.saturating_add(1);
        if self.events.len() < self.max_events {
            self.events.push(DeltaUnfoldEvent {
                decl_name: decl_name.to_string(),
                context,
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
    ctx: DeltaUnfoldContext,
    is_def: bool,
    has_val: bool,
    lps: usize,
    us: usize,
) -> Result<bool, WhnfCoreError> {
    let should = guard_delta_unfold(is_def, has_val, lps, us)?;
    if should && !O::IS_NOOP {
        o.on_delta_unfold(dn, ctx);
    }
    Ok(should)
}

define_coded_error!(NoStdKernelError);

#[inline]
pub(super) fn kerr(code: &'static str, msg: impl Into<String>) -> NoStdKernelError {
    NoStdKernelError::new(code, msg)
}

#[inline]
fn kfail<T>(code: &'static str, msg: impl Into<String>) -> KRes<T> {
    Err(kerr(code, msg))
}

trait KErrExt<T>: Sized {
    fn into_opt(self) -> Option<T>;
    #[inline]
    fn kmap(self, code: &'static str, msg: &str) -> KRes<T> {
        self.into_opt().ok_or_else(|| kerr(code, msg))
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
fn to_usize(v: u64, code: &'static str) -> KRes<usize> {
    usize::try_from(v).kmap(code, "u64 ovf")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdKernelReport {
    target_root: String,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    axioms_used: Vec<String>,
    steps_used: u64,
    expr_nodes_allocated: usize,
}

impl_getters!(NoStdKernelReport {
    copy checked_decls: usize,
    copy checked_theorems: usize,
    copy checked_defs: usize,
    copy steps_used: u64,
    copy expr_nodes_allocated: usize,
    ref target_root: str,
    ref axioms_used: [String],
});

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct LId(u32);

mod cic_witnesses {
    use super::{
        check_ind_is_rec_and_siblings_exact, check_pi_sort_predicativity_sound,
        check_prop_large_elim_sound, check_rec_k_flag_exact, check_sort_no_girard_self_typing,
        IndCoreError, LId, LeanKernelLevelError,
    };
    macro_rules! cic_witness {
        ($n:ident, $f:ident: $ft:ty, $e:ty, ($($a:ident: $at:ty),*), $c:expr, $v:expr) => {
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub(super) struct $n {
                $f: $ft,
            }
            impl $n {
                pub(super) const fn verify($($a: $at),*) -> Result<Self, $e> {
                    match $c {
                        Ok(()) => Ok(Self { $f: $v }),
                        Err(e) => Err(e),
                    }
                }
                pub(super) const fn $f(self) -> $ft {
                    self.$f
                }
            }
        };
    }
    cic_witness!(
        VerifiedRecKFlag, k_flag: bool, IndCoreError,
        (ip: bool, bic: usize, cc: usize, scz: bool, dk: bool),
        check_rec_k_flag_exact(ip, bic, cc, scz, dk), dk
    );
    cic_witness!(
        VerifiedIndRecMetadata, is_rec: bool, IndCoreError,
        (dir: bool, sm: bool, nest: bool, hrc: bool),
        check_ind_is_rec_and_siblings_exact(dir, sm, nest, hrc), dir
    );
    cic_witness!(
        VerifiedLargeElimProof, elim_into_prop: bool, IndCoreError,
        (ip: bool, eip: bool, bic: usize, cc: usize, cfa: bool),
        check_prop_large_elim_sound(ip, eip, bic, cc, cfa), eip
    );
    cic_witness!(
        VerifiedPiSortTyping, sort_level: LId, LeanKernelLevelError,
        (dp: bool, cp: bool, rp: bool, rm: bool, sl: LId),
        check_pi_sort_predicativity_sound(dp, cp, rp, rm), sl
    );
    cic_witness!(
        VerifiedSortTyping, type_level: LId, LeanKernelLevelError,
        (sl: LId, tl: LId),
        check_sort_no_girard_self_typing(sl.0, tl.0), tl
    );
}
use cic_witnesses::{
    VerifiedIndRecMetadata, VerifiedLargeElimProof, VerifiedPiSortTyping, VerifiedRecKFlag,
    VerifiedSortTyping,
};

fn map_level_err(err: LeanKernelLevelError) -> NoStdKernelError {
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

fn layered_slot<'a, T>(base: Option<&'a [T]>, delta: &'a [T], id: u32) -> &'a T {
    let bl = base.map_or(0, <[T]>::len);
    match check_checkpoint_and_expr_bounds(bl, delta.len(), id)
        .and_then(|t| resolve_layered_expr_slot(id, bl, t.saturating_sub(bl)))
    {
        Ok(ArenaSlotLocation::Base(i)) => base.map_or_else(|| &delta[i], |b| &b[i]),
        Ok(ArenaSlotLocation::Delta(i)) => &delta[i],
        Err(_) => &delta[id as usize],
    }
}

struct FrozenLevelArena {
    nodes: Vec<LevelNode>,
    intern: Map<LevelNode, LId>,
}

struct KLevelArena<'base> {
    base: Option<&'base FrozenLevelArena>,
    nodes: Vec<LevelNode>,
    intern: Map<LevelNode, LId>,
    max_nodes: usize,
}

impl<'base> KLevelArena<'base> {
    fn new(base: Option<&'base FrozenLevelArena>, max_nodes: usize) -> Self {
        match base {
            Some(_) => Self {
                base,
                nodes: Vec::with_capacity(32),
                intern: Map::new(),
                max_nodes,
            },
            None => {
                let z = level_node_zero();
                Self {
                    base: None,
                    nodes: vec![z],
                    intern: Map::from([(z, LId(0))]),
                    max_nodes,
                }
            }
        }
    }
    fn freeze(self) -> FrozenLevelArena {
        FrozenLevelArena {
            nodes: self.nodes,
            intern: self.intern,
        }
    }
    fn base_slice(&self) -> &[LevelNode] {
        self.base.map_or(&[], |b| b.nodes.as_slice())
    }
    fn get(&self, id: LId) -> LevelNode {
        *layered_slot(self.base.map(|b| b.nodes.as_slice()), &self.nodes, id.0)
    }
    fn alloc(&mut self, node: LevelNode) -> KRes<LId> {
        if let Some(&id) = self
            .base
            .and_then(|b| b.intern.get(&node))
            .or_else(|| self.intern.get(&node))
        {
            return Ok(id);
        }
        let id =
            check_arena_alloc_capacity(self.base_slice().len(), self.nodes.len(), self.max_nodes)
                .kmap(E_ALLOC, "lvl cap")?;
        self.nodes.push(node);
        self.intern.insert(node, LId(id));
        Ok(LId(id))
    }
    fn succ(&mut self, a: LId) -> KRes<LId> {
        self.alloc(level_node_succ(a.0))
    }
    fn param(&mut self, p: u32) -> KRes<LId> {
        self.alloc(level_node_param(p))
    }
    fn add_off(&mut self, mut b: LId, off: u32) -> KRes<LId> {
        for _ in 0..off {
            b = self.succ(b)?;
        }
        Ok(b)
    }
    fn is_nz(&self, id: LId, d: usize) -> bool {
        verus_level_is_definitely_nonzero(
            self.base_slice(),
            &self.nodes,
            id.0,
            65usize.saturating_sub(d) as u32,
        )
        .unwrap_or(false)
    }
    fn mk_max(&mut self, a: LId, b: LId) -> KRes<LId> {
        match classify_max_rule(self.base_slice(), &self.nodes, a.0, b.0, 256)
            .map_err(map_level_err)?
        {
            MaxReduction::First => Ok(a),
            MaxReduction::Second => Ok(b),
            MaxReduction::KeepMax => self.alloc(level_node_max(a.0, b.0)),
            MaxReduction::ShiftCommon {
                base_a,
                rem_a,
                base_b,
                rem_b,
                common,
            } => {
                let (ar, br) = (
                    self.add_off(LId(base_a), rem_a)?,
                    self.add_off(LId(base_b), rem_b)?,
                );
                let m = self.mk_max(ar, br)?;
                self.add_off(m, common)
            }
        }
    }
    fn mk_imax(&mut self, a: LId, b: LId) -> KRes<LId> {
        match classify_imax_rule(self.base_slice(), &self.nodes, a.0, b.0, 256)
            .map_err(map_level_err)?
        {
            IMaxReduction::Zero => Ok(LId(0)),
            IMaxReduction::Second => Ok(b),
            IMaxReduction::MaxOfBoth => self.mk_max(a, b),
            IMaxReduction::KeepIMax => self.alloc(level_node_imax(a.0, b.0)),
        }
    }
    fn find_imax_param(&self, id: LId, d: usize) -> Option<u32> {
        use LevelNodeKind as K;
        if d > 64 {
            return None;
        }
        let LevelNode { kind, a, b } = self.get(id);
        match kind {
            K::Zero | K::Param => None,
            K::Succ => self.find_imax_param(LId(a), d + 1),
            K::Max => self
                .find_imax_param(LId(a), d + 1)
                .or_else(|| self.find_imax_param(LId(b), d + 1)),
            K::IMax => match self.get(LId(b)) {
                LevelNode {
                    kind: K::Param,
                    a: p,
                    b: _,
                } => Some(p),
                _ => self
                    .find_imax_param(LId(b), d + 1)
                    .or_else(|| self.find_imax_param(LId(a), d + 1)),
            },
        }
    }
    fn is_leq(&mut self, a: LId, b: LId, bal: i64, d: usize) -> KRes<bool> {
        req_k!(d <= 96, E_DEPTH, "lvl cmp");
        if a == b && bal >= 0 {
            return Ok(true);
        }
        if let Some(p) = self
            .find_imax_param(a, 0)
            .or_else(|| self.find_imax_param(b, 0))
        {
            let (a0, b0) = (
                self.inst(a, &[p], &[LId(0)], 0)?,
                self.inst(b, &[p], &[LId(0)], 0)?,
            );
            if !self.is_leq(a0, b0, bal, d + 1)? {
                return Ok(false);
            }
            let pn = self.param(p)?;
            let sp = self.succ(pn)?;
            let (a1, b1) = (self.inst(a, &[p], &[sp], 0)?, self.inst(b, &[p], &[sp], 0)?);
            return self.is_leq(a1, b1, bal, d + 1);
        }
        verus_level_leq(
            self.base_slice(),
            &self.nodes,
            a.0,
            b.0,
            bal,
            97usize.saturating_sub(d) as u32,
        )
        .map_err(map_level_err)
    }
    fn is_eq(&mut self, a: LId, b: LId) -> KRes<bool> {
        Ok(a == b || (self.is_leq(a, b, 0, 0)? && self.is_leq(b, a, 0, 0)?))
    }
    fn is_zero(&mut self, a: LId) -> KRes<bool> {
        if self.find_imax_param(a, 0).is_none() {
            is_strict_prop_sort(self.base_slice(), &self.nodes, a.0, 97).map_err(map_level_err)
        } else {
            self.is_eq(a, LId(0))
        }
    }
    fn inst(&mut self, id: LId, params: &[u32], args: &[LId], d: usize) -> KRes<LId> {
        use LevelNodeKind as K;
        req_k!(params.len() == args.len(), E_UNIV, "lvl arity");
        if params.is_empty() {
            return Ok(id);
        }
        req_k!(d <= 128, E_DEPTH, "lvl depth");
        let LevelNode { kind, a, b } = self.get(id);
        match kind {
            K::Zero => Ok(id),
            K::Param => Ok(params.iter().position(|&p| p == a).map_or(id, |i| args[i])),
            K::Succ => {
                let na = self.inst(LId(a), params, args, d + 1)?;
                self.succ(na)
            }
            K::Max | K::IMax => {
                let (na, nb) = (
                    self.inst(LId(a), params, args, d + 1)?,
                    self.inst(LId(b), params, args, d + 1)?,
                );
                if matches!(kind, K::Max) {
                    self.mk_max(na, nb)
                } else {
                    self.mk_imax(na, nb)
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
const fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
const fn mix(s: u64, v: u64) -> u64 {
    splitmix64(s ^ splitmix64(v))
}

fn mix_u32s(seed: u64, vals: &[u32]) -> u64 {
    vals.iter().fold(seed, |h, &v| mix(h, u64::from(v)))
}

fn hash_str(seed: u64, s: &str) -> u64 {
    splitmix64(
        s.as_bytes()
            .iter()
            .fold(mix(seed, s.len() as u64), |h, &b| {
                h.wrapping_mul(0x1000_0000_01b3) ^ u64::from(b)
            }),
    )
}

fn hash_ke(e: &KE) -> u64 {
    match e {
        KE::BVar(i) => mix(0x101, u64::from(*i)),
        KE::FVar(i) => mix(0x202, u64::from(*i)),
        KE::Sort(l) => mix(0x303, u64::from(l.0)),
        KE::Const(n, us) => us
            .iter()
            .fold(mix(mix(0x404, u64::from(*n)), us.len() as u64), |h, u| {
                mix(h, u64::from(u.0))
            }),
        KE::App(f, a) => mix_u32s(0x505, &[f.0, a.0]),
        KE::Lam(t, b) => mix_u32s(0x606, &[t.0, b.0]),
        KE::Pi(t, b) => mix_u32s(0x707, &[t.0, b.0]),
        KE::Let(t, v, b) => mix_u32s(0x808, &[t.0, v.0, b.0]),
        KE::Nat(s) => hash_str(0x909, s),
        KE::Str(s) => hash_str(0xa0a, s),
        KE::Proj(tn, idx, s) => mix(mix(mix(0xb0b, u64::from(*tn)), *idx), u64::from(s.0)),
    }
}

#[inline]
fn chk_sentinel(idx: usize) -> KRes<u32> {
    req_k!(idx < (HASHCONS_EMPTY_SLOT as usize), E_ALLOC, "sentinel");
    Ok(idx as u32)
}

struct KExprHashIndex {
    slots: Vec<u32>,
    max_probes: usize,
}

impl KExprHashIndex {
    fn new(cap: usize) -> Self {
        let len = if cap == 0 {
            0
        } else {
            cap.max(HASHCONS_MIN_TABLE_CAP)
                .checked_next_power_of_two()
                .unwrap_or(HASHCONS_MIN_TABLE_CAP)
        };
        Self {
            slots: vec![HASHCONS_EMPTY_SLOT; len],
            max_probes: HASHCONS_MAX_PROBES,
        }
    }
    fn probe(
        slots: &[u32],
        max_probes: usize,
        hash: u64,
        mut on_occ: impl FnMut(u32) -> KRes<Option<EId>>,
    ) -> KRes<(usize, Option<EId>)> {
        let (len, mut slot) = (
            slots.len(),
            open_addr_initial_slot(hash, slots.len()).kmap(E_ALLOC, "hash0")?,
        );
        for _ in 0..max_probes.min(len) {
            let e = slots[slot];
            if e == HASHCONS_EMPTY_SLOT {
                return Ok((slot, None));
            }
            if let Some(hit) = on_occ(e)? {
                return Ok((slot, Some(hit)));
            }
            slot = open_addr_advance_slot(slot, len).kmap(E_ALLOC, "slot")?;
        }
        kfail(E_ALLOC, "probe cap")
    }
    fn lookup(&self, nodes: &[KExprNode], bl: usize, expr: &KE, hash: u64) -> KRes<Option<EId>> {
        if self.slots.is_empty() {
            return Ok(None);
        }
        Ok(Self::probe(&self.slots, self.max_probes, hash, |entry| {
            let li = entry as usize;
            req_k!(li < nodes.len(), E_ALLOC, "hash OOB");
            if nodes[li].expr == *expr {
                let gid = bl.checked_add(li).kmap(E_ALLOC, "gid")?;
                return Ok(Some(EId(chk_sentinel(gid)?)));
            }
            Ok(None)
        })?
        .1)
    }
    fn reserve(&mut self, nodes: &[KExprNode], hash: u64, max_nodes: usize) -> KRes<usize> {
        if open_addr_should_grow(nodes.len(), self.slots.len()) {
            let max_cap = max_nodes
                .saturating_mul(2)
                .max(HASHCONS_MIN_TABLE_CAP)
                .checked_next_power_of_two()
                .kmap(E_ALLOC, "hcap")?;
            let next_cap = if self.slots.is_empty() {
                HASHCONS_MIN_TABLE_CAP.min(max_cap)
            } else {
                self.slots
                    .len()
                    .checked_mul(2)
                    .kmap(E_ALLOC, "hgrow")?
                    .min(max_cap)
            };
            req_k!(
                next_cap > self.slots.len() && nodes.len() < next_cap,
                E_ALLOC,
                "hcap"
            );
            let mut ns = vec![HASHCONS_EMPTY_SLOT; next_cap];
            for (idx, n) in nodes.iter().enumerate() {
                let v = chk_sentinel(idx)?;
                let s = Self::probe(&ns, self.max_probes, hash_ke(&n.expr), |_| Ok(None))?.0;
                ns[s] = v;
            }
            self.slots = ns;
        }
        Ok(Self::probe(&self.slots, self.max_probes, hash, |_| Ok(None))?.0)
    }
}

struct KExprNode {
    expr: KE,
    loose_bvar_range: u32,
    has_fvar: bool,
}

struct FrozenExprArena {
    nodes: Vec<KExprNode>,
    intern: KExprHashIndex,
}

struct KExprArena<'base> {
    base: Option<&'base FrozenExprArena>,
    nodes: Vec<KExprNode>,
    intern: KExprHashIndex,
    max_nodes: usize,
}

impl<'base> KExprArena<'base> {
    fn new(base: Option<&'base FrozenExprArena>, max_nodes: usize) -> Self {
        Self {
            base,
            nodes: Vec::with_capacity(if base.is_some() { 128 } else { 256 }),
            intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP),
            max_nodes,
        }
    }
    fn freeze(self) -> FrozenExprArena {
        FrozenExprArena {
            nodes: self.nodes,
            intern: self.intern,
        }
    }
    fn base_len(&self) -> usize {
        self.base.map_or(0, |b| b.nodes.len())
    }
    fn len(&self) -> usize {
        let bl = self.base_len();
        check_checkpoint_base_le_total(bl, self.nodes.len())
            .unwrap_or_else(|_| bl.saturating_add(self.nodes.len()))
    }
    fn node(&self, id: EId) -> &KExprNode {
        layered_slot(self.base.map(|b| b.nodes.as_slice()), &self.nodes, id.0)
    }
    fn meta(&self, id: EId) -> ExprMeta {
        let n = self.node(id);
        ExprMeta {
            loose_bvar_range: n.loose_bvar_range,
            has_fvar: n.has_fvar,
        }
    }
    fn get(&self, id: EId) -> &KE {
        &self.node(id).expr
    }
    fn alloc(&mut self, expr: KE) -> KRes<EId> {
        use ExprNodeKind as NK;
        let hash = hash_ke(&expr);
        if let Some(b) = self.base {
            if let Some(ex) = b.intern.lookup(&b.nodes, 0, &expr, hash)? {
                return Ok(ex);
            }
        }
        let (bl, max) = (self.base_len(), self.max_nodes);
        if let Some(ex) = self.intern.lookup(&self.nodes, bl, &expr, hash)? {
            return Ok(ex);
        }
        let id = check_arena_alloc_capacity(bl, self.nodes.len(), max).kmap(E_ALLOC, "expr cap")?;
        let li = chk_sentinel(self.nodes.len())?;
        req_k!(id != HASHCONS_EMPTY_SLOT, E_ALLOC, "sentinel");
        let z = ExprMeta {
            loose_bvar_range: 0,
            has_fvar: false,
        };
        let (k, bv, c1, c2, c3) = match &expr {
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
            loose_bvar_range,
            has_fvar,
        } = compute_expr_meta(k, bv, c1, c2, c3).kmap(E_ALLOC, "meta ovf")?;
        let slot = self.intern.reserve(&self.nodes, hash, max)?;
        self.nodes.push(KExprNode {
            expr,
            loose_bvar_range,
            has_fvar,
        });
        self.intern.slots[slot] = li;
        Ok(EId(id))
    }
    fn bind(&mut self, is_lam: bool, t: EId, b: EId) -> KRes<EId> {
        self.alloc(if is_lam { KE::Lam(t, b) } else { KE::Pi(t, b) })
    }
    fn apps(&mut self, mut f: EId, args: &[EId]) -> KRes<EId> {
        for &a in args {
            f = self.alloc(KE::App(f, a))?;
        }
        Ok(f)
    }
    fn decompose_app(&self, mut e: EId) -> (EId, Vec<EId>) {
        let mut args = Vec::new();
        while let KE::App(f, a) = *self.get(e) {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }
}

#[derive(Clone, Copy)]
struct LocalDecl {
    id: u32,
    ty: EId,
    val: Option<EId>,
}

#[inline]
fn is_canon_nat(s: &str) -> bool {
    is_canonical_decimal_nat_bytes(s.as_bytes())
}

const DELTA_NAME_BIT: u32 = 1u32 << 31;
const DELTA_ID_BIT: u64 = 1u64 << 63;

fn dec_decimal_str(s: &str) -> Option<String> {
    if !is_canon_nat(s) || s == "0" {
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

fn split_delta_segs(s: &str) -> Vec<(u8, &str, u64)> {
    if s.is_empty() {
        Vec::new()
    } else {
        s.split('.')
            .map(|seg| {
                seg.strip_prefix('#')
                    .filter(|n| is_canon_nat(n))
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
        checkpoint: &'a BaseEnvCheckpoint,
        overlay: &'a DeltaEnvOverlay,
    },
}

impl<'a> KernelEnvSource<'a> {
    #[inline]
    fn delta(self) -> Option<(&'a BaseEnvCheckpoint, &'a DeltaEnvOverlay)> {
        match self {
            Self::FullDag(_) => None,
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => Some((checkpoint, overlay)),
        }
    }
    fn base_dag(self) -> &'a ExportDag {
        match self {
            Self::FullDag(d) => d,
            Self::DeltaOverlay {
                checkpoint,
                overlay: _,
            } => &checkpoint.base_dag,
        }
    }
    fn delta_name(self, n: u32) -> Option<&'a str> {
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
            self.base_dag().get_expr(id)
        }
    }
    fn get_decl(self, n: u32) -> Option<&'a ExportDecl> {
        match self.delta() {
            None => self.base_dag().get_decl(n),
            Some((cp, ov)) => ov.decls.get(&n).or_else(|| {
                cp.verified_base_decl_ids
                    .contains(&n)
                    .then(|| cp.base_dag.get_decl(n))
                    .flatten()
            }),
        }
    }
    fn is_base_only(self, n: u32) -> bool {
        self.delta().is_none_or(|(cp, ov)| {
            !ov.decls.contains_key(&n) && cp.verified_base_decl_ids.contains(&n)
        })
    }
    fn is_pinned_lean435_nested_decl(self, n: u32) -> bool {
        self.is_base_only(n) && self.base_dag().is_pinned_lean435_nested_decl(n)
    }
    fn collect_expr_const_deps(self, root_id: u64, deps: &mut Set<u32>) -> KRes<()> {
        collect_expr_deps_in_env(&self, root_id, false, deps).map_err(|e| kerr(E_UNK, e.message))
    }
    fn compute_transitive_decl_digest_by_id(self, id: u32) -> KRes<[u8; 32]> {
        if self.is_base_only(id) {
            let bd = self.base_dag();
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
    fn compute_transitive_decl_digest(self, name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let id = self.lookup_dotted_view(name).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("absent `{name}`"),
            )
        })?;
        self.compute_transitive_decl_digest_by_id(id)
            .map_err(|e| OptionBNoStdError::new(e.code, e.message))
    }
}

impl AstEnvView for KernelEnvSource<'_> {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> {
        if let Some((_, ov)) = self.delta().filter(|_| (id & DELTA_ID_BIT) != 0) {
            ov.levels
                .get(usize::try_from(id & !DELTA_ID_BIT).ok()?)
                .copied()
        } else {
            self.base_dag().get_level(id)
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
            None => self.base_dag().inductive_siblings(n),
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
        self.delta_name(n).map_or_else(
            || self.base_dag().names().matches_dotted_str(n, e),
            |s| s == e,
        )
    }
    fn lookup_dotted_view(&self, d: &str) -> Option<u32> {
        match self.delta() {
            None => self.base_dag().names().lookup_dotted(d),
            Some((cp, ov)) => cp
                .lookup_name_by_display(d)
                .or_else(|| ov.delta_name_by_display.get(d).copied()),
        }
    }
    fn display_name_view(&self, n: u32) -> String {
        self.delta_name(n)
            .map_or_else(|| self.base_dag().names().display(n), ToString::to_string)
    }
    fn hash_name_view(&self, n: u32, h: &mut blake3::Hasher) {
        if let Some(disp) = self.delta_name(n) {
            let segs = split_delta_segs(disp);
            h.update(&(segs.len() as u64).to_le_bytes());
            for (k, s, v) in segs {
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
        self.base_dag().names().hash_into(n, h);
    }
    fn cmp_names_view(&self, a: u32, b: u32) -> core::cmp::Ordering {
        if a == b {
            return core::cmp::Ordering::Equal;
        }
        if self.delta().is_none() || ((a | b) & DELTA_NAME_BIT) == 0 {
            return self.base_dag().names().cmp_names(a, b);
        }
        let (da, db) = (self.display_name_view(a), self.display_name_view(b));
        let (sa, sb) = (split_delta_segs(&da), split_delta_segs(&db));
        for (&(ka, xa, na), &(kb, xb, nb)) in sa.iter().zip(&sb) {
            let o = cmp_name_seg(ka, xa, na, kb, xb, nb);
            if o != core::cmp::Ordering::Equal {
                return o;
            }
        }
        sa.len().cmp(&sb.len())
    }
    fn cached_expr_digest_view(&self, id: u64) -> Option<[u8; 32]> {
        (self.delta().is_none() || (id & DELTA_ID_BIT) == 0)
            .then(|| self.base_dag().expr_merkle_digest(id).ok())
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
    dag: KernelEnvSource<'a>,
    limits: KernelCheckLimits,
    eval_mode: KernelEvalMode,
    observer: O,
    steps: u64,
    levels: KLevelArena<'a>,
    exprs: KExprArena<'a>,
    base_lmap: Option<&'a Map<u64, LId>>,
    base_emap: Option<&'a Map<u64, EId>>,
    lmap: Map<u64, LId>,
    emap: Map<u64, EId>,
    lctx: Vec<LocalDecl>,
    next_fvar: u32,
    base_caches: Option<&'a Caches>,
    closed_caches: Caches,
    decl_caches: Caches,
    deq_cache: Set<(EId, EId)>,
    n_nat: Option<u32>,
    n_zero: Option<u32>,
    n_succ: Option<u32>,
    n_str: Option<u32>,
    n_true: Option<u32>,
    n_false: Option<u32>,
    nat_pin_ok: Option<bool>,
    string_pin_ok: Option<bool>,
    nat_op_pin_ok: [Option<bool>; 8],
    env_epoch: u64,
    base_env_epoch: u64,
}

#[derive(Clone, Copy)]
enum OffsetRewrite<'s> {
    Inst(&'s [EId]),
    Abs(u32),
}

struct IndRef<'a> {
    decl: &'a ExportDecl,
    np: u64,
    ni: u64,
    all: &'a [u32],
    ctors: &'a [u32],
    rec: bool,
    refl: bool,
    nn: u64,
}

struct CtorRef<'a> {
    decl: &'a ExportDecl,
    ind: u32,
    cidx: u64,
    np: u64,
    nf: u64,
}

fn lookup_ecache<V: Copy>(base: Option<&Map<u64, V>>, delta: &Map<u64, V>, id: u64) -> Option<V> {
    ((id & DELTA_ID_BIT) == 0)
        .then(|| base.and_then(|m| m.get(&id).copied()))
        .flatten()
        .or_else(|| delta.get(&id).copied())
}

#[inline]
fn ind_is_struct(i: &IndRef<'_>) -> bool {
    is_valid_struct_proj_target(i.rec, i.ni, i.ctors.len(), i.all.len(), i.nn)
}

#[inline]
fn opt_step(e: EId, ok: bool, cand: Option<EId>) -> (EId, bool) {
    if ok {
        cand.map_or((e, false), |v| (v, true))
    } else {
        (e, false)
    }
}
impl<'a, O: UnfoldObserver> KernelChecker<'a, O> {
    fn from_parts(
        env: KernelEnvSource<'a>,
        limits: KernelCheckLimits,
        eval_mode: KernelEvalMode,
        observer: O,
        cp: Option<&'a BaseEnvCheckpoint>,
        ov_len: usize,
    ) -> Self {
        let nat_op_pin_ok = cp.map_or([None; 8], |c| c.nat_op_pin_ok.map(|v| v.then_some(true)));
        let (base_env_epoch, env_epoch) = match cp {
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
        let lk = |s| env.lookup_dotted_view(s);
        Self {
            dag: env,
            limits,
            eval_mode,
            observer,
            steps: 0,
            levels: KLevelArena::new(cp.map(|c| &c.levels), limits.max_expr_nodes),
            exprs: KExprArena::new(cp.map(|c| &c.exprs), limits.max_expr_nodes),
            base_lmap: cp.map(|c| &c.export_level_map),
            base_emap: cp.map(|c| &c.export_expr_map),
            lmap: Map::new(),
            emap: Map::new(),
            lctx: Vec::with_capacity(64),
            next_fvar: 1,
            base_caches: cp
                .filter(|_| eval_mode.uses_memos_and_fastpaths())
                .map(|c| &c.closed_caches),
            closed_caches: Default::default(),
            decl_caches: Default::default(),
            deq_cache: Set::new(),
            n_nat: lk("Nat"),
            n_zero: lk("Nat.zero"),
            n_succ: lk("Nat.succ"),
            n_str: lk("String"),
            n_true: lk("Bool.true"),
            n_false: lk("Bool.false"),
            nat_pin_ok: cp.and_then(|c| c.nat_pin_ok.then_some(true)),
            string_pin_ok: cp.and_then(|c| c.string_pin_ok.then_some(true)),
            nat_op_pin_ok,
            env_epoch,
            base_env_epoch,
        }
    }
    #[inline]
    fn fast(&self) -> bool {
        self.eval_mode.uses_memos_and_fastpaths()
    }
    #[inline]
    fn get(&self, id: EId) -> &KE {
        self.exprs.get(id)
    }
    #[inline]
    fn alloc(&mut self, e: KE) -> KRes<EId> {
        self.exprs.alloc(e)
    }
    #[inline]
    fn app(&mut self, f: EId, a: EId) -> KRes<EId> {
        self.alloc(KE::App(f, a))
    }
    #[inline]
    fn apps(&mut self, f: EId, args: &[EId]) -> KRes<EId> {
        self.exprs.apps(f, args)
    }
    #[inline]
    fn apps1(&mut self, f: EId, args: &[EId], last: EId) -> KRes<EId> {
        let r = self.apps(f, args)?;
        self.app(r, last)
    }
    #[inline]
    fn cnst(&mut self, n: u32, us: Vec<LId>) -> KRes<EId> {
        self.alloc(KE::Const(n, us))
    }
    #[inline]
    fn cnst_apps(&mut self, n: u32, us: Vec<LId>, args: &[EId]) -> KRes<EId> {
        let c = self.cnst(n, us)?;
        self.apps(c, args)
    }
    #[inline]
    fn sort(&mut self, l: LId) -> KRes<EId> {
        self.alloc(KE::Sort(l))
    }
    #[inline]
    fn proj(&mut self, tn: u32, idx: u64, se: EId) -> KRes<EId> {
        self.alloc(KE::Proj(tn, idx, se))
    }
    #[inline]
    fn disp(&self, n: u32) -> String {
        self.dag.display_name_view(n)
    }
    #[inline]
    fn decomp(&self, e: EId) -> (EId, Vec<EId>) {
        self.exprs.decompose_app(e)
    }
    #[inline]
    fn lookup_local(&self, id: u32) -> Option<LocalDecl> {
        self.lctx.iter().rev().find(|ld| ld.id == id).copied()
    }
    #[inline]
    fn cache_key(&self, e: EId, kind: MemoCacheKind, env_epoch: u64) -> ClosedTermCacheKey {
        ClosedTermCacheKey {
            env_epoch,
            univ_context_hash: 0,
            expr_id: e.0,
            kind,
        }
    }
    fn get_ind_opt(&self, n: u32) -> Option<IndRef<'a>> {
        let d = self.dag.get_decl(n)?;
        match d.detail {
            DD::Ind {
                num_params: np,
                num_indices: ni,
                ref all,
                ref ctors,
                is_rec: rec,
                is_reflexive: refl,
                num_nested: nn,
            } => Some(IndRef {
                decl: d,
                np,
                ni,
                all,
                ctors,
                rec,
                refl,
                nn,
            }),
            _ => None,
        }
    }
    fn get_ctor_opt(&self, n: u32) -> Option<CtorRef<'a>> {
        let d = self.dag.get_decl(n)?;
        let (ind, cidx, np, nf) = d.detail.as_ctor()?;
        Some(CtorRef {
            decl: d,
            ind,
            cidx,
            np,
            nf,
        })
    }
    fn get_ind(&self, n: u32, code: &'static str) -> KRes<IndRef<'a>> {
        self.get_ind_opt(n).kmap(code, "bad Ind")
    }
    #[inline]
    fn budget(&self) -> DriverBudgetState {
        DriverBudgetState {
            steps: self.steps,
            max_steps: self.limits.max_steps,
            max_depth: self.limits.max_depth,
        }
    }
    #[inline]
    fn ax_code(&self) -> &'static str {
        if self.dag.delta().is_some() {
            E_DELTA_FORBIDDEN_AXIOM
        } else {
            E_FAX
        }
    }
    #[inline]
    fn is_delta_decl(&self, n: u32) -> bool {
        self.dag
            .delta()
            .is_some_and(|(_, ov)| ov.decls.contains_key(&n))
    }
    #[inline]
    fn map_drv(&self, err: DriverCoreError) -> NoStdKernelError {
        map_driver_core_err(err, &self.limits, self.ax_code(), false)
    }
    #[inline]
    fn consume_step(&mut self) -> KRes<()> {
        self.steps = consume_fuel(self.steps, self.limits.max_steps).kmap(E_FUEL, "fuel")?;
        Ok(())
    }
    #[inline]
    fn check_depth(&self, d: usize) -> KRes<()> {
        check_depth_bound(d, self.limits.max_depth).kmap(E_DEPTH, "depth")
    }
    #[inline]
    fn step_depth(&mut self, d: usize) -> KRes<()> {
        self.check_depth(d)?;
        self.consume_step()
    }
    #[inline]
    fn check_budget(&mut self, d: usize) -> KRes<()> {
        self.steps = check_driver_depth_and_step(self.budget(), d)
            .map_err(|e| self.map_drv(e))?
            .steps;
        Ok(())
    }
    #[inline]
    fn lookup_closed_memo(&self, e: EId, kind: MemoCacheKind) -> Option<EId> {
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
        let (q, ix) = (self.cache_key(e, kind, self.env_epoch), memo_idx(kind));
        [
            (Some(&self.closed_caches[ix]), self.env_epoch, false),
            (self.base_caches.map(|b| &b[ix]), self.base_env_epoch, true),
        ]
        .into_iter()
        .find_map(|(m, ep, ab)| {
            m.and_then(|map| map.get(&e).copied()).filter(|_| {
                decide_memo_lookup(
                    self.cache_key(e, kind, ep),
                    q,
                    lbr,
                    fv,
                    ab,
                    self.base_env_epoch,
                )
            })
        })
    }
    fn is_pinned_builtin(&mut self, is_str: bool) -> bool {
        let slot = if is_str {
            self.string_pin_ok
        } else {
            self.nat_pin_ok
        };
        if let Some(c) = slot {
            return c;
        }
        let (nm, ctors, rec, dot, vf): (
            Option<u32>,
            usize,
            bool,
            &str,
            fn(bool, &[u8; 32]) -> bool,
        ) = if is_str {
            (self.n_str, 1, false, "String", verify_pinned_string_digest)
        } else {
            (self.n_nat, 2, true, "Nat", verify_pinned_nat_digest)
        };
        let sok = nm.and_then(|id| self.get_ind_opt(id)).is_some_and(|i| {
            i.decl.level_params.is_empty()
                && i.np == 0
                && i.ni == 0
                && !i.refl
                && i.nn == 0
                && i.ctors.len() == ctors
                && i.rec == rec
        });
        let ok = self
            .dag
            .compute_transitive_decl_digest(dot)
            .is_ok_and(|d| vf(sok, &d));
        if is_str {
            self.string_pin_ok = Some(ok);
        } else {
            self.nat_pin_ok = Some(ok);
        }
        ok
    }
    fn is_pinned_nat_op(&mut self, oi: usize) -> bool {
        if !self.is_pinned_builtin(false) {
            return false;
        }
        if let Some(c) = self.nat_op_pin_ok[oi] {
            return c;
        }
        let ok = self
            .dag
            .compute_transitive_decl_digest(NAT_OPS[oi].0)
            .is_ok_and(|d| verify_pinned_nat_op_digest(oi as u8, true, &d));
        self.nat_op_pin_ok[oi] = Some(ok);
        ok
    }
    fn imp_l(&mut self, eid: u64, allowed: Option<&Set<u32>>, d: usize) -> KRes<LId> {
        self.step_depth(d)?;
        if allowed.is_none() {
            if let Some(k) = lookup_ecache(self.base_lmap, &self.lmap, eid) {
                return Ok(k);
            }
        }
        let raw = self.dag.get_level_view(eid).kmap(E_UNK, "dangling lvl")?;
        let nd = d + 1;
        let kid = match raw {
            ExportLevel::Zero => LId(0),
            ExportLevel::Succ(a) => {
                let ka = self.imp_l(a, allowed, nd)?;
                self.levels.succ(ka)?
            }
            ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => {
                let (ka, kb) = (self.imp_l(a, allowed, nd)?, self.imp_l(b, allowed, nd)?);
                if matches!(raw, ExportLevel::Max(_, _)) {
                    self.levels.mk_max(ka, kb)?
                } else {
                    self.levels.mk_imax(ka, kb)?
                }
            }
            ExportLevel::Param(nm) => {
                req_k!(allowed.is_none_or(|a| a.contains(&nm)), E_ULP, "unbound lp");
                self.levels.param(nm)?
            }
        };
        if allowed.is_none() {
            self.lmap.insert(eid, kid);
        }
        Ok(kid)
    }
    fn validate_expr_lps(&mut self, root_id: u64, allowed: &Set<u32>) -> KRes<()> {
        let (mut stack, mut vis) = (vec![root_id], Set::new());
        while let Some(id) = stack.pop() {
            if !vis.insert(id) {
                continue;
            }
            self.consume_step()?;
            let expr = self.dag.get_expr(id).kmap(E_UNK, "dangling expr")?;
            match expr {
                ExportExpr::Sort(l) => {
                    self.imp_l(*l, Some(allowed), 0)?;
                }
                ExportExpr::Const { name: _, us } => us
                    .iter()
                    .try_for_each(|&u| self.imp_l(u, Some(allowed), 0).map(|_| ()))?,
                ExportExpr::Lit(ExportLit::NatVal(s)) if !is_canon_nat(s) => {
                    return kfail(E_NAT, "bad natVal");
                }
                _ => push_export_expr_children(expr, &mut stack),
            }
        }
        Ok(())
    }
    fn imp_e(&mut self, eid: u64, d: usize) -> KRes<EId> {
        use ExportExpr as EE;
        self.step_depth(d)?;
        if let Some(k) = lookup_ecache(self.base_emap, &self.emap, eid) {
            return Ok(k);
        }
        let expr = self.dag.get_expr(eid).kmap(E_UNK, "dangling expr")?;
        let nd = d + 1;
        let kid = match expr {
            EE::MData { inner } => self.imp_e(*inner, nd)?,
            EE::BVar(i) => self.alloc(KE::BVar(u32::try_from(*i).kmap(E_BVAR, "BVar")?))?,
            EE::Sort(l) => {
                let kl = self.imp_l(*l, None, nd)?;
                self.sort(kl)?
            }
            EE::Const { name, us } => {
                let kus = us
                    .iter()
                    .map(|&u| self.imp_l(u, None, nd))
                    .collect::<KRes<Vec<_>>>()?;
                self.cnst(*name, kus)?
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
                let (x, y) = (self.imp_e(*a, nd)?, self.imp_e(*b, nd)?);
                let node = match expr {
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
                };
                self.alloc(node)?
            }
            EE::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                let (kt, kv, kb) = (
                    self.imp_e(*ty, nd)?,
                    self.imp_e(*val, nd)?,
                    self.imp_e(*body, nd)?,
                );
                self.alloc(KE::Let(kt, kv, kb))?
            }
            EE::Lit(ExportLit::NatVal(s)) => {
                req_k!(is_canon_nat(s), E_NAT, "bad natVal");
                self.alloc(KE::Nat(s.clone()))?
            }
            EE::Lit(ExportLit::StrVal(s)) => self.alloc(KE::Str(s.clone()))?,
            EE::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let ks = self.imp_e(*struct_expr, nd)?;
                self.proj(*type_name, *idx, ks)?
            }
        };
        self.emap.insert(eid, kid);
        Ok(kid)
    }
    fn inst1(&mut self, e: EId, val: EId) -> KRes<EId> {
        self.rewrite_offset(e, OffsetRewrite::Inst(&[val]), 0, 0, &mut Map::new())
    }
    fn abs1(&mut self, e: EId, fid: u32, d: usize) -> KRes<EId> {
        self.rewrite_offset(e, OffsetRewrite::Abs(fid), 0, d, &mut Map::new())
    }
    fn rebuild_children(
        &mut self,
        orig: EId,
        kexpr: KE,
        mut f: impl FnMut(&mut Self, EId, bool) -> KRes<EId>,
    ) -> KRes<EId> {
        match kexpr {
            KE::App(a, b) | KE::Lam(a, b) | KE::Pi(a, b) => {
                let bump = !matches!(kexpr, KE::App(_, _));
                let (na, nb) = (f(self, a, false)?, f(self, b, bump)?);
                if (na, nb) == (a, b) {
                    return Ok(orig);
                }
                let node = match kexpr {
                    KE::App(_, _) => KE::App(na, nb),
                    KE::Lam(_, _) => KE::Lam(na, nb),
                    _ => KE::Pi(na, nb),
                };
                self.alloc(node)
            }
            KE::Let(t, v, b) => {
                let (nt, nv, nb) = (f(self, t, false)?, f(self, v, false)?, f(self, b, true)?);
                if (nt, nv, nb) == (t, v, b) {
                    Ok(orig)
                } else {
                    self.alloc(KE::Let(nt, nv, nb))
                }
            }
            KE::Proj(tn, idx, s) => {
                let ns = f(self, s, false)?;
                if ns == s {
                    Ok(orig)
                } else {
                    self.proj(tn, idx, ns)
                }
            }
            KE::BVar(_) | KE::FVar(_) | KE::Sort(_) | KE::Const(_, _) | KE::Nat(_) | KE::Str(_) => {
                Ok(orig)
            }
        }
    }
    fn rewrite_bvar(&mut self, e: EId, idx: u32, mode: OffsetRewrite<'_>, off: u32) -> KRes<EId> {
        match mode {
            OffsetRewrite::Inst(s) => match classify_instantiate_rev_bvar(idx, off, s.len())
                .kmap(E_ALLOC, "BVar subst")?
            {
                SubstBVarAction::KeepBound => {
                    check_bvar_within_depth(idx, off).kmap(E_BVAR, "BVar > off")?;
                    Ok(e)
                }
                SubstBVarAction::ReplaceWithSubst { subst_pos } => Ok(s[subst_pos]),
                SubstBVarAction::ShiftDown { new_idx } => self.alloc(KE::BVar(new_idx)),
            },
            OffsetRewrite::Abs(_) => {
                let sh = shift_bvar_up_for_abstract(idx, off).kmap(E_ALLOC, "BVar shift")?;
                if sh == idx {
                    Ok(e)
                } else {
                    self.alloc(KE::BVar(sh))
                }
            }
        }
    }
    fn rewrite_offset(
        &mut self,
        e: EId,
        mode: OffsetRewrite<'_>,
        off: u32,
        d: usize,
        memo: &mut Map<(EId, u32), EId>,
    ) -> KRes<EId> {
        let ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: fv,
        } = self.exprs.meta(e);
        if self.fast() {
            let skip = match mode {
                OffsetRewrite::Inst(s) => can_skip_instantiate(lbr, off, s.len()),
                OffsetRewrite::Abs(_) => can_skip_abstract_fvar(fv, lbr, off),
            };
            if skip {
                return Ok(e);
            }
            if let Some(&c) = memo.get(&(e, off)) {
                return Ok(c);
            }
        } else if matches!(mode, OffsetRewrite::Inst(s) if s.is_empty()) {
            return Ok(e);
        }
        self.check_budget(d)?;
        let nd = d + 1;
        let res = match self.get(e).clone() {
            KE::BVar(idx) => self.rewrite_bvar(e, idx, mode, off)?,
            KE::FVar(id) => match mode {
                OffsetRewrite::Abs(fid) if id == fid => self.alloc(KE::BVar(off))?,
                _ => e,
            },
            other => self.rebuild_children(e, other, |c, child, bump| {
                let noff = if bump {
                    checked_next_binder_offset(off).kmap(E_DEPTH, "off")?
                } else {
                    off
                };
                c.rewrite_offset(child, mode, noff, nd, memo)
            })?,
        };
        if self.fast() && memo.len() < 65_536 {
            memo.insert((e, off), res);
        }
        Ok(res)
    }
    fn inst_lvls(&mut self, e: EId, params: &[u32], args: &[LId], d: usize) -> KRes<EId> {
        req_k!(params.len() == args.len(), E_UNIV, "expr lvl arity");
        if params.is_empty() {
            return Ok(e);
        }
        self.step_depth(d)?;
        let nd = d + 1;
        match self.get(e).clone() {
            KE::Sort(l) => {
                let nl = self.levels.inst(l, params, args, 0)?;
                if nl == l {
                    Ok(e)
                } else {
                    self.sort(nl)
                }
            }
            KE::Const(name, us) => {
                let (mut ch, mut nus) = (false, Vec::with_capacity(us.len()));
                for u in us {
                    let nu = self.levels.inst(u, params, args, 0)?;
                    ch |= nu != u;
                    nus.push(nu);
                }
                if !ch {
                    Ok(e)
                } else {
                    self.cnst(name, nus)
                }
            }
            other => {
                self.rebuild_children(e, other, |c, child, _| c.inst_lvls(child, params, args, nd))
            }
        }
    }
    fn push_local(&mut self, ty: EId, val: Option<EId>) -> KRes<(u32, EId)> {
        let id = self.next_fvar;
        self.next_fvar = self.next_fvar.checked_add(1).kmap(E_ALLOC, "FVar")?;
        self.lctx.push(LocalDecl { id, ty, val });
        Ok((id, self.alloc(KE::FVar(id))?))
    }
    fn saved<T>(&mut self, f: impl FnOnce(&mut Self) -> KRes<T>) -> KRes<T> {
        let n = self.lctx.len();
        let r = f(self);
        self.lctx.truncate(n);
        r
    }
    fn with_local<T>(
        &mut self,
        ty: EId,
        val: Option<EId>,
        f: impl FnOnce(&mut Self, u32, EId) -> KRes<T>,
    ) -> KRes<T> {
        self.saved(|c| {
            let (fid, fv) = c.push_local(ty, val)?;
            f(c, fid, fv)
        })
    }
    fn open_pi(&mut self, cur: EId, code: &'static str, d: usize) -> KRes<(EId, EId)> {
        let w = self.whnf(cur, d)?;
        match *self.get(w) {
            KE::Pi(ty, body) => Ok((ty, body)),
            _ => kfail(code, "need Pi"),
        }
    }
    fn alloc_lps(&mut self, lps: &[u32]) -> KRes<Vec<LId>> {
        lps.iter().map(|&lp| self.levels.param(lp)).collect()
    }
    fn eval_nat_u128(&mut self, e: EId, d: usize) -> KRes<Option<u128>> {
        let w = self.whnf(e, d + 1)?;
        match self.get(w).clone() {
            KE::Nat(s) => Ok(is_canon_nat(&s).then(|| s.parse::<u128>().ok()).flatten()),
            KE::Const(n, us) if us.is_empty() && Some(n) == self.n_zero => Ok(Some(0)),
            KE::App(f, a) if matches!(self.get(f), KE::Const(n, us) if us.is_empty() && Some(*n) == self.n_succ) => {
                Ok(self.eval_nat_u128(a, d + 1)?.and_then(|n| n.checked_add(1)))
            }
            _ => Ok(None),
        }
    }
    fn try_reduce_nat_op(&mut self, name: u32, args: &[EId], d: usize) -> KRes<Option<EId>> {
        if args.len() != 2 {
            return Ok(None);
        }
        let Some(oi) = NAT_OPS
            .iter()
            .position(|&(nm, _)| self.dag.name_matches_dotted(name, nm))
        else {
            return Ok(None);
        };
        if !self.is_pinned_nat_op(oi) {
            return Ok(None);
        }
        let (Some(a), Some(b)) = (
            self.eval_nat_u128(args[0], d + 1)?,
            self.eval_nat_u128(args[1], d + 1)?,
        ) else {
            return Ok(None);
        };
        match eval_pinned_nat_builtin(NAT_OPS[oi].1, true, a, b) {
            NatBuiltinOutcome::BoolVal(flag) => {
                let bn = if flag { self.n_true } else { self.n_false };
                bn.map(|n| self.cnst(n, Vec::new())).transpose()
            }
            NatBuiltinOutcome::NatVal(v) => Ok(Some(self.alloc(KE::Nat(v.to_string()))?)),
            NatBuiltinOutcome::FallbackToCic => Ok(None),
        }
    }
    fn expand_nat_lit(&mut self, e: EId) -> KRes<Option<EId>> {
        let KE::Nat(s) = self.get(e).clone() else {
            return Ok(None);
        };
        let c = is_canon_nat(&s);
        match guard_nat_lit_expand(c, c && self.is_pinned_builtin(false)) {
            Err(_) => return kfail(E_NAT, "bad natVal"),
            Ok(false) => return Ok(None),
            Ok(true) => {}
        }
        if s == "0" {
            return self.n_zero.map(|z| self.cnst(z, Vec::new())).transpose();
        }
        let (Some(succ), Some(prev)) = (self.n_succ, dec_decimal_str(&s)) else {
            return Ok(None);
        };
        let (sc, pe) = (self.cnst(succ, Vec::new())?, self.alloc(KE::Nat(prev))?);
        Ok(Some(self.app(sc, pe)?))
    }
    fn expand_struct_ctor(&mut self, ind_name: u32, major: EId, d: usize) -> KRes<Option<EId>> {
        let Some(ind) = self.get_ind_opt(ind_name) else {
            return Ok(None);
        };
        let is_st = ind_is_struct(&ind);
        let Some(ctor) = is_st.then(|| self.get_ctor_opt(ind.ctors[0])).flatten() else {
            return Ok(None);
        };
        let mty_w = self.infer_whnf(major, false, d + 1)?;
        let (major_prop, (th, targs)) = (self.is_prop_type(mty_w, d)?, self.decomp(mty_w));
        let KE::Const(tind, tus) = self.get(th).clone() else {
            return Ok(None);
        };
        if !guard_struct_eta_expand(is_st, major_prop, tind == ind_name, targs.len(), ind.np) {
            return Ok(None);
        }
        let mut res = self.cnst_apps(ind.ctors[0], tus, &targs)?;
        for idx in 0..ctor.nf {
            let p = self.proj(ind_name, idx, major)?;
            res = self.app(res, p)?;
        }
        Ok(Some(res))
    }
    fn apply_rec_rhs(
        &mut self,
        rd: &'a ExportDecl,
        rhs_id: u64,
        rec_us: &[LId],
        prefix: &[EId],
        fields: &[EId],
        tail: &[EId],
        d: usize,
    ) -> KRes<EId> {
        let rr = self.imp_e(rhs_id, d)?;
        let rhs = self.inst_lvls(rr, &rd.level_params, rec_us, d)?;
        let out = self.apps(rhs, prefix)?;
        let out = self.apps(out, fields)?;
        self.apps(out, tail)
    }
    fn try_reduce_rec(
        &mut self,
        rd: &'a ExportDecl,
        rec_us: &[LId],
        args: &[EId],
        d: usize,
    ) -> KRes<Option<EId>> {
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
            pm_end,
            major_idx,
            tail_start,
        }) = compute_rec_reduction_layout(
            np,
            nm,
            nmin,
            ni,
            args.len(),
            rd.level_params.len(),
            rec_us.len(),
        )
        .kmap(E_UNIV, "rec univ")?
        else {
            return Ok(None);
        };
        let vm = check_inductive_recursor_major_bounds(np, nm, nmin, ni, args.len())
            .kmap(E_REC, "rec major")?;
        req_k!(vm == major_idx, E_REC, "rec major");
        let (major_raw, nd) = (args[vm], d + 1);
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let mty_w = self.infer_whnf(major_raw, false, nd)?;
            if let KE::Const(iname, ius) = self.get(self.decomp(mty_w).0).clone() {
                if iname == all[0]
                    && self
                        .dag
                        .get_decl(rules[0].ctor)
                        .is_some_and(|cd| cd.level_params.len() == ius.len())
                {
                    let capp = self.cnst_apps(rules[0].ctor, ius, &args[..np as usize])?;
                    let cty = self.infer(capp, false, nd)?;
                    if guard_k_like_reduction(
                        k,
                        rules.len(),
                        rules[0].nfields,
                        all.len(),
                        true,
                        true,
                        self.def_eq(cty, mty_w, nd)?,
                    ) {
                        return Ok(Some(self.apply_rec_rhs(
                            rd,
                            rules[0].rhs,
                            rec_us,
                            &args[..pm_end],
                            &[],
                            &args[tail_start..],
                            nd,
                        )?));
                    }
                }
            }
        }
        let mut major = self.whnf(major_raw, nd)?;
        if let Some(exp) = self.expand_nat_lit(major)? {
            major = exp;
        }
        let (mut mh, mut ma) = self.decomp(major);
        if !matches!(self.get(mh), KE::Const(n, _) if rules.iter().any(|r| r.ctor == *n))
            && all.len() == 1
        {
            if let Some(eta) = self.expand_struct_ctor(all[0], major, nd)? {
                (mh, ma) = self.decomp(eta);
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
        Ok(Some(self.apply_rec_rhs(
            rd,
            rule.rhs,
            rec_us,
            &args[..pm_end],
            &ma[fs..fe],
            &args[tail_start..],
            nd,
        )?))
    }
    fn try_reduce_quot(&mut self, qk: QuotKind, args: &[EId], d: usize) -> KRes<Option<EId>> {
        let cqk = match qk {
            QuotKind::Type => CoreQuotKind::Type,
            QuotKind::Ctor => CoreQuotKind::Ctor,
            QuotKind::Lift => CoreQuotKind::Lift,
            QuotKind::Ind => CoreQuotKind::Ind,
        };
        let Some(QuotReductionLayout {
            f_idx: _,
            major_idx,
            tail_start: _,
        }) = guard_quot_reduction(cqk, args.len(), true, 3)
        else {
            return Ok(None);
        };
        let (mh, ma) = self.whnf_app(args[major_idx], d + 1)?;
        let is_qc = matches!(
            *self.get(mh),
            KE::Const(n, _)
                if self.dag.get_decl(n).is_some_and(|d| {
                    matches!(d.detail, DD::Quot { quot_kind: QuotKind::Ctor })
                })
        );
        let Some(QuotReductionLayout {
            f_idx,
            major_idx: _,
            tail_start,
        }) = guard_quot_reduction(cqk, args.len(), is_qc, ma.len())
        else {
            return Ok(None);
        };
        let out = self.app(args[f_idx], ma[2])?;
        Ok(Some(self.apps(out, &args[tail_start..])?))
    }
    fn whnf_app(&mut self, e: EId, d: usize) -> KRes<(EId, Vec<EId>)> {
        let w = self.whnf(e, d)?;
        Ok(self.decomp(w))
    }
    fn infer_whnf(&mut self, e: EId, check: bool, d: usize) -> KRes<EId> {
        let t = self.infer(e, check, d)?;
        self.whnf(t, d)
    }
    fn try_reduce_proj(&mut self, tn: u32, idx: u64, se: EId, d: usize) -> KRes<Option<EId>> {
        let (h, args) = self.whnf_app(se, d + 1)?;
        let KE::Const(cn, _) = *self.get(h) else {
            return Ok(None);
        };
        Ok(self
            .get_ctor_opt(cn)
            .and_then(|c| guard_proj_reduction(c.ind, tn, idx, c.np, c.nf, args.len()))
            .map(|pos| args[pos]))
    }
    #[inline]
    fn step_whnf(&mut self, d: usize, inp: WhnfStepInput) -> KRes<WhnfStepAction> {
        let (nb, act) = whnf_driver_step(self.budget(), d, inp).map_err(|e| self.map_drv(e))?;
        self.steps = nb.steps;
        Ok(act)
    }
    fn whnf_core_app(&mut self, e: EId, d: usize) -> KRes<(EId, bool)> {
        use WhnfStepAction as WA;
        let (nd, (head, args)) = (d + 1, self.decomp(e));
        let hw = self.whnf_core(head, nd)?;
        let (mut lc, mut lb, head_is_lam) = (0usize, hw, matches!(self.get(hw), KE::Lam(_, _)));
        if head_is_lam {
            let mb = if self.fast() {
                args.len()
            } else {
                args.len().min(1)
            };
            while lc < mb {
                if let KE::Lam(_, body) = *self.get(lb) {
                    lb = body;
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
        let cdecl = ch.as_ref().and_then(|(n, _)| self.dag.get_decl(*n));
        let (hr, hq, hd) = match (cdecl, ch.as_ref().is_some_and(|(_, u)| u.is_empty())) {
            (Some(d), _) if d.detail.as_rec().is_some() => (true, false, false),
            (Some(d), _) if matches!(d.detail, DD::Quot { quot_kind: _ }) => (false, true, false),
            (Some(d), true) if matches!(d.detail, DD::Def { hints: _ }) => (false, false, true),
            _ => (false, false, false),
        };
        let act = self.step_whnf(
            d,
            WhnfStepInput::App {
                head_is_lam,
                lam_chain_len: lc,
                args_len: args.len(),
                head_is_rec: hr,
                head_is_quot: hq,
                head_is_def_no_us: hd,
                head_changed: hw != head,
            },
        )?;
        let red = match (act, ch, cdecl) {
            (WA::ReduceBetaBatch { applied }, _, _) => {
                let inst = self.rewrite_offset(
                    lb,
                    OffsetRewrite::Inst(&args[..applied]),
                    0,
                    nd,
                    &mut Map::new(),
                )?;
                return Ok((self.apps(inst, &args[applied..])?, true));
            }
            (WA::TryReduceRec, Some((_, us)), Some(decl)) => {
                self.try_reduce_rec(decl, &us, &args, nd)?
            }
            (WA::TryReduceQuot, _, Some(decl)) => match decl.detail {
                DD::Quot { quot_kind } => self.try_reduce_quot(quot_kind, &args, nd)?,
                _ => None,
            },
            (WA::TryReduceNatBuiltin, Some((n, _)), _) if self.fast() => {
                self.try_reduce_nat_op(n, &args, nd)?
            }
            (WA::RebuildAppWithNewHead, _, _) => return Ok((self.apps(hw, &args)?, false)),
            (WA::TryReduceRec | WA::TryReduceQuot | WA::TryReduceNatBuiltin, _, _) => None,
            _ => return Ok((e, false)),
        };
        Ok(match red {
            Some(r) => (r, true),
            None => (if hw != head { self.apps(hw, &args)? } else { e }, false),
        })
    }
    fn whnf_core(&mut self, mut e: EId, d: usize) -> KRes<EId> {
        use WhnfStepAction as WA;
        use WhnfStepInput as WI;
        self.check_depth(d)?;
        loop {
            let (next, cont) = match self.get(e).clone() {
                KE::FVar(id) => {
                    let lv = self.lookup_local(id).and_then(|ld| ld.val);
                    let act = self.step_whnf(
                        d,
                        WI::FVar {
                            has_local_val: lv.is_some(),
                        },
                    )?;
                    opt_step(e, matches!(act, WA::ReduceZetaFVar), lv)
                }
                KE::Let(_, val, body) => {
                    self.step_whnf(d, WI::LetE)?;
                    (self.inst1(body, val)?, true)
                }
                KE::Proj(tn, idx, se) => {
                    let r = self.try_reduce_proj(tn, idx, se, d + 1)?;
                    let act = self.step_whnf(
                        d,
                        WI::Proj {
                            reduced: r.is_some(),
                        },
                    )?;
                    opt_step(e, matches!(act, WA::ReduceProj), r)
                }
                KE::App(_, _) => self.whnf_core_app(e, d)?,
                _ => {
                    self.step_whnf(d, WI::WeakHeadValue)?;
                    (e, false)
                }
            };
            if !cont {
                return Ok(next);
            }
            e = next;
        }
    }
    fn try_unfold_def(&mut self, e: EId, ctx: DeltaUnfoldContext, d: usize) -> KRes<Option<EId>> {
        let (h, args) = self.decomp(e);
        let KE::Const(name, us) = self.get(h).clone() else {
            return Ok(None);
        };
        let Some(decl) = self.dag.get_decl(name) else {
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
            let dn = self.disp(name);
            guard_delta_unfold_observed(&mut self.observer, &dn, ctx, id, hv, el, au)
        }
        .kmap(E_UNIV, "def univ")?;
        let Some(vid) = ok.then_some(decl.value_expr).flatten() else {
            return Ok(None);
        };
        let nd = d + 1;
        let vk = self.imp_e(vid, nd)?;
        let vi = self.inst_lvls(vk, &decl.level_params, &us, nd)?;
        Ok(Some(self.apps(vi, &args)?))
    }
    fn record_memo(&mut self, key: EId, meta: ExprMeta, val: EId, kind: MemoCacheKind) {
        if !self.fast() {
            return;
        }
        let (ix, is_chk) = (memo_idx(kind), matches!(kind, MemoCacheKind::CheckedType));
        if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(
            meta.loose_bvar_range,
            meta.has_fvar,
            DriverMemoVerdict::VerifiedExpr(val.0),
        ) {
            let cid = EId(id);
            self.closed_caches[ix].insert(key, cid);
            if is_chk {
                self.closed_caches[2].insert(key, cid);
            }
            return;
        }
        if meta.loose_bvar_range == 0 {
            if self.decl_caches[ix].len() < 65_536 {
                self.decl_caches[ix].insert(key, val);
            }
            if is_chk && self.decl_caches[2].len() < 65_536 {
                self.decl_caches[2].insert(key, val);
            }
        }
    }
    fn whnf(&mut self, orig: EId, d: usize) -> KRes<EId> {
        let (ns, nd) = check_whnf_step_budget_and_depth(
            self.steps,
            self.limits.max_steps,
            d,
            self.limits.max_depth,
        )
        .map_err(|e| match e {
            WhnfCoreError::DepthExceeded => kerr(E_DEPTH, "depth"),
            _ => kerr(E_FUEL, "fuel"),
        })?;
        self.steps = ns;
        if let Some(c) = self.lookup_closed_memo(orig, MemoCacheKind::ClosedWhnf) {
            return Ok(c);
        }
        let meta = self.exprs.meta(orig);
        if self.fast() && meta.loose_bvar_range == 0 {
            if let Some(&c) = self.decl_caches[0].get(&orig) {
                return Ok(c);
            }
        }
        let mut e = self.whnf_core(orig, nd)?;
        while let Some(u) = self.try_unfold_def(e, DeltaUnfoldContext::Whnf, nd)? {
            e = self.whnf_core(u, nd)?;
        }
        self.record_memo(orig, meta, e, MemoCacheKind::ClosedWhnf);
        Ok(e)
    }
    fn infer_whnf_sort(&mut self, ty: EId, check: bool, d: usize) -> KRes<Option<LId>> {
        let sw = self.infer_whnf(ty, check, d + 1)?;
        Ok(match *self.get(sw) {
            KE::Sort(u) => Some(u),
            _ => None,
        })
    }
    fn ensure_sort(&mut self, ty: EId, d: usize) -> KRes<LId> {
        self.infer_whnf_sort(ty, true, d)?.kmap(E_NTY, "need Sort")
    }
    fn is_prop_type(&mut self, ty: EId, d: usize) -> KRes<bool> {
        match self.infer_whnf_sort(ty, false, d)? {
            Some(u) => self.levels.is_zero(u),
            None => Ok(false),
        }
    }
    fn check_prop_proj_field(&mut self, s_prop: bool, fty: EId, d: usize) -> KRes<()> {
        let is_p = !s_prop || self.is_prop_type(fty, d)?;
        check_proj_prop_field_guard(s_prop, is_p).kmap(E_PELIM, "Prop proj")
    }
    fn infer_binder_abs(
        &mut self,
        ty: EId,
        val: Option<EId>,
        body: EId,
        check: bool,
        nd: usize,
    ) -> KRes<EId> {
        self.with_local(ty, val, |c, fid, fv| {
            let op = c.inst1(body, fv)?;
            let bt = c.infer(op, check, nd)?;
            c.abs1(bt, fid, nd)
        })
    }
    fn infer_lit(&mut self, is_str: bool, nat_s: Option<&str>) -> KRes<EId> {
        let nm = if is_str { self.n_str } else { self.n_nat };
        let pres = nm.is_some_and(|n| self.dag.get_decl(n).is_some());
        let pin = pres && self.is_pinned_builtin(is_str);
        let chk = match nat_s {
            Some(s) => check_nat_literal_typing(s.as_bytes(), pres, pin),
            None => check_string_literal_typing(pres, pin),
        };
        if let Err(err) = chk {
            let code = match err {
                IndCoreError::InvalidNatLit => E_NAT,
                _ if !pres => E_UNK,
                _ => E_IND,
            };
            return kfail(code, "bad lit");
        }
        self.cnst(nm.kmap(E_UNK, "no lit ty")?, Vec::new())
    }
    fn infer_let(&mut self, ty: EId, val: EId, body: EId, check: bool, nd: usize) -> KRes<EId> {
        if check {
            self.ensure_sort(ty, nd)?;
            let vt = self.infer(val, true, nd)?;
            let eq = self.def_eq(vt, ty, nd)?;
            check_let_typing(true, true, eq).kmap(E_TY, "LetE")?;
        }
        let abs = self.infer_binder_abs(ty, Some(val), body, check, nd)?;
        self.inst1(abs, val)
    }
    fn infer_proj(&mut self, tn: u32, idx: u64, se: EId, check: bool, d: usize) -> KRes<EId> {
        let (e, nd) = (E_PROJ, d + 1);
        let stw = self.infer_whnf(se, check, nd)?;
        let (head, targs) = self.decomp(stw);
        let KE::Const(iname, ius) = self.get(head).clone() else {
            return kfail(e, "Proj");
        };
        let ind = self.get_ind(iname, e)?;
        req_k!(!ind.ctors.is_empty(), e, "Proj ctor");
        let ctor = self.get_ctor_opt(ind.ctors[0]).kmap(e, "Proj ctor")?;
        check_proj_header_typing(ProjTypingInput {
            ind_matches_type_name: iname == tn,
            is_rec: ind.rec,
            num_indices: ind.ni,
            ctors_len: ind.ctors.len(),
            all_len: ind.all.len(),
            num_nested: ind.nn,
            ty_args_len: targs.len(),
            num_params: ind.np,
            proj_idx: idx,
            num_fields: ctor.nf,
            ind_us_len: ius.len(),
            ctor_lps_len: ctor.decl.level_params.len(),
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
        let raw = self.imp_e(ctor.decl.type_expr, nd)?;
        let cur = self.inst_lvls(raw, &ctor.decl.level_params, &ius, nd)?;
        let (mut cur, s_prop) = (
            self.peel_pis(cur, &targs, e, nd)?,
            self.is_prop_type(stw, nd)?,
        );
        for pi in 0..idx {
            let (pt, body) = self.open_pi(cur, e, nd)?;
            self.check_prop_proj_field(s_prop, pt, nd)?;
            let pp = self.proj(tn, pi, se)?;
            cur = self.inst1(body, pp)?;
        }
        let (ft, _) = self.open_pi(cur, e, nd)?;
        self.check_prop_proj_field(s_prop, ft, nd)?;
        Ok(ft)
    }
    fn infer(&mut self, e: EId, check: bool, d: usize) -> KRes<EId> {
        let mk = if check {
            MemoCacheKind::CheckedType
        } else {
            MemoCacheKind::InferredType
        };
        let meta = self.exprs.meta(e);
        let co = self.lookup_closed_memo(e, mk);
        let ck = self.cache_key(e, mk, self.env_epoch);
        let (nb, act) = infer_type_driver_step(
            self.budget(),
            d,
            InferStepInput::Enter {
                has_cached_hit: co.is_some(),
                cached_expr_id: co.map_or(0, |c| c.0),
                entry_key: ck,
                query_key: ck,
                query_loose_bvar_range: meta.loose_bvar_range,
                query_has_fvar: meta.has_fvar,
                allow_base_overlay: true,
                base_env_epoch: self.base_env_epoch,
            },
        )
        .map_err(|err| self.map_drv(err))?;
        self.steps = nb.steps;
        if let InferStepAction::ReturnCached(id) = act {
            return Ok(EId(id));
        }
        if self.fast() && meta.loose_bvar_range == 0 {
            let hit = if check {
                self.decl_caches[1].get(&e)
            } else {
                self.decl_caches[2]
                    .get(&e)
                    .or_else(|| self.decl_caches[1].get(&e))
            };
            if let Some(&c) = hit {
                return Ok(c);
            }
        }
        let nd = d + 1;
        let res = match self.get(e).clone() {
            KE::BVar(_) => return kfail(E_BVAR, "BVar"),
            KE::FVar(id) => self.lookup_local(id).kmap(E_BVAR, "FVar")?.ty,
            KE::Sort(u) => {
                let next_d = check_sort_typing_level_bound(
                    u.0,
                    self.levels.base_slice().len(),
                    self.levels.nodes.len(),
                    self.levels.max_nodes,
                )
                .map_err(map_level_err)?;
                let su = self.levels.succ(u)?;
                req_k!(self.levels.nodes.len() <= next_d, E_ALLOC, "Sort");
                self.sort(
                    VerifiedSortTyping::verify(u, su)
                        .map_err(map_level_err)?
                        .type_level(),
                )?
            }
            KE::Nat(ref s) => self.infer_lit(false, Some(s))?,
            KE::Str(_) => self.infer_lit(true, None)?,
            KE::Const(name, us) => {
                let decl = self.dag.get_decl(name).kmap(E_UNK, "undecl")?;
                check_const_universe_arity(decl.level_params.len(), us.len())
                    .kmap(E_LAR, "univ arity")?;
                let tk = self.imp_e(decl.type_expr, nd)?;
                self.inst_lvls(tk, &decl.level_params, &us, nd)?
            }
            KE::App(f, a) => {
                let ftw = self.infer_whnf(f, check, nd)?;
                let KE::Pi(dom, cod) = *self.get(ftw) else {
                    return kfail(E_NFN, "not Pi");
                };
                let aok = !check || {
                    let at = self.infer(a, true, nd)?;
                    self.def_eq(at, dom, nd)?
                };
                check_app_typing(true, check, aok).kmap(E_TY, "app arg")?;
                self.inst1(cod, a)?
            }
            KE::Lam(ty, body) => {
                if check {
                    self.ensure_sort(ty, nd)?;
                }
                let abs = self.infer_binder_abs(ty, None, body, check, nd)?;
                self.alloc(KE::Pi(ty, abs))?
            }
            KE::Pi(ty, body) => {
                let u = self.infer_whnf_sort(ty, check, d)?;
                let v = if u.is_some() {
                    self.with_local(ty, None, |c, _, fv| {
                        let op = c.inst1(body, fv)?;
                        c.infer_whnf_sort(op, check, d)
                    })?
                } else {
                    None
                };
                check_pi_typing(u.is_some(), v.is_some()).kmap(E_NTY, "Pi Sort")?;
                let (u, v) = u.zip(v).kmap(E_NTY, "Pi Sort")?;
                let im = self.levels.mk_imax(u, v)?;
                let (dp, cp, rp) = (
                    self.levels.is_zero(u)?,
                    self.levels.is_zero(v)?,
                    self.levels.is_zero(im)?,
                );
                let rm = self.levels.is_leq(v, im, 0, 0)?
                    && (!self.levels.is_nz(v, 0) || self.levels.is_leq(u, im, 0, 0)?);
                self.sort(
                    VerifiedPiSortTyping::verify(dp, cp, rp, rm, im)
                        .map_err(map_level_err)?
                        .sort_level(),
                )?
            }
            KE::Let(ty, val, body) => self.infer_let(ty, val, body, check, nd)?,
            KE::Proj(tn, idx, se) => self.infer_proj(tn, idx, se, check, d)?,
        };
        self.record_memo(e, meta, res, mk);
        Ok(res)
    }
    fn level_list_eq(&mut self, a: &[LId], b: &[LId]) -> KRes<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (&x, &y) in a.iter().zip(b) {
            if !self.levels.is_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn def_unfold_hint(&self, e: EId) -> Option<CoreReducibilityHint> {
        let KE::Const(name, _) = *self.get(self.decomp(e).0) else {
            return None;
        };
        match self.dag.get_decl(name)?.detail {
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
    fn args_def_eq(&mut self, a: &[EId], b: &[EId], d: usize) -> KRes<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (&x, &y) in a.iter().zip(b) {
            if !self.def_eq(x, y, d)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    #[inline]
    fn step_def_eq(&mut self, d: usize, inp: DefEqStepInput) -> KRes<DefEqStepAction> {
        let (nb, act) = is_def_eq_driver_step(
            self.budget(),
            d,
            self.levels.base_slice(),
            &self.levels.nodes,
            inp,
        )
        .map_err(|e| self.map_drv(e))?;
        self.steps = nb.steps;
        Ok(act)
    }
    #[inline]
    fn fast_def_eq(
        &mut self,
        d: usize,
        t: EId,
        s: EId,
        sort: Option<LId>,
    ) -> KRes<DefEqStepAction> {
        self.step_def_eq(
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
    fn check_def_eq_fuel(&mut self, t: EId, s: EId, ta: usize, sa: usize, heq: bool) -> KRes<bool> {
        let (ns, m) = check_def_eq_fuel_and_structural_match(
            self.steps,
            self.limits.max_steps,
            t.0,
            s.0,
            ta,
            sa,
            heq,
        )
        .kmap(E_FUEL, "fuel")?;
        self.steps = ns;
        Ok(m)
    }
    fn try_proof_irrel(&mut self, t: EId, s: EId, d: usize) -> KRes<Option<bool>> {
        let is_sp = |e: &KE| matches!(e, KE::Sort(_) | KE::Pi(_, _));
        if is_sp(self.get(t)) || is_sp(self.get(s)) {
            return Ok(None);
        }
        let (nd, tty) = (d + 1, self.infer(t, false, d + 1)?);
        let Some(u) = self.infer_whnf_sort(tty, false, d)? else {
            return Ok(None);
        };
        match self.fast_def_eq(d, t, s, Some(u))? {
            DefEqStepAction::ReturnBool(b) => Ok(Some(b)),
            DefEqStepAction::ApplyProofIrrelCheckTypes => {
                let sty = self.infer(s, false, nd)?;
                Ok(Some(self.def_eq(tty, sty, nd)?))
            }
            _ => Ok(None),
        }
    }
    fn try_eta_struct(&mut self, cs: EId, os: EId, d: usize) -> KRes<bool> {
        let (h, args) = self.decomp(cs);
        let KE::Const(cn, _) = *self.get(h) else {
            return Ok(false);
        };
        let Some((c, ind)) = self
            .get_ctor_opt(cn)
            .and_then(|c| self.get_ind_opt(c.ind).map(|i| (c, i)))
        else {
            return Ok(false);
        };
        let is_st = ind_is_struct(&ind);
        if guard_struct_eta_def_eq(is_st, args.len(), c.np, c.nf, true).is_none() {
            return Ok(false);
        }
        let nd = d + 1;
        let (t1, t2) = (self.infer(cs, false, nd)?, self.infer(os, false, nd)?);
        let Some(ps) =
            guard_struct_eta_def_eq(is_st, args.len(), c.np, c.nf, self.def_eq(t1, t2, nd)?)
        else {
            return Ok(false);
        };
        for i in 0..c.nf {
            let p = self.proj(c.ind, i, os)?;
            if !self.def_eq(args[ps + i as usize], p, nd)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn def_eq(&mut self, t_in: EId, s_in: EId, d: usize) -> KRes<bool> {
        let pair = if t_in <= s_in {
            (t_in, s_in)
        } else {
            (s_in, t_in)
        };
        if self.fast() && self.deq_cache.contains(&pair) {
            return Ok(true);
        }
        let eq = self.def_eq_uncached(t_in, s_in, d)?;
        if eq
            && self.fast()
            && self.deq_cache.len() < 65_536
            && self.exprs.meta(t_in).loose_bvar_range == 0
            && self.exprs.meta(s_in).loose_bvar_range == 0
        {
            self.deq_cache.insert(pair);
        }
        Ok(eq)
    }
    fn def_eq_uncached(&mut self, t_in: EId, s_in: EId, d: usize) -> KRes<bool> {
        use DefEqStepAction as DA;
        use DefEqStepInput as DI;
        let nd = d + 1;
        if let DA::ReturnBool(b) = self.fast_def_eq(d, t_in, s_in, None)? {
            return Ok(b);
        }
        let (mut t, mut s, mut red) = (t_in, s_in, false);
        loop {
            if red && self.check_def_eq_fuel(t, s, 0, 0, false)? {
                return Ok(true);
            }
            if let Some(ir) = self.try_proof_irrel(t, s, nd)? {
                return Ok(ir);
            }
            if !red {
                (t, s, red) = (self.whnf_core(t, nd)?, self.whnf_core(s, nd)?, true);
                continue;
            }
            match (self.get(t).clone(), self.get(s).clone()) {
                (KE::Sort(u1), KE::Sort(u2)) => return self.levels.is_eq(u1, u2),
                (KE::Nat(a), KE::Nat(b)) | (KE::Str(a), KE::Str(b)) => return Ok(a == b),
                (KE::Nat(_), KE::Str(_)) | (KE::Str(_), KE::Nat(_)) => return Ok(false),
                (KE::Nat(_), _) | (_, KE::Nat(_)) => {
                    let dst = if matches!(self.get(t), KE::Nat(_)) {
                        &mut t
                    } else {
                        &mut s
                    };
                    if let Some(exp) = self.expand_nat_lit(*dst)? {
                        *dst = exp;
                        continue;
                    }
                }
                (KE::Lam(t1, b1), KE::Lam(t2, b2)) | (KE::Pi(t1, b1), KE::Pi(t2, b2)) => {
                    return Ok(self.def_eq(t1, t2, nd)?
                        && self.with_local(t1, None, |c, _, fv| {
                            let (o1, o2) = (c.inst1(b1, fv)?, c.inst1(b2, fv)?);
                            c.def_eq(o1, o2, nd)
                        })?);
                }
                (KE::Lam(ty, body), _) | (_, KE::Lam(ty, body)) => {
                    let ll = matches!(self.get(t), KE::Lam(_, _));
                    let oth = if ll { s } else { t };
                    let oty_w = self.infer_whnf(oth, false, nd)?;
                    let KE::Pi(odom, _) = *self.get(oty_w) else {
                        return Ok(false);
                    };
                    let (d1, d2) = if ll { (ty, odom) } else { (odom, ty) };
                    if !self.def_eq(d1, d2, nd)? {
                        return Ok(false);
                    }
                    return self.with_local(ty, None, |c, _, fv| {
                        let (ob, oa) = (c.inst1(body, fv)?, c.app(oth, fv)?);
                        let (x, y) = if ll { (ob, oa) } else { (oa, ob) };
                        c.def_eq(x, y, nd)
                    });
                }
                _ => {}
            }
            let ((lh, rh), (th, ta), (sh, sa), mut shd, mut eqa) = (
                (self.def_unfold_hint(t), self.def_unfold_hint(s)),
                self.decomp(t),
                self.decomp(s),
                false,
                false,
            );
            if (self.fast() || lh.is_none()) && ta.len() == sa.len() {
                if let (KE::Const(n1, u1), KE::Const(n2, u2)) =
                    (self.get(th).clone(), self.get(sh).clone())
                {
                    if n1 == n2 {
                        shd = true;
                        eqa =
                            self.level_list_eq(&u1, &u2)? && self.args_def_eq(&ta, &sa, nd + 1)?;
                    }
                }
            }
            match self.step_def_eq(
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
                        (&mut t, DeltaUnfoldContext::DefEqLeft)
                    } else {
                        (&mut s, DeltaUnfoldContext::DefEqRight)
                    };
                    if let Some(u) = self.try_unfold_def(*dst, ctx, nd)? {
                        *dst = self.whnf_core(u, nd)?;
                        continue;
                    }
                }
                _ => {}
            }
            break;
        }
        let (tw, sw) = (self.whnf(t, nd)?, self.whnf(s, nd)?);
        let retry = self.step_def_eq(
            d,
            DI::FullWhnfRetry {
                lhs_changed: tw != t,
                rhs_changed: sw != s,
            },
        )?;
        if matches!(retry, DA::RetryAfterFullWhnf) {
            return self.def_eq(tw, sw, nd);
        }
        let ((th, ta), (sh, sa)) = (self.decomp(t), self.decomp(s));
        let heq = ta.len() == sa.len()
            && match (self.get(th).clone(), self.get(sh).clone()) {
                (KE::FVar(a), KE::FVar(b)) | (KE::BVar(a), KE::BVar(b)) => a == b,
                (KE::Const(n1, u1), KE::Const(n2, u2)) => {
                    n1 == n2 && self.level_list_eq(&u1, &u2)?
                }
                (KE::Proj(t1, i1, e1), KE::Proj(t2, i2, e2)) => {
                    t1 == t2 && i1 == i2 && self.def_eq(e1, e2, nd)?
                }
                _ => false,
            };
        Ok((self.check_def_eq_fuel(t, s, ta.len(), sa.len(), heq)?
            && self.args_def_eq(&ta, &sa, nd + 1)?)
            || self.try_eta_struct(t, s, nd)?
            || self.try_eta_struct(s, t, nd)?)
    }
    fn alpha_eq(&mut self, a: EId, b: EId, d: usize) -> KRes<bool> {
        self.step_depth(d)?;
        if a == b {
            return Ok(true);
        }
        let nd = d + 1;
        match (self.get(a).clone(), self.get(b).clone()) {
            (KE::BVar(x), KE::BVar(y)) | (KE::FVar(x), KE::FVar(y)) => Ok(x == y),
            (KE::Sort(x), KE::Sort(y)) => self.levels.is_eq(x, y),
            (KE::Const(n1, u1), KE::Const(n2, u2)) => Ok(n1 == n2 && self.level_list_eq(&u1, &u2)?),
            (KE::App(a1, b1), KE::App(a2, b2))
            | (KE::Lam(a1, b1), KE::Lam(a2, b2))
            | (KE::Pi(a1, b1), KE::Pi(a2, b2)) => {
                Ok(self.alpha_eq(a1, a2, nd)? && self.alpha_eq(b1, b2, nd)?)
            }
            (KE::Let(t1, v1, b1), KE::Let(t2, v2, b2)) => Ok(self.alpha_eq(t1, t2, nd)?
                && self.alpha_eq(v1, v2, nd)?
                && self.alpha_eq(b1, b2, nd)?),
            (KE::Nat(x), KE::Nat(y)) | (KE::Str(x), KE::Str(y)) => Ok(x == y),
            (KE::Proj(t1, i1, s1), KE::Proj(t2, i2, s2)) => {
                Ok(t1 == t2 && i1 == i2 && self.alpha_eq(s1, s2, nd)?)
            }
            _ => Ok(false),
        }
    }
    fn mentions(
        &mut self,
        root: EId,
        targets: &Set<u32>,
        ind_all: Option<&[u32]>,
        depth: usize,
    ) -> KRes<bool> {
        let (mut vis, mut wl) = (Set::new(), vec![(root, depth)]);
        while let Some((e, d)) = wl.pop() {
            self.check_depth(d)?;
            if !vis.insert(e) {
                continue;
            }
            self.consume_step()?;
            let nd = d + 1;
            match *self.get(e) {
                KE::Const(name, _) => {
                    let is_rec = ind_all.is_some_and(|ball| {
                        self.dag
                            .get_decl(name)
                            .and_then(|d| d.detail.as_rec())
                            .is_some_and(|(rall, _, _)| rall.iter().any(|r| ball.contains(r)))
                    });
                    if targets.contains(&name) || is_rec {
                        return Ok(true);
                    }
                }
                KE::Proj(tn, _, s) => {
                    if targets.contains(&tn) {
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
    fn mk_binders(&mut self, binders: &[IndB], mut body: EId, is_lam: bool) -> KRes<EId> {
        for &(fid, _, dom) in binders.iter().rev() {
            let abs = self.abs1(body, fid, 0)?;
            body = self.exprs.bind(is_lam, dom, abs)?;
        }
        Ok(body)
    }
    fn mk_pis(&mut self, tys: &[EId], mut body: EId) -> KRes<EId> {
        for &ty in tys.iter().rev() {
            body = self.alloc(KE::Pi(ty, body))?;
        }
        Ok(body)
    }
    fn run_decl_drv(
        &mut self,
        d: &ExportDecl,
        payload: DeclCheckPayload<'_>,
    ) -> Result<VerifiedDeclSummary, DriverCoreError> {
        let (nb, s) = check_decl_driver(
            self.budget(),
            self.levels.base_slice(),
            &self.levels.nodes,
            DeclCheckInput {
                decl_name: d.name,
                level_params_unique: true,
                level_params_len: d.level_params.len(),
                expr_level_params_valid: true,
                payload,
            },
        )?;
        self.steps = nb.steps;
        Ok(s)
    }
    fn run_decl(
        &mut self,
        d: &ExportDecl,
        payload: DeclCheckPayload<'_>,
    ) -> KRes<VerifiedDeclSummary> {
        self.run_decl_drv(d, payload).map_err(|e| self.map_drv(e))
    }
    fn levels_match_lps(&mut self, us: &[LId], lps: &[u32]) -> KRes<bool> {
        let exp = self.alloc_lps(lps)?;
        self.level_list_eq(us, &exp)
    }
    fn is_pinned_nested(&self, n: u32, nn: u64) -> bool {
        nn != 0 && self.dag.is_pinned_lean435_nested_decl(n)
    }
    fn check_param_tele(
        &mut self,
        mut cur: EId,
        params: &[IndB],
        check_sort: bool,
        code: &'static str,
    ) -> KRes<EId> {
        for &(_, pfv, pdom) in params {
            let (dom, body) = self.open_pi(cur, code, 0)?;
            if check_sort {
                self.ensure_sort(dom, 0)?;
            }
            req_k!(self.def_eq(dom, pdom, 0)?, code, "param");
            cur = self.inst1(body, pfv)?;
        }
        Ok(cur)
    }
    fn peel_pis(&mut self, mut cur: EId, args: &[EId], code: &'static str, d: usize) -> KRes<EId> {
        for &arg in args {
            let (_, body) = self.open_pi(cur, code, d)?;
            cur = self.inst1(body, arg)?;
        }
        Ok(cur)
    }
    fn push_binder(&mut self, ty: EId, bs: &mut Vec<IndB>, fvs: &mut Vec<EId>) -> KRes<EId> {
        let (fid, fv) = self.push_local(ty, None)?;
        bs.push((fid, fv, ty));
        fvs.push(fv);
        Ok(fv)
    }
    fn open_pis(
        &mut self,
        mut cur: EId,
        count: usize,
        ensure_sorts: bool,
        code: &'static str,
    ) -> KRes<(Vec<IndB>, Vec<EId>, EId)> {
        let (mut bs, mut fvs) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for _ in 0..count {
            let (dom, body) = self.open_pi(cur, code, 0)?;
            if ensure_sorts {
                self.ensure_sort(dom, 0)?;
            }
            let fv = self.push_binder(dom, &mut bs, &mut fvs)?;
            cur = self.inst1(body, fv)?;
        }
        Ok((bs, fvs, cur))
    }
    fn open_ind_params_lvl(
        &mut self,
        ind_decl: &ExportDecl,
        code: &'static str,
    ) -> KRes<(Vec<IndB>, Vec<EId>, LId)> {
        let DD::Ind {
            num_params,
            num_indices,
            all: _,
            ctors: _,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = ind_decl.detail
        else {
            return kfail(code, "not Ind");
        };
        let (np, ni) = (to_usize(num_params, code)?, to_usize(num_indices, code)?);
        req_k!(
            np.saturating_add(ni) <= self.limits.max_depth,
            code,
            "ind arity"
        );
        let root = self.imp_e(ind_decl.type_expr, 0)?;
        let (params, pfvs, cur) = self.open_pis(root, np, true, code)?;
        let lvl = self.saved(|c| {
            let (_, _, mut t) = c.open_pis(cur, ni, true, code)?;
            t = c.whnf(t, 0)?;
            match *c.get(t) {
                KE::Sort(u) => Ok(u),
                _ => kfail(code, "ind Sort"),
            }
        })?;
        Ok((params, pfvs, lvl))
    }
    fn req_quot_c(&mut self, nm: &str, ek: QuotKind, u: LId) -> KRes<EId> {
        let qnm = self.dag.lookup_dotted_view(nm).kmap(E_QUOT, "no Quot")?;
        let ok = self
            .dag
            .get_decl(qnm)
            .is_some_and(|qd| matches!(qd.detail, DD::Quot { quot_kind } if quot_kind == ek));
        req_k!(ok, E_QUOT, "bad Quot");
        self.cnst(qnm, vec![u])
    }
    fn check_quot_decl(&mut self, decl: &ExportDecl, qk: QuotKind, ty_k: EId) -> KRes<()> {
        let e = E_QUOT;
        check_quot_decl_header_and_arity(
            qk.tag(),
            self.dag.name_matches_dotted(decl.name, qk.expected_name()),
            decl.level_params.len(),
            decl.value_expr.is_some(),
        )
        .kmap(e, "bad Quot")?;
        self.ensure_sort(ty_k, 0)?;
        let (prop, u) = (self.sort(LId(0))?, self.levels.param(decl.level_params[0])?);
        let su = self.sort(u)?;
        let mut b = [EId(0); 5];
        for i in 0..5 {
            b[i] = self.alloc(KE::BVar(i as u32))?;
        }
        let [b0, b1, b2, b3, b4] = b;
        let r_ty = self.mk_pis(&[b0, b1], prop)?;
        let exp_ty = match qk {
            QuotKind::Type => self.mk_pis(&[su, r_ty], su)?,
            QuotKind::Ctor => {
                let qc = self.req_quot_c("Quot", QuotKind::Type, u)?;
                let r = self.apps(qc, &[b2, b1])?;
                self.mk_pis(&[su, r_ty, b1], r)?
            }
            QuotKind::Lift => {
                let qc = self.req_quot_c("Quot", QuotKind::Type, u)?;
                let eq_nm = self.dag.lookup_dotted_view("Eq").kmap(e, "no Eq")?;
                let eq = self.get_ind(eq_nm, e)?;
                let rnm = validate_quot_eq_single_ctor(eq.ctors).kmap(e, "Eq ctor")?;
                let refl = self.get_ctor_opt(rnm).kmap(e, "Eq.refl")?;
                req_k!(
                    eq.decl.value_expr.is_none()
                        && eq.decl.level_params.len() == 1
                        && eq.np == 2
                        && eq.ni == 1
                        && eq.all == [eq_nm]
                        && !eq.rec
                        && !eq.refl
                        && eq.nn == 0
                        && self.dag.name_matches_dotted(rnm, "Eq.refl")
                        && refl.decl.value_expr.is_none()
                        && refl.decl.level_params.len() == 1
                        && refl.ind == eq_nm
                        && refl.cidx == 0
                        && refl.np == 2
                        && refl.nf == 0,
                    e,
                    "bad Eq"
                );
                let (etk, ueq, rtk, ur) = (
                    self.imp_e(eq.decl.type_expr, 0)?,
                    self.levels.param(eq.decl.level_params[0])?,
                    self.imp_e(refl.decl.type_expr, 0)?,
                    self.levels.param(refl.decl.level_params[0])?,
                );
                let (sueq, sur, era) = (
                    self.sort(ueq)?,
                    self.sort(ur)?,
                    self.cnst_apps(eq_nm, vec![ur], &[b1, b0, b0])?,
                );
                let (exp_eq, exp_r) = (
                    self.mk_pis(&[sueq, b0, b1], prop)?,
                    self.mk_pis(&[sur, b0], era)?,
                );
                req_k!(
                    self.alpha_eq(etk, exp_eq, 0)? && self.alpha_eq(rtk, exp_r, 0)?,
                    e,
                    "Eq ty"
                );
                let vl = self.levels.param(decl.level_params[1])?;
                let (sv, fty, rab, fa, fb) = (
                    self.sort(vl)?,
                    self.mk_pis(&[b2], b1)?,
                    self.apps(b4, &[b1, b0])?,
                    self.app(b3, b2)?,
                    self.app(b3, b1)?,
                );
                let eqf = self.cnst_apps(eq_nm, vec![vl], &[b4, fa, fb])?;
                let (hty, qty) = (self.mk_pis(&[b3, b4, rab], eqf)?, self.apps(qc, &[b4, b3])?);
                self.mk_pis(&[su, r_ty, sv, fty, hty, qty], b3)?
            }
            QuotKind::Ind => {
                let qc = self.req_quot_c("Quot", QuotKind::Type, u)?;
                let qmc = self.req_quot_c("Quot.mk", QuotKind::Ctor, u)?;
                let (q10, qma, q32, bq) = (
                    self.apps(qc, &[b1, b0])?,
                    self.apps(qmc, &[b3, b2, b0])?,
                    self.apps(qc, &[b3, b2])?,
                    self.app(b2, b0)?,
                );
                let (bty, bqm) = (self.mk_pis(&[q10], prop)?, self.app(b1, qma)?);
                let mty = self.mk_pis(&[b2], bqm)?;
                self.mk_pis(&[su, r_ty, bty, mty, q32], bq)?
            }
        };
        req_k!(self.alpha_eq(ty_k, exp_ty, 0)?, e, "quot ty");
        Ok(())
    }
    fn ctor_mentions_ind(&mut self, c: &CtorRef<'_>, iall: &Set<u32>) -> KRes<bool> {
        self.saved(|ch| {
            let cur = ch.imp_e(c.decl.type_expr, 0)?;
            let np = usize::try_from(c.np).unwrap_or(0).min(ch.limits.max_depth);
            let Ok((_, _, cur)) = ch.open_pis(cur, np, false, E_REC) else {
                return Ok(false);
            };
            let nf = usize::try_from(c.nf).unwrap_or(0).min(ch.limits.max_depth);
            let Ok((fs, _, _)) = ch.open_pis(cur, nf, false, E_REC) else {
                return Ok(false);
            };
            for &(_, _, fty) in &fs {
                let wf = ch.whnf(fty, 0)?;
                if ch.mentions(wf, iall, None, 0)? {
                    return Ok(true);
                }
            }
            Ok(false)
        })
    }
    fn collect_block_sibs(&self, sib: u32, excl: Option<&Set<u32>>, out: &mut Set<u32>) {
        if let Some(s) = self.get_ind_opt(sib) {
            out.extend(s.ctors.iter().copied());
        }
        if let Some(ms) = self.dag.inductive_siblings_view(sib) {
            out.extend(
                ms.iter()
                    .copied()
                    .filter(|m| excl.is_none_or(|x| !x.contains(m))),
            );
        }
    }
    fn check_ind_decl(&mut self, decl: &ExportDecl, ty_k: EId) -> KRes<VerifiedDeclSummary> {
        let e = E_IND;
        let DD::Ind {
            num_params: np,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec,
            is_reflexive: _,
            num_nested: nn,
        } = decl.detail
        else {
            return kfail(e, "not Ind");
        };
        let (is_delta, is_pin) = (
            self.is_delta_decl(decl.name),
            self.is_pinned_nested(decl.name, nn),
        );
        validate_ind_all_mutual_scc(
            decl.name,
            all,
            decl.value_expr.is_some(),
            nn,
            is_rec,
            is_delta,
            is_pin,
        )
        .kmap(e, "ind SCC")?;
        let (mut block_names, mut sib_match, mut seen, mut has_rec) =
            (Set::new(), true, Set::new(), false);
        for &sib in all {
            block_names.insert(sib);
            let s = self.get_ind(sib, e)?;
            let sp = self.is_pinned_nested(sib, s.nn);
            sib_match &= s.rec == is_rec;
            req_k!(
                s.decl.level_params == decl.level_params
                    && s.np == np
                    && s.all == all.as_slice()
                    && s.nn == nn
                    && verify_nested_inductive_admission(
                        s.nn,
                        s.rec,
                        self.is_delta_decl(sib),
                        sp,
                        sp
                    )
                    .is_ok(),
                e,
                "sib"
            );
            self.collect_block_sibs(sib, None, &mut block_names);
        }
        req_k!(
            !self.mentions(ty_k, &block_names, Some(all), 0)?,
            e,
            "self ref"
        );
        self.ensure_sort(ty_k, 0)?;
        self.saved(|ch| {
            let (params, _, ilvl) = ch.open_ind_params_lvl(decl, e)?;
            for &sib in all.iter().filter(|&&s| s != decl.name) {
                let s = ch.get_ind(sib, e)?;
                let ni = to_usize(s.ni, e)?;
                ch.saved(|c2| {
                    let sr = c2.imp_e(s.decl.type_expr, 0)?;
                    let sc = c2.check_param_tele(sr, &params, false, e)?;
                    let (_, _, mut t) = c2.open_pis(sc, ni, false, e)?;
                    t = c2.whnf(t, 0)?;
                    match *c2.exprs.get(t) {
                        KE::Sort(su) if c2.levels.is_eq(su, ilvl)? => Ok(()),
                        _ => kfail(e, "sib sort"),
                    }
                })?;
            }
            Ok(())
        })?;
        for (i, &cn) in ctors.iter().enumerate() {
            let c = self.get_ctor_opt(cn).kmap(e, "ctor")?;
            req_k!(
                seen.insert(cn)
                    && c.ind == decl.name
                    && c.cidx == i as u64
                    && c.np == np
                    && c.decl.level_params == decl.level_params,
                e,
                "ctor meta"
            );
        }
        if sib_match && is_rec && nn == 0 {
            let iall: Set<u32> = all.iter().copied().collect();
            'scan: for &sib in all {
                for &cn in self.get_ind_opt(sib).map_or(&[][..], |s| s.ctors) {
                    if let Some(c) = self.get_ctor_opt(cn) {
                        if self.ctor_mentions_ind(&c, &iall)? {
                            has_rec = true;
                            break 'scan;
                        }
                    }
                }
            }
        }
        let vrec =
            VerifiedIndRecMetadata::verify(is_rec, sib_match, nn != 0, has_rec).kmap(e, "isRec")?;
        self.run_decl(
            decl,
            DeclCheckPayload::Ind {
                self_name: decl.name,
                all,
                has_value_expr: decl.value_expr.is_some(),
                num_nested: nn,
                is_rec: vrec.is_rec(),
                is_delta_decl: is_delta,
                is_pinned_nested: is_pin,
                ty_is_sort: true,
            },
        )
    }
    fn check_strict_pos(
        &mut self,
        fty: EId,
        ind_block: &Set<u32>,
        pfvs: &[EId],
        ind_lps: &[u32],
        d: usize,
    ) -> KRes<bool> {
        let e = E_CTOR;
        self.check_budget(d)?;
        let nd = d + 1;
        let Some(w) = (if self.mentions(fty, ind_block, None, 0)? {
            let w = self.whnf(fty, nd)?;
            self.mentions(w, ind_block, None, 0)?.then_some(w)
        } else {
            None
        }) else {
            return Ok(
                check_strictly_positive_step(StrictPosOccurrence::NoIndMention).unwrap_or(false),
            );
        };
        if let KE::Pi(dom, body) = *self.get(w) {
            let dm = self.mentions(dom, ind_block, None, 0)?;
            check_strictly_positive_step(StrictPosOccurrence::ForallArrow {
                dom_mentions_ind: dm,
            })
            .kmap(e, "non-pos arrow")?;
            return self.with_local(dom, None, |c, _, fv| {
                let op = c.inst1(body, fv)?;
                c.check_strict_pos(op, ind_block, pfvs, ind_lps, nd)
            });
        }
        let (head, args) = self.decomp(w);
        let KE::Const(iname, us) = self.get(head).clone() else {
            return kfail(e, "non-pos head");
        };
        req_k!(ind_block.contains(&iname), e, "non-pos Ind");
        let tgt = self.get_ind(iname, e)?;
        let all_us = self.levels_match_lps(&us, ind_lps)?;
        let all_p = args.len() >= pfvs.len()
            && (pfvs.len() as u64) == tgt.np
            && self.args_def_eq(&args[..pfvs.len()], pfvs, nd)?;
        let mut any_i = false;
        for &a in args.get(pfvs.len()..).unwrap_or(&[]) {
            if self.mentions(a, ind_block, None, 0)? {
                any_i = true;
                break;
            }
        }
        check_strictly_positive_step(StrictPosOccurrence::AppliedHead {
            head_is_const: true,
            head_in_ind_all: true,
            us_len: us.len(),
            ind_lps_len: ind_lps.len(),
            all_us_eq_params: all_us,
            args_len: args.len(),
            target_num_params: tgt.np,
            target_num_indices: tgt.ni,
            param_fvs_len: pfvs.len(),
            all_params_def_eq: all_p,
            any_index_mentions_ind: any_i,
        })
        .kmap(e, "strict pos")
    }
    fn check_ctor_decl(&mut self, decl: &ExportDecl, ty_k: EId) -> KRes<VerifiedDeclSummary> {
        let e = E_CTOR;
        let (induct, cidx, np, nfields) = decl.detail.as_ctor().kmap(e, "not Ctor")?;
        let ind = self.get_ind(induct, e)?;
        let (cpin, ipin, is_delta) = (
            self.is_pinned_nested(decl.name, ind.nn),
            self.is_pinned_nested(induct, ind.nn),
            self.is_delta_decl(decl.name),
        );
        let (nf, is_pin_nested) = validate_ctor_telescope_and_metadata(
            decl.value_expr.is_some(),
            decl.name,
            cidx,
            np,
            nfields,
            &decl.level_params,
            ind.np,
            ind.ctors,
            &ind.decl.level_params,
            ind.rec,
            self.limits.max_depth,
            ind.nn,
            is_delta,
            cpin,
            ipin,
        )
        .kmap(e, "ctor meta")?;
        let (iblock, mut forb): (Set<u32>, Set<u32>) =
            (ind.all.iter().copied().collect(), Set::from([decl.name]));
        for &sib in ind.all {
            self.collect_block_sibs(sib, Some(&iblock), &mut forb);
        }
        req_k!(
            !self.mentions(ty_k, &forb, Some(ind.all), 0)?,
            e,
            "self ref"
        );
        self.ensure_sort(ty_k, 0)?;
        self.saved(|ch| {
            let (ip, pfvs, ilvl) = ch.open_ind_params_lvl(ind.decl, e)?;
            let (iprop, mut cur) = (
                ch.levels.is_zero(ilvl)?,
                ch.check_param_tele(ty_k, &ip, true, e)?,
            );
            for _ in 0..nf {
                let (fty, body) = ch.open_pi(cur, e, 0)?;
                let fs = ch.ensure_sort(fty, 0)?;
                req_k!(iprop || ch.levels.is_leq(fs, ilvl, 0, 0)?, e, "field univ");
                req_k!(
                    !(is_pin_nested
                        || ch.check_strict_pos(fty, &iblock, &pfvs, &ind.decl.level_params, 0)?)
                        || ind.rec,
                    e,
                    "non-rec Ind"
                );
                let (_, fv) = ch.push_local(fty, None)?;
                cur = ch.inst1(body, fv)?;
            }
            let (rh, ra) = ch.whnf_app(cur, 0)?;
            let KE::Const(rnm, rus) = ch.get(rh).clone() else {
                return kfail(e, "ctor ret");
            };
            req_k!(
                rnm == induct
                    && ch.levels_match_lps(&rus, &ind.decl.level_params)?
                    && ra.len() == pfvs.len().saturating_add(ind.ni as usize),
                e,
                "ctor ret"
            );
            req_k!(
                ch.args_def_eq(&ra[..pfvs.len()], &pfvs, 0)?,
                e,
                "ctor param"
            );
            for &ia in &ra[pfvs.len()..] {
                req_k!(!ch.mentions(ia, &iblock, None, 0)?, e, "ctor idx");
            }
            Ok(())
        })?;
        self.run_decl(
            decl,
            DeclCheckPayload::Ctor {
                has_value_expr: decl.value_expr.is_some(),
                ctor_name: decl.name,
                cidx,
                ctor_num_params: np,
                ctor_num_fields: nfields,
                ctor_lps: &decl.level_params,
                ind_num_params: ind.np,
                ind_ctors: ind.ctors,
                ind_lps: &ind.decl.level_params,
                ind_is_rec: ind.rec,
                max_depth: self.limits.max_depth,
                num_nested: ind.nn,
                is_delta_decl: is_delta,
                ctor_pinned_nested: cpin,
                ind_pinned_nested: ipin,
                ty_is_sort: true,
                strict_positivity_ok: true,
            },
        )
    }
    fn ind_subsingleton_elim(&mut self, ind: &IndRef<'a>) -> KRes<bool> {
        if ind.all.len() != 1 || ind.nn != 0 || ind.ctors.len() > 1 {
            return Ok(false);
        }
        let Some(&c0) = ind.ctors.first() else {
            return Ok(true);
        };
        let Some(c) = self.get_ctor_opt(c0) else {
            return Ok(false);
        };
        if c.nf == 0 {
            return Ok(true);
        }
        self.saved(|ch| {
            let (ip, pfvs, _) = ch.open_ind_params_lvl(ind.decl, E_REC)?;
            let cr = ch.imp_e(c.decl.type_expr, 0)?;
            let Ok(cur) = ch.peel_pis(cr, &pfvs, E_REC, 0) else {
                return Ok(false);
            };
            let nf = usize::try_from(c.nf).unwrap_or(usize::MAX);
            let Ok((fs, _, cur)) = ch.open_pis(cur, nf, false, E_REC) else {
                return Ok(false);
            };
            let (_, ra) = ch.whnf_app(cur, 0)?;
            let ridx = ra.get(ip.len()..).unwrap_or(&[]);
            for &(fid, _, fty) in &fs {
                if !ch.is_prop_type(fty, 0)?
                    && !ridx
                        .iter()
                        .any(|&a| matches!(*ch.get(a), KE::FVar(id) if id == fid))
                {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }
    fn open_rec_ctor_fields(&mut self, cnm: u32, pfvs: &[EId]) -> KRes<(Vec<IndB>, Vec<EId>, EId)> {
        let c = self.get_ctor_opt(cnm).kmap(E_REC, "rec ctor")?;
        let nf = to_usize(c.nf, E_REC)?;
        let cc = self.imp_e(c.decl.type_expr, 0)?;
        let cc = self.peel_pis(cc, pfvs, E_REC, 0)?;
        self.open_pis(cc, nf, false, E_REC)
    }
    fn collect_rec_ihs<T>(
        &mut self,
        fb: &[IndB],
        iblock: &Set<u32>,
        plen: usize,
        mut build: impl FnMut(&mut Self, &[IndB], u32, &[EId], EId) -> KRes<T>,
    ) -> KRes<Vec<T>> {
        let mut out = Vec::new();
        for &(_, fv, fty) in fb {
            if !self.mentions(fty, iblock, None, 0)? {
                continue;
            }
            out.push(self.saved(|c3| {
                let (mut ex, mut efvs, mut cur) = (Vec::new(), Vec::new(), fty);
                loop {
                    cur = c3.whnf(cur, 0)?;
                    let KE::Pi(dom, body) = *c3.get(cur) else {
                        break;
                    };
                    let lf = c3.push_binder(dom, &mut ex, &mut efvs)?;
                    cur = c3.inst1(body, lf)?;
                }
                let (fh, fa) = c3.decomp(cur);
                let KE::Const(rin, _) = *c3.get(fh) else {
                    return kfail(E_REC, "rec field");
                };
                let af = c3.apps(fv, &efvs)?;
                let idxs = fa.get(plen..).kmap(E_REC, "rec field")?;
                build(c3, &ex, rin, idxs, af)
            })?);
        }
        Ok(out)
    }
    fn build_ind_major_pi(
        &mut self,
        id: &ExportDecl,
        inm: u32,
        nidx: u64,
        ilps: &[LId],
        pfvs: &[EId],
        rf: impl FnOnce(&mut Self, &[EId], EId) -> KRes<EId>,
    ) -> KRes<EId> {
        self.saved(|c2| {
            let cur = c2.imp_e(id.type_expr, 0)?;
            let cur = c2.peel_pis(cur, pfvs, E_REC, 0)?;
            let (mut tail, ifvs, _) = c2.open_pis(cur, to_usize(nidx, E_REC)?, false, E_REC)?;
            let ip = c2.cnst_apps(inm, ilps.to_vec(), pfvs)?;
            let mty = c2.apps(ip, &ifvs)?;
            let (mid, mfv) = c2.push_local(mty, None)?;
            let ret = rf(c2, &ifvs, mfv)?;
            tail.push((mid, mfv, mty));
            c2.mk_binders(&tail, ret, false)
        })
    }
    fn check_rec_decl(
        &mut self,
        decl: &ExportDecl,
        ty_k: EId,
        allowed_lps: &Set<u32>,
    ) -> KRes<VerifiedDeclSummary> {
        let e = E_REC;
        req_k!(decl.value_expr.is_none(), e, "rec val");
        let DD::Rec {
            ref all,
            num_params: np,
            num_indices: ni,
            num_motives: nm,
            num_minors: nmin,
            ref rules,
            k,
        } = decl.detail
        else {
            return kfail(e, "not Rec");
        };
        req_k!(!all.is_empty(), e, "rec all");
        let (rpin, ppin) = (
            self.dag.is_pinned_lean435_nested_decl(decl.name),
            self.dag.is_pinned_lean435_nested_decl(all[0]),
        );
        if rpin
            && ppin
            && verify_nested_inductive_admission(1, true, self.is_delta_decl(decl.name), rpin, ppin)
                .is_ok()
        {
            self.ensure_sort(ty_k, 0)?;
            for r in rules {
                self.validate_expr_lps(r.rhs, allowed_lps)?;
                let rk = self.imp_e(r.rhs, 0)?;
                self.infer(rk, true, 0)?;
            }
            self.check_budget(0)?;
            return Ok(VerifiedDeclSummary {
                name: decl.name,
                kind: DriverDeclKind::Rec,
                permitted_axiom_bit: 0,
                is_monomorphic: decl.level_params.is_empty(),
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            });
        }
        let rns = self.disp(decl.name);
        let tidx = all
            .iter()
            .position(|&nm| rns == format!("{}.rec", self.disp(nm)))
            .kmap(e, "rec name")?;
        let (tinm, mut tmin) = (all[tidx], 0u64);
        let tgt = self.get_ind(tinm, e)?;
        req_k!(tgt.nn == 0 && tgt.all == all.as_slice(), e, "rec all");
        for &snm in all {
            let s = self.get_ind(snm, e)?;
            req_k!(s.np == tgt.np && s.nn == 0, e, "rec sib");
            tmin = tmin.saturating_add(s.ctors.len() as u64);
        }
        let ilvl = self.saved(|c| Ok(c.open_ind_params_lvl(tgt.decl, e)?.2))?;
        let (iprop, idnz, sub_ok, k_single) = (
            self.levels.is_zero(ilvl)?,
            self.levels.is_nz(ilvl, 0),
            self.ind_subsingleton_elim(&tgt)?,
            tgt.ctors.len() == 1 && self.get_ctor_opt(tgt.ctors[0]).is_some_and(|c| c.nf == 0),
        );
        let vk = VerifiedRecKFlag::verify(iprop, all.len(), tgt.ctors.len(), k_single, k)
            .kmap(e, "k flag")?;
        let rinp = RecTelescopeInput {
            has_value_expr: decl.value_expr.is_some(),
            all_len: all.len(),
            num_params: np,
            ind_num_params: tgt.np,
            num_indices: ni,
            ind_num_indices: tgt.ni,
            num_motives: nm,
            num_minors: nmin,
            total_minors: tmin,
            rules_len: rules.len(),
            target_ctors_len: tgt.ctors.len(),
            ind_is_prop: iprop,
            can_large_elim: idnz || sub_ok,
            k_flag: vk.k_flag(),
            k_single_ctor_zero_fields: k_single,
        };
        let emode =
            validate_rec_telescope_and_elim(rinp, &decl.level_params, &tgt.decl.level_params)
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
        let vle = VerifiedLargeElimProof::verify(
            !idnz,
            matches!(emode, RecElimMode::PropOnly),
            all.len(),
            tgt.ctors.len(),
            sub_ok,
        )
        .kmap(E_PELIM, "large elim")?;
        let elvl = if vle.elim_into_prop() {
            LId(0)
        } else {
            self.levels.param(decl.level_params[0])?
        };
        for (
            &ec,
            &ExportRecRule {
                ctor,
                nfields,
                rhs: _,
            },
        ) in tgt.ctors.iter().zip(rules)
        {
            req_k!(
                ctor == ec && self.get_ctor_opt(ctor).kmap(e, "rule")?.nf == nfields,
                e,
                "rec rule"
            );
        }
        self.ensure_sort(ty_k, 0)?;
        let (ilpsk, rlpsk, iblock) = (
            self.alloc_lps(&tgt.decl.level_params)?,
            self.alloc_lps(&decl.level_params)?,
            all.iter().copied().collect::<Set<u32>>(),
        );
        let (exp_ty, exp_rhss) = self.saved(|ch| {
            let (pb, pfvs, _) = ch.open_ind_params_lvl(tgt.decl, e)?;
            let (mut mb, mut mfvs, es, mut mnb, mut mnfvs, mut tspecs) = (
                Vec::with_capacity(all.len()),
                Vec::with_capacity(all.len()),
                ch.sort(elvl)?,
                Vec::new(),
                Vec::new(),
                Vec::with_capacity(tgt.ctors.len()),
            );
            for &snm in all {
                let s = ch.get_ind(snm, e)?;
                let mt =
                    ch.build_ind_major_pi(s.decl, snm, s.ni, &ilpsk, &pfvs, |_, _, _| Ok(es))?;
                ch.push_binder(mt, &mut mb, &mut mfvs)?;
            }
            for (sidx, &snm) in all.iter().enumerate() {
                for &cnm in ch.get_ind(snm, e)?.ctors {
                    let mty = ch.saved(|c2| {
                        let (fb, ffvs, cc) = c2.open_rec_ctor_fields(cnm, &pfvs)?;
                        let ihts = c2.collect_rec_ihs(
                            &fb,
                            &iblock,
                            pfvs.len(),
                            |c3, ex, rin, ridx, af| {
                                let mi = all.iter().position(|&a| a == rin).kmap(e, "rec OOB")?;
                                let b = c3.apps1(mfvs[mi], ridx, af)?;
                                c3.mk_binders(ex, b, false)
                            },
                        )?;
                        let mut ihb = Vec::with_capacity(ihts.len());
                        for iht in ihts {
                            let (iid, ifv) = c2.push_local(iht, None)?;
                            ihb.push((iid, ifv, iht));
                        }
                        let (_, ra) = c2.whnf_app(cc, 0)?;
                        let ridx = ra.get(pfvs.len()..).kmap(e, "ctor ret")?;
                        let cp = c2.cnst_apps(cnm, ilpsk.clone(), &pfvs)?;
                        let ca = c2.apps(cp, &ffvs)?;
                        let mr = c2.apps1(mfvs[sidx], ridx, ca)?;
                        let wih = c2.mk_binders(&ihb, mr, false)?;
                        c2.mk_binders(&fb, wih, false)
                    })?;
                    let fv = ch.push_binder(mty, &mut mnb, &mut mnfvs)?;
                    if sidx == tidx {
                        tspecs.push((fv, cnm));
                    }
                }
            }
            let suf =
                ch.build_ind_major_pi(tgt.decl, tinm, tgt.ni, &ilpsk, &pfvs, |c2, idxs, mfv| {
                    c2.apps1(mfvs[tidx], idxs, mfv)
                })?;
            let pref: Vec<IndB> = pb.iter().chain(&mb).chain(&mnb).copied().collect();
            let ety = ch.mk_binders(&pref, suf, false)?;
            let erhs = tspecs
                .iter()
                .map(|&(mfv, cnm)| {
                    let inner = ch.saved(|c2| {
                        let (fb, ffvs, _) = c2.open_rec_ctor_fields(cnm, &pfvs)?;
                        let iht = c2.collect_rec_ihs(
                            &fb,
                            &iblock,
                            pfvs.len(),
                            |c3, ex, rin, ridx, af| {
                                let rcn = if rin == tinm {
                                    decl.name
                                } else {
                                    c3.dag
                                        .lookup_dotted_view(&format!("{}.rec", c3.disp(rin)))
                                        .kmap(e, "no sib rec")?
                                };
                                let mut rc = c3.cnst(rcn, rlpsk.clone())?;
                                for sl in [&pfvs[..], &mfvs[..], &mnfvs[..], ridx] {
                                    rc = c3.apps(rc, sl)?;
                                }
                                let rc = c3.app(rc, af)?;
                                c3.mk_binders(ex, rc, true)
                            },
                        )?;
                        let ba = c2.apps(mfv, &ffvs)?;
                        let ba = c2.apps(ba, &iht)?;
                        c2.mk_binders(&fb, ba, true)
                    })?;
                    ch.mk_binders(&pref, inner, true)
                })
                .collect::<KRes<Vec<_>>>()?;
            Ok((ety, erhs))
        })?;
        req_k!(self.def_eq(ty_k, exp_ty, 0)?, e, "rec ty");
        let pmc = np.saturating_add(nm).saturating_add(nmin) as usize;
        for (rule, &erhs) in rules.iter().zip(&exp_rhss) {
            self.validate_expr_lps(rule.rhs, allowed_lps)?;
            let rk = self.imp_e(rule.rhs, 0)?;
            self.infer(rk, true, 0)?;
            req_k!(self.def_eq(rk, erhs, 0)?, e, "rec rhs");
            let lam_ok = self.saved(|ch| {
                let (mut ca, mut ce) = (rk, erhs);
                for _ in 0..pmc.saturating_add(rule.nfields as usize) {
                    let (&KE::Lam(t1, b1), &KE::Lam(t2, b2)) = (ch.get(ca), ch.get(ce)) else {
                        return Ok(false);
                    };
                    if !ch.def_eq(t1, t2, 0)? {
                        return Ok(false);
                    }
                    let (_, fv) = ch.push_local(t1, None)?;
                    (ca, ce) = (ch.inst1(b1, fv)?, ch.inst1(b2, fv)?);
                }
                ch.alpha_eq(ca, ce, 0)
            })?;
            req_k!(lam_ok, e, "rec alpha");
        }
        self.run_decl(
            decl,
            DeclCheckPayload::Rec {
                inp: rinp,
                rec_lps: &decl.level_params,
                ind_lps: &tgt.decl.level_params,
                ty_is_sort: true,
                rules_verified: true,
            },
        )
    }
    fn check_decl(&mut self, decl: &ExportDecl) -> KRes<VerifiedDeclSummary> {
        use DeclCheckPayload as P;
        use DriverCoreError as DE;
        for m in &mut self.decl_caches {
            m.clear();
        }
        self.deq_cache.clear();
        let lpc = check_export_dag_level_param_count_and_unique(
            &decl.level_params,
            self.limits.max_depth.max(MAX_NOSTD_EXPR_DEPTH),
        )
        .kmap(E_ULP, "bad lps")?;
        let allowed: Set<u32> = decl.level_params[..lpc].iter().copied().collect();
        self.validate_expr_lps(decl.type_expr, &allowed)?;
        if let Some(v) = decl.value_expr {
            self.validate_expr_lps(v, &allowed)?;
        }
        let ty_k = self.imp_e(decl.type_expr, 0)?;
        match decl.kind {
            DK::Axiom => {
                let (den, anm) = (self.ax_code(), self.disp(decl.name));
                let dig = self
                    .dag
                    .compute_transitive_decl_digest_by_id(decl.name)
                    .map_err(|e| kerr(den, e.message))?;
                self.ensure_sort(ty_k, 0)?;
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
                self.run_decl_drv(
                    decl,
                    P::Axiom {
                        ax_name_bytes: vax.name().as_bytes(),
                        actual_digest: vax.digest(),
                        ty_is_sort: true,
                    },
                )
                .map_err(|e| match e {
                    DE::ForgedAxiomDigest | DE::ForbiddenAxiom => kerr(den, "bad ax"),
                    o => self.map_drv(o),
                })
            }
            DK::Thm | DK::Def | DK::Opaque => {
                let tl = self.ensure_sort(ty_k, 0)?;
                if decl.kind == DK::Thm {
                    req_k!(self.levels.is_zero(tl)?, E_TNP, "not Prop");
                }
                let vk = self.imp_e(decl.value_expr.kmap(E_TY, "no val")?, 0)?;
                let vt = self.infer(vk, true, 0)?;
                let eq = self.def_eq(vt, ty_k, 0)?;
                let pay = match decl.kind {
                    DK::Thm => P::Thm {
                        ty_is_sort: true,
                        ty_sort_level: tl.0,
                        level_fuel: 256,
                        has_value_expr: true,
                        val_ty_def_eq_ty: eq,
                    },
                    DK::Opaque => P::Opaque {
                        ty_is_sort: true,
                        has_value_expr: true,
                        val_ty_def_eq_ty: eq,
                    },
                    _ => P::Def {
                        ty_is_sort: true,
                        has_value_expr: true,
                        val_ty_def_eq_ty: eq,
                    },
                };
                self.run_decl_drv(decl, pay).map_err(|e| match e {
                    DE::TheoremNotProp => kerr(E_TNP, "not Prop"),
                    DE::TypeMismatch => kerr(E_TY, "val mismatch"),
                    o => self.map_drv(o),
                })
            }
            DK::Quot => {
                let DD::Quot { quot_kind } = decl.detail else {
                    return kfail(E_QUOT, "not Quot");
                };
                self.check_quot_decl(decl, quot_kind, ty_k)?;
                let dqk = match quot_kind {
                    QuotKind::Type => DriverQuotKind::Type,
                    QuotKind::Ctor => DriverQuotKind::Ctor,
                    QuotKind::Lift => DriverQuotKind::Lift,
                    QuotKind::Ind => DriverQuotKind::Ind,
                };
                self.run_decl(
                    decl,
                    P::Quot {
                        quot_kind: dqk,
                        has_value_expr: decl.value_expr.is_some(),
                        quot_eq_single_ctor_valid: true,
                        ty_is_sort: true,
                        quot_shape_valid: true,
                    },
                )
            }
            DK::Ind => self.check_ind_decl(decl, ty_k),
            DK::Ctor => self.check_ctor_decl(decl, ty_k),
            DK::Rec => self.check_rec_decl(decl, ty_k, &allowed),
        }
    }
    fn check_decl_with_ctx(&mut self, decl: &ExportDecl, scope: &str) -> KRes<VerifiedDeclSummary> {
        self.check_decl(decl).map_err(|mut e| {
            e.message = format!(
                "in {scope} `{}` ({}): {}",
                self.disp(decl.name),
                decl.kind.as_str(),
                e.message
            );
            e
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Unvisited,
    Visiting,
    Visited,
}

pub(super) fn push_decl_detail_edges(
    detail: &ExportDeclDetail,
    decls: &mut Vec<u32>,
    exprs: &mut Vec<u64>,
) {
    if let Some((_, all, ctors, _)) = detail.as_ind() {
        decls.extend(all.iter().chain(ctors).copied());
    } else if let Some((induct, _, _, _)) = detail.as_ctor() {
        decls.push(induct);
    } else if let Some((all, _, rules)) = detail.as_rec() {
        decls.extend(all.iter().copied());
        for &ExportRecRule {
            ctor,
            nfields: _,
            rhs,
        } in rules
        {
            decls.push(ctor);
            exprs.push(rhs);
        }
    }
}

pub(super) fn collect_scc_block_deps<E: AstEnvView + ?Sized>(
    env: &E,
    rep: u32,
    rep_of: &Map<u32, u32>,
    bm: &Map<u32, Vec<u32>>,
    skip_dep: impl Fn(u32) -> bool,
    has_local: impl Fn(u32) -> bool,
    require_all_ind: bool,
) -> KRes<Vec<u32>> {
    let ms = bm.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
    let is_im = |m: u32| {
        env.get_decl_view(m)
            .is_some_and(|d| matches!(d.kind, DK::Ind | DK::Ctor | DK::Rec))
    };
    let is_ind = !ms.is_empty()
        && if require_all_ind {
            ms.iter().all(|&m| is_im(m))
        } else {
            ms.iter().any(|&m| is_im(m))
        };
    let (mut raw, mut extra_d, mut extra_e) = (Set::new(), Vec::new(), Vec::new());
    for &m in &ms {
        let decl = env.get_decl_view(m).kmap(E_UNK, "decl missing")?;
        extra_e.push(decl.type_expr);
        extra_e.extend(decl.value_expr);
        push_decl_detail_edges(&decl.detail, &mut extra_d, &mut extra_e);
    }
    raw.extend(extra_d);
    for e in extra_e {
        collect_expr_deps_in_env(env, e, true, &mut raw).map_err(|err| kerr(E_UNK, err.message))?;
    }
    let (mut dr, mut seen) = (Vec::with_capacity(raw.len()), Set::new());
    for dep in raw {
        if skip_dep(dep) {
            continue;
        }
        req_k!(has_local(dep), E_UNK, "undecl dep");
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
    max_decls: usize,
    mut collect_deps: F,
    disp: D,
) -> KRes<Vec<Vec<u32>>> {
    let (mut st, mut out, mut tot) = (Map::new(), Vec::new(), 0usize);
    for &rn in roots {
        let rr = *rep_of.get(&rn).unwrap_or(&rn);
        if st.get(&rr).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited {
            continue;
        }
        let rdeps = collect_deps(rr)?;
        st.insert(rr, VisitState::Visiting);
        let mut stk = vec![(rr, rdeps, 0usize)];
        while let Some((rep, deps, next)) = stk.last_mut() {
            if *next < deps.len() {
                let nr = deps[*next];
                *next += 1;
                match st.get(&nr).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue,
                    VisitState::Visiting => return kfail(E_CYC, format!("cyclic `{}`", disp(nr))),
                    VisitState::Unvisited => {
                        let nd = collect_deps(nr)?;
                        st.insert(nr, VisitState::Visiting);
                        stk.push((nr, nd, 0));
                    }
                }
            } else {
                let done = *rep;
                stk.pop();
                st.insert(done, VisitState::Visited);
                let ms = bm.get(&done).cloned().unwrap_or_else(|| vec![done]);
                tot = tot.saturating_add(ms.len());
                req_k!(tot <= max_decls, E_DLIM, "decl limit");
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

pub(super) fn scc_kind_rank(k: Option<ExportDeclKind>) -> u8 {
    match k {
        Some(DK::Ind) => 0,
        Some(DK::Ctor) => 1,
        Some(DK::Rec) => 2,
        _ => 3,
    }
}

pub(super) fn map_driver_core_err(
    err: DriverCoreError,
    limits: &KernelCheckLimits,
    ax_code: &'static str,
    dm: bool,
) -> NoStdKernelError {
    use DriverCoreError as E;
    let d = |c| if dm { c } else { E_TY };
    let code = match err {
        E::DepthExceeded => E_DEPTH,
        E::FuelExhausted | E::InvalidLimits => E_FUEL,
        E::UniverseArityMismatch => E_UNIV,
        E::InvalidNatLit => E_NAT,
        E::UnboundBVar => E_BVAR,
        E::UnknownConst => E_UNK,
        E::NotAType => E_NTY,
        E::NotAFunction => E_NFN,
        E::TheoremNotProp => E_TNP,
        E::ForbiddenAxiom | E::ForgedAxiomDigest => ax_code,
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
        E::DeltaBaseHashMismatch | E::DeltaBaseCountMismatch => d(E_DELTA_BASE_CLOSURE_MISMATCH),
        E::DeltaDuplicateDecl => d(E_DELTA_DUPLICATE_DECL),
        E::DeltaShadowsBaseDecl => d(E_DELTA_SHADOWS_BASE_DECL),
        E::StatementBindingInvalid => d(E_NOSTD_OPTB_STMT_MISMATCH),
        E::DeltaDagCycle => d(E_CYC),
        E::TypeMismatch | E::InvalidDecl => E_TY,
    };
    kerr(
        code,
        format!(
            "driver({err:?}, s={}, d={})",
            limits.max_steps, limits.max_depth
        ),
    )
}

fn build_reachable_topo_multi(
    dag: &ExportDag,
    roots: &[u32],
    limits: &KernelCheckLimits,
) -> KRes<Vec<Vec<u32>>> {
    req_k!(!roots.is_empty(), E_UNK, "no roots");
    for &rn in roots {
        dag.get_decl(rn).kmap(E_UNK, "root absent")?;
    }
    let (mut rep_of, mut bm, mut ind_bp): (
        Map<u32, u32>,
        Map<u32, Vec<u32>>,
        Map<u32, (Vec<u32>, Vec<u32>)>,
    ) = (Map::new(), Map::new(), Map::new());
    for &nm in dag.decl_order() {
        let Some((_, all, ctors, _)) = dag.get_decl(nm).and_then(|d| d.detail.as_ind()) else {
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
        let (ball, ms) = ind_bp
            .entry(p)
            .or_insert_with(|| (all.to_vec(), Vec::new()));
        req_k!(ball.as_slice() == all, E_IND, "SCC");
        for &a in all {
            push_unique(ms, a);
        }
        for &c in ctors {
            if dag
                .get_decl(c)
                .and_then(|d| d.detail.as_ctor())
                .is_some_and(|(induct, _, _, _)| induct == nm)
            {
                push_unique(ms, c);
            }
        }
    }
    for &nm in dag.decl_order() {
        if let Some((all, _, _)) = dag.get_decl(nm).and_then(|d| d.detail.as_rec()) {
            if let Some((_, ms)) = all
                .first()
                .and_then(|p| ind_bp.get_mut(p))
                .filter(|(b, _)| b.as_slice() == all)
            {
                push_unique(ms, nm);
            }
        }
    }
    for (p, (ball, mut ms)) in ind_bp {
        ms.sort_by_key(|&m| scc_kind_rank(dag.get_decl(m).map(|d| d.kind)));
        for &m in &ms {
            let md = dag.get_decl(m).kmap(E_IND, "SCC")?;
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
            req_k!(ok && rep_of.insert(m, p).is_none(), E_IND, "SCC");
        }
        bm.insert(p, ms);
    }
    for &nm in dag.decl_order() {
        if !rep_of.contains_key(&nm) {
            rep_of.insert(nm, nm);
            bm.insert(nm, vec![nm]);
        }
    }
    run_topo_dfs(
        roots,
        &rep_of,
        &bm,
        limits.max_decls,
        |rep| {
            collect_scc_block_deps(
                dag,
                rep,
                &rep_of,
                &bm,
                |_| false,
                |d| dag.get_decl(d).is_some(),
                false,
            )
        },
        |id| dag.names().display(id),
    )
}

fn tally_decl_kind(
    kind: DK,
    disp: impl FnOnce() -> String,
    thms: &mut usize,
    defs: &mut usize,
    axs: &mut Set<String>,
) {
    match kind {
        DK::Thm => *thms += 1,
        DK::Def | DK::Opaque => *defs += 1,
        DK::Axiom => {
            axs.insert(disp());
        }
        _ => {}
    }
}

fn ordered_permitted_axioms(axs: &Set<String>) -> Vec<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| axs.contains(a))
        .map(|&a| a.to_string())
        .collect()
}

pub(super) fn axioms_from_mask(mask: u8) -> Vec<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| permitted_axiom_bit(a).is_some_and(|b| (mask & b) != 0))
        .map(|&a| a.to_string())
        .collect()
}

pub fn check_export_dag_kernel(
    dag: &ExportDag,
    target_root: &str,
    limits: &KernelCheckLimits,
) -> Result<NoStdKernelReport, NoStdKernelError> {
    check_export_dag_kernel_with_mode(dag, target_root, limits, KernelEvalMode::Standard)
}

pub fn check_export_dag_kernel_with_mode(
    dag: &ExportDag,
    target_root: &str,
    limits: &KernelCheckLimits,
    eval_mode: KernelEvalMode,
) -> Result<NoStdKernelReport, NoStdKernelError> {
    check_export_dag_kernel_with_observer(
        dag,
        target_root,
        limits,
        eval_mode,
        &mut NoOpUnfoldObserver,
    )
}

pub fn check_export_dag_kernel_with_observer<O: UnfoldObserver>(
    dag: &ExportDag,
    target_root: &str,
    limits: &KernelCheckLimits,
    eval_mode: KernelEvalMode,
    observer: &mut O,
) -> Result<NoStdKernelReport, NoStdKernelError> {
    validate_limits(limits)?;
    let rn = dag
        .names()
        .lookup_dotted(target_root)
        .kmap(E_UNK, "root absent")?;
    let topo = build_reachable_topo_multi(dag, &[rn], limits)?;
    let mut ch = KernelChecker::from_parts(
        KernelEnvSource::FullDag(dag),
        *limits,
        eval_mode,
        observer,
        None,
        0,
    );
    let (mut cd, mut ct, mut cdf, mut axs) = (0, 0, 0, Set::new());
    for &nm in topo.iter().flatten() {
        let d = dag.get_decl(nm).kmap(E_UNK, "decl missing")?;
        ch.check_decl_with_ctx(d, "decl")?;
        cd += 1;
        tally_decl_kind(
            d.kind,
            || dag.names().display(nm),
            &mut ct,
            &mut cdf,
            &mut axs,
        );
    }
    Ok(NoStdKernelReport {
        target_root: target_root.to_string(),
        checked_decls: cd,
        checked_theorems: ct,
        checked_defs: cdf,
        axioms_used: ordered_permitted_axioms(&axs),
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
    closure_blake3: [u8; 32],
    base_decl_names: Set<String>,
    verified_base_decl_ids: Set<u32>,
    sorted_base_decl_ids: Vec<u32>,
    base_permitted_axiom_mask: u8,
    base_axiom_masks: Map<u32, u8>,
    extra_base_names: Map<String, u32>,
    base_dag: ExportDag,
    levels: FrozenLevelArena,
    exprs: FrozenExprArena,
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
    copy closure_blake3: [u8; 32],
    copy checked_theorems: usize,
    copy checked_defs: usize,
    copy steps_used: u64,
    ref base_decl_names: Set<String>,
    ref axioms_used: [String],
});

impl BaseEnvCheckpoint {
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaVerifyPolicy {
    pub target_root: Option<String>,
    pub expected_statement: Option<OptionBNoStdExprAst>,
    pub max_wire_bytes: usize,
    pub limits: KernelCheckLimits,
}

impl DeltaVerifyPolicy {
    pub const fn default_nostd() -> Self {
        Self {
            target_root: None,
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: KernelCheckLimits::default_nostd(),
        }
    }
    pub fn for_target_root(r: impl Into<String>) -> Self {
        let mut p = Self::default_nostd();
        p.target_root = Some(r.into());
        p
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaKernelReport {
    base_closure_blake3: [u8; 32],
    delta_payload_blake3: [u8; 32],
    target_root: Option<String>,
    base_decl_count: usize,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    delta_checked_defs: usize,
    axioms_used: Vec<String>,
    target_axioms_used: Option<Vec<String>>,
    meaning_closure_blake3: Option<[u8; 32]>,
    steps_used: u64,
    delta_expr_nodes_allocated: usize,
    total_expr_nodes_in_env: usize,
    delta_wire_bytes: usize,
}

impl_getters!(BinaryDeltaKernelReport {
    copy meaning_closure_blake3: Option<[u8; 32]>,
    copy base_closure_blake3: [u8; 32],
    copy delta_payload_blake3: [u8; 32],
    copy base_decl_count: usize,
    copy delta_checked_decls: usize,
    copy delta_checked_theorems: usize,
    copy delta_checked_defs: usize,
    copy steps_used: u64,
    copy delta_expr_nodes_allocated: usize,
    copy total_expr_nodes_in_env: usize,
    copy delta_wire_bytes: usize,
    ref axioms_used: [String],
});

impl BinaryDeltaKernelReport {
    pub fn target_axioms_used(&self) -> Option<&[String]> {
        self.target_axioms_used.as_deref()
    }
    pub fn target_root(&self) -> Option<&str> {
        self.target_root.as_deref()
    }
}

fn validate_limits(limits: &KernelCheckLimits) -> KRes<()> {
    let KernelCheckLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = *limits;
    validate_driver_limits(DriverLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    })
    .kmap(E_FUEL, "bad limits")
}

fn chk_no_dbit(val: u64, bit: u64) -> KRes<()> {
    req_k!((val & bit) == 0, E_ALLOC, "delta bit");
    Ok(())
}

fn permitted_axiom_bit(name: &str) -> Option<u8> {
    match name {
        "propext" => Some(AXIOM_BIT_PROPEXT),
        "Classical.choice" => Some(AXIOM_BIT_CLASSICAL_CHOICE),
        "Quot.sound" => Some(AXIOM_BIT_QUOT_SOUND),
        _ => None,
    }
}

pub fn checkpoint_base_env(
    n: &[u8],
    r: BaseCheckpointRoots<'_>,
    m: usize,
    l: &KernelCheckLimits,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_env_with_mode(n, r, m, l, KernelEvalMode::Standard)
}

pub fn checkpoint_base_env_with_mode(
    n: &[u8],
    r: BaseCheckpointRoots<'_>,
    m: usize,
    l: &KernelCheckLimits,
    em: KernelEvalMode,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_dag_with_mode(
        ExportDag::parse_ndjson(n, m).map_err(|e| kerr(e.code, e.message))?,
        r,
        l,
        em,
    )
}

pub fn checkpoint_base_dag(
    d: ExportDag,
    r: BaseCheckpointRoots<'_>,
    l: &KernelCheckLimits,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_dag_with_mode(d, r, l, KernelEvalMode::Standard)
}

pub fn checkpoint_base_dag_with_mode(
    base_dag: ExportDag,
    roots: BaseCheckpointRoots<'_>,
    limits: &KernelCheckLimits,
    eval_mode: KernelEvalMode,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    validate_limits(limits)?;
    let rids: Vec<u32> = match roots {
        BaseCheckpointRoots::AllDeclsInDag => {
            req_k!(!base_dag.decl_order().is_empty(), E_UNK, "empty DAG");
            base_dag.decl_order().to_vec()
        }
        BaseCheckpointRoots::ReachableFrom(rs) => {
            req_k!(!rs.is_empty(), E_UNK, "no roots");
            rs.iter()
                .map(|&r| base_dag.names().lookup_dotted(r).kmap(E_UNK, "root absent"))
                .collect::<KRes<_>>()?
        }
    };
    let topo = build_reachable_topo_multi(&base_dag, &rids, limits)?;
    let (mut v_ids, mut b_names, mut extra, mut axs, mut c_thms, mut c_defs) =
        (Set::new(), Set::new(), Map::new(), Set::new(), 0, 0);
    let (lvls, exps, lmap, emap, cc, np, sp, ops, steps) = {
        let mut ch = KernelChecker::from_parts(
            KernelEnvSource::FullDag(&base_dag),
            *limits,
            eval_mode,
            NoOpUnfoldObserver,
            None,
            0,
        );
        for &nm in topo.iter().flatten() {
            let d = base_dag.get_decl(nm).kmap(E_UNK, "base missing")?;
            chk_no_dbit(d.type_expr, DELTA_ID_BIT)?;
            if let Some(v) = d.value_expr {
                chk_no_dbit(v, DELTA_ID_BIT)?;
            }
            ch.check_decl_with_ctx(d, "base decl")?;
            v_ids.insert(nm);
            for &id in core::iter::once(&nm).chain(&d.level_params) {
                chk_no_dbit(id as u64, DELTA_NAME_BIT as u64)?;
                let s = base_dag.names().display(id);
                if base_dag.names().lookup_dotted(&s).is_none() {
                    extra.insert(s, id);
                }
            }
            let disp = base_dag.names().display(nm);
            tally_decl_kind(d.kind, || disp.clone(), &mut c_thms, &mut c_defs, &mut axs);
            b_names.insert(disp);
        }
        for &eid in ch.lmap.keys().chain(ch.emap.keys()) {
            chk_no_dbit(eid, DELTA_ID_BIT)?;
        }
        let (np, sp) = (
            ch.n_nat.is_some_and(|n| v_ids.contains(&n)) && ch.is_pinned_builtin(false),
            ch.n_str.is_some_and(|s| v_ids.contains(&s)) && ch.is_pinned_builtin(true),
        );
        let mut ops = [false; 8];
        if np {
            for (i, &(nm, _)) in NAT_OPS.iter().enumerate() {
                ops[i] = base_dag
                    .names()
                    .lookup_dotted(nm)
                    .is_some_and(|id| v_ids.contains(&id))
                    && ch.is_pinned_nat_op(i);
            }
        }
        (
            ch.levels.freeze(),
            ch.exprs.freeze(),
            ch.lmap,
            ch.emap,
            ch.closed_caches,
            np,
            sp,
            ops,
            ch.steps,
        )
    };
    let closure_blake3 =
        compute_base_closure_blake3(&base_dag, &b_names).map_err(|e| kerr(e.code, e.message))?;
    let axioms_used = ordered_permitted_axioms(&axs);
    let base_permitted_axiom_mask = axioms_used
        .iter()
        .fold(0u8, |m, a| m | permitted_axiom_bit(a).unwrap_or(0));
    let sorted_base_decl_ids = v_ids.iter().copied().collect();
    let base_axiom_masks = compute_base_axiom_masks(&base_dag, &topo, &v_ids)?;
    Ok(BaseEnvCheckpoint {
        closure_blake3,
        base_decl_names: b_names,
        verified_base_decl_ids: v_ids,
        sorted_base_decl_ids,
        base_permitted_axiom_mask,
        base_axiom_masks,
        extra_base_names: extra,
        base_dag,
        levels: lvls,
        exprs: exps,
        export_level_map: lmap,
        export_expr_map: emap,
        closed_caches: cc,
        nat_pin_ok: np,
        string_pin_ok: sp,
        nat_op_pin_ok: ops,
        axioms_used,
        checked_theorems: c_thms,
        checked_defs: c_defs,
        steps_used: steps,
    })
}

fn compute_base_axiom_masks(
    dag: &ExportDag,
    topo: &[Vec<u32>],
    verified: &Set<u32>,
) -> KRes<Map<u32, u8>> {
    let (mut masks, mut dc): (Map<u32, u8>, Map<u32, Vec<u32>>) = (Map::new(), Map::new());
    for block in topo {
        for &d in block {
            let decl = dag.get_decl(d).kmap(E_UNK, "base missing")?;
            let mut raw = Set::new();
            for eid in core::iter::once(decl.type_expr).chain(decl.value_expr) {
                collect_expr_deps_in_env(dag, eid, false, &mut raw)
                    .map_err(|e| kerr(E_UNK, e.message))?;
            }
            let deps: Vec<u32> = raw
                .into_iter()
                .filter(|dep| *dep != d && verified.contains(dep))
                .collect();
            let sm = if decl.kind == DK::Axiom {
                permitted_axiom_bit(&dag.names().display(d)).kmap(E_FAX, "bad ax")?
            } else {
                0
            };
            let init = deps
                .iter()
                .fold(sm, |m, dep| m | masks.get(dep).copied().unwrap_or(0));
            masks.insert(d, init);
            dc.insert(d, deps);
        }
        if block.len() <= 1 {
            continue;
        }
        while block.iter().fold(false, |ch, &d| {
            let m = dc
                .get(&d)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .fold(masks.get(&d).copied().unwrap_or(0), |a, dep| {
                    a | masks.get(dep).copied().unwrap_or(0)
                });
            if masks.get(&d) != Some(&m) {
                masks.insert(d, m);
                true
            } else {
                ch
            }
        }) {}
    }
    Ok(masks)
}

mod delta_verify;
pub use delta_verify::{
    derive_delta_meaning_closure_blake3, verify_binary_delta_export,
    verify_binary_delta_export_with_code_binding, verify_binary_delta_export_with_mode,
    verify_binary_delta_export_with_observer, verify_delta_against_base_checkpoint,
    DeltaCodeBinding, DELTA_MEANING_CLOSURE_DOMAIN, E_DELTA_CODE_BINDING_MISMATCH,
    E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH,
};

impl crate::ports::NoStdLeanKernel {
    pub fn checkpoint_base_env(
        &self,
        n: &[u8],
        r: BaseCheckpointRoots<'_>,
        m: usize,
        l: &KernelCheckLimits,
    ) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
        checkpoint_base_env_with_mode(n, r, m, l, self.eval_mode())
    }
    pub fn checkpoint_base_dag(
        &self,
        d: ExportDag,
        r: BaseCheckpointRoots<'_>,
        l: &KernelCheckLimits,
    ) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
        checkpoint_base_dag_with_mode(d, r, l, self.eval_mode())
    }
    pub fn verify_binary_delta_export(
        &self,
        b: &BaseEnvCheckpoint,
        d: &[u8],
        p: &DeltaVerifyPolicy,
    ) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_mode(b, d, p, self.eval_mode())
    }
    pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(
        &self,
        b: &BaseEnvCheckpoint,
        d: &[u8],
        p: &DeltaVerifyPolicy,
        o: &mut O,
    ) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_observer(b, d, p, self.eval_mode(), o)
    }
    pub fn verify_binary_delta_export_with_code_binding(
        &self,
        b: &BaseEnvCheckpoint,
        d: &[u8],
        p: &DeltaVerifyPolicy,
        bd: &DeltaCodeBinding,
        c: &[u8],
    ) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_code_binding(b, d, p, self.eval_mode(), bd, c)
    }
    pub fn verify_delta_against_base_checkpoint(
        &self,
        b: &BaseEnvCheckpoint,
        d: &[u8],
        p: &DeltaVerifyPolicy,
    ) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        self.verify_binary_delta_export(b, d, p)
    }
}
