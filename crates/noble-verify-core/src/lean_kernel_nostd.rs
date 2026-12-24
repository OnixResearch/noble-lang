#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).
//! Independently typechecks every declaration reachable from a target theorem root inside an
//! [`ExportDag`] with ZERO POSIX, ZERO `unsafe`, ZERO `#[allow(...)]`, and bounded budgets.

use alloc::{collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::{
    dag_scc_core::{is_valid_struct_proj_target, validate_quot_eq_single_ctor},
    lean_kernel_arena_core::{
        can_skip_abstract_fvar, can_skip_instantiate, check_arena_alloc_capacity, check_bvar_within_depth,
        check_checkpoint_and_expr_bounds, check_checkpoint_base_le_total, checked_next_binder_offset,
        classify_instantiate_rev_bvar, compute_expr_meta, is_expr_closed_for_memo, open_addr_advance_slot,
        open_addr_initial_slot, open_addr_should_grow, resolve_layered_expr_slot, shift_bvar_up_for_abstract,
        ArenaCoreError, ArenaSlotLocation, ClosedTermCacheKey, ExprMeta, ExprNodeKind, MemoCacheKind,
        SubstBVarAction, HASHCONS_EMPTY_SLOT, HASHCONS_MAX_PROBES, HASHCONS_MIN_TABLE_CAP,
    },
    lean_kernel_ind_core::{
        check_app_typing, check_const_universe_arity, check_ind_is_rec_and_siblings_exact,
        check_inductive_recursor_major_bounds, check_let_typing, check_nat_literal_typing, check_pi_typing,
        check_proj_header_typing, check_proj_prop_field_guard, check_prop_large_elim_sound,
        check_quot_decl_header_and_arity, check_rec_k_flag_exact, check_strictly_positive_step,
        check_string_literal_typing, is_canonical_decimal_nat_bytes, validate_ctor_telescope_and_metadata,
        validate_ind_all_mutual_scc, validate_rec_telescope_and_elim, verify_nested_inductive_admission,
        verify_pinned_nat_digest, verify_pinned_nat_op_digest, verify_pinned_string_digest, IndCoreError,
        ProjTypingInput, RecElimMode, RecTelescopeInput, StrictPosOccurrence,
        driver::{
            check_decl_driver, check_driver_depth_and_step, decide_memo_insert, decide_memo_lookup,
            infer_type_driver_step, is_def_eq_driver_step, validate_driver_limits, whnf_driver_step,
            DeclCheckInput, DeclCheckPayload, DefEqStepAction, DefEqStepInput, DriverBudgetState,
            DriverCoreError, DriverDeclKind, DriverLimits, DriverMemoInsertDecision, DriverMemoVerdict,
            DriverQuotKind, InferStepAction, InferStepInput, VerifiedDeclSummary, WhnfStepAction,
            WhnfStepInput, AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND,
        },
    },
    lean_kernel_level_core::{
        check_depth_bound, check_pi_sort_predicativity_sound, check_sort_no_girard_self_typing,
        check_sort_typing_level_bound, classify_imax_rule, classify_max_rule, consume_fuel,
        is_definitely_nonzero as verus_level_is_definitely_nonzero, is_strict_prop_sort,
        level_leq as verus_level_leq, level_node_imax, level_node_max, level_node_param, level_node_succ,
        level_node_zero, IMaxReduction, LeanKernelLevelError, LevelNode, LevelNodeKind, MaxReduction,
    },
    lean_kernel_whnf_core::{
        check_def_eq_fuel_and_structural_match, check_whnf_step_budget_and_depth, compute_rec_reduction_layout,
        eval_pinned_nat_builtin, guard_delta_unfold, guard_k_like_reduction, guard_nat_lit_expand,
        guard_proj_reduction, guard_quot_reduction, guard_struct_eta_def_eq, guard_struct_eta_expand,
        validate_iota_ctor_args, CoreNatBuiltinOp, CoreQuotKind, CoreReducibilityHint, NatBuiltinOutcome,
        QuotReductionLayout, RecReductionLayout, WhnfCoreError,
    },
    tcb_parsers::export_dag_parse_core::{check_export_dag_level_param_count_and_unique, ExportDagParseCoreError},
};
use crate::{
    binary_delta_export::{compute_base_closure_blake3, E_DELTA_FORBIDDEN_AXIOM, MAX_DELTA_WIRE_BYTES},
    option_b_dag::{
        collect_expr_deps_in_env, decode_hex32_strict, hash_tagged_digests, push_export_expr_children,
        AstEnvView, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel,
        ExportLit, ExportRecRule, OptionBNoStdError, OptionBNoStdExprAst, QuotKind, ReducibilityHint,
        VerifiedPinnedAxiom, MAX_NOSTD_EXPR_DEPTH, NOSTD_PERMITTED_AXIOMS,
        NOSTD_PINNED_PERMITTED_AXIOM_PINS, OPTB_BASE_DECL_DIGEST_DOMAIN,
    },
};

macro_rules! k_consts { ($($name:ident),* $(,)?) => { $(pub const $name: &str = stringify!($name);)* }; }
macro_rules! req_k { ($cond:expr, $code:expr, $msg:expr) => { if !$cond { return kfail($code, $msg); } }; }
k_consts!(
    E_KERNEL_UNKNOWN_CONST, E_KERNEL_CYCLIC_DECL, E_KERNEL_FORBIDDEN_AXIOM, E_KERNEL_UNBOUND_LEVEL_PARAM,
    E_KERNEL_LEVEL_ARITY_MISMATCH, E_KERNEL_UNIVERSE_ARITY_MISMATCH, E_KERNEL_TYPE_MISMATCH,
    E_KERNEL_THEOREM_NOT_PROP, E_KERNEL_NOT_A_TYPE, E_KERNEL_NOT_A_FUNCTION, E_KERNEL_INVALID_PROJ,
    E_KERNEL_ILLEGAL_PROP_ELIM, E_KERNEL_INVALID_NAT_LIT, E_KERNEL_INVALID_QUOT, E_KERNEL_INVALID_IND,
    E_KERNEL_INVALID_CTOR, E_KERNEL_INVALID_REC, E_KERNEL_UNBOUND_BVAR, E_KERNEL_FUEL_EXHAUSTED,
    E_KERNEL_DEPTH_EXCEEDED, E_KERNEL_ALLOC_EXCEEDED, E_KERNEL_DECL_LIMIT_EXCEEDED,
);
macro_rules! k_getters {
    ($ty:ty { $(copy $cf:ident : $ct:ty;)* $(ref $rf:ident : $rt:ty;)* $(deref $df:ident : $dt:ty;)* }) => {
        impl $ty {
            $(pub const fn $cf(&self) -> $ct { self.$cf })*
            $(pub fn $rf(&self) -> &$rt { &self.$rf })*
            $(pub fn $df(&self) -> Option<&$dt> { self.$df.as_deref() })*
        }
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NatBuiltinOp { Add = 0, Sub = 1, Mul = 2, Div = 3, Mod = 4, Pow = 5, Beq = 6, Ble = 7 }
impl NatBuiltinOp {
    const ALL: [Self; 8] = [Self::Add, Self::Sub, Self::Mul, Self::Div, Self::Mod, Self::Pow, Self::Beq, Self::Ble];
    const fn meta(self) -> (&'static str, CoreNatBuiltinOp) {
        match self {
            Self::Add => ("Nat.add", CoreNatBuiltinOp::Add), Self::Sub => ("Nat.sub", CoreNatBuiltinOp::Sub),
            Self::Mul => ("Nat.mul", CoreNatBuiltinOp::Mul), Self::Div => ("Nat.div", CoreNatBuiltinOp::Div),
            Self::Mod => ("Nat.mod", CoreNatBuiltinOp::Mod), Self::Pow => ("Nat.pow", CoreNatBuiltinOp::Pow),
            Self::Beq => ("Nat.beq", CoreNatBuiltinOp::Beq), Self::Ble => ("Nat.ble", CoreNatBuiltinOp::Ble),
        }
    }
}
type IndParamBinder = (u32, KExprId, KExprId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelCheckLimits { pub max_steps: u64, pub max_depth: usize, pub max_expr_nodes: usize, pub max_decls: usize }
impl KernelCheckLimits { pub const fn default_nostd() -> Self { Self { max_steps: 4_000_000, max_depth: 256, max_expr_nodes: 500_000, max_decls: 50_000 } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum KernelEvalMode { Standard, PlainWayNoMemo }
impl KernelEvalMode { pub const fn uses_memos_and_fastpaths(self) -> bool { matches!(self, Self::Standard) } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum DeltaUnfoldContext { Whnf, DefEqLeft, DefEqRight }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct DeltaUnfoldEvent { pub decl_name: String, pub context: DeltaUnfoldContext }

pub trait UnfoldObserver { const IS_NOOP: bool = false; fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext); }
impl<O: UnfoldObserver> UnfoldObserver for &mut O {
    const IS_NOOP: bool = O::IS_NOOP;
    #[inline] fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext) { (**self).on_delta_unfold(decl_name, context); }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] pub struct NoOpUnfoldObserver;
impl UnfoldObserver for NoOpUnfoldObserver { const IS_NOOP: bool = true; #[inline(always)] fn on_delta_unfold(&mut self, _: &str, _: DeltaUnfoldContext) {} }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordingUnfoldObserver { events: Vec<DeltaUnfoldEvent>, max_events: usize, total_unfolds: u64, dropped_events: u64 }
k_getters!(RecordingUnfoldObserver { copy max_events: usize; copy total_unfolds: u64; copy dropped_events: u64; ref events: [DeltaUnfoldEvent]; });
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: usize) -> Self { Self { events: Vec::new(), max_events, total_unfolds: 0, dropped_events: 0 } }
    pub fn unfolded_decl_names(&self) -> BTreeSet<String> { self.events.iter().map(|ev| ev.decl_name.clone()).collect() }
}
impl UnfoldObserver for RecordingUnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext) {
        self.total_unfolds = self.total_unfolds.saturating_add(1);
        if self.events.len() < self.max_events { self.events.push(DeltaUnfoldEvent { decl_name: decl_name.to_string(), context }); }
        else { self.dropped_events = self.dropped_events.saturating_add(1); }
    }
}
#[inline] pub fn guard_delta_unfold_observed<O: UnfoldObserver>(observer: &mut O, decl_name: &str, context: DeltaUnfoldContext, is_def_kind: bool, has_value: bool, expected_lps: usize, actual_us: usize) -> Result<bool, WhnfCoreError> {
    let should_unfold = guard_delta_unfold(is_def_kind, has_value, expected_lps, actual_us)?;
    if should_unfold && !O::IS_NOOP { observer.on_delta_unfold(decl_name, context); }
    Ok(should_unfold)
}

#[derive(Clone, Debug, PartialEq, Eq)] pub struct NoStdKernelError { pub code: &'static str, pub message: String }
impl NoStdKernelError { pub fn new(code: &'static str, message: impl Into<String>) -> Self { let message = message.into(); Self { code, message } } }
impl fmt::Display for NoStdKernelError { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.code)?; f.write_str(": ")?; f.write_str(&self.message) } }
#[inline] fn kfail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, NoStdKernelError> { Err(NoStdKernelError::new(code, msg)) }
#[inline] fn alloc_err(msg: impl Into<String>) -> NoStdKernelError { NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, msg) }
#[inline] fn check_univ_arity(expected: usize, got: usize, what: &str) -> Result<(), NoStdKernelError> {
    req_k!(expected == got, E_KERNEL_UNIVERSE_ARITY_MISMATCH, format!("{what} arity mismatch: expected {expected} args, got {got}")); Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdKernelReport { target_root: String, checked_decls: usize, checked_theorems: usize, checked_defs: usize, axioms_used: Vec<String>, steps_used: u64, expr_nodes_allocated: usize }
k_getters!(NoStdKernelReport { copy checked_decls: usize; copy checked_theorems: usize; copy checked_defs: usize; copy steps_used: u64; copy expr_nodes_allocated: usize; ref target_root: str; ref axioms_used: [String]; });

// ---- 1. Arena-Allocated Universe Levels & Expressions ----
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] struct KLevelId(u32);
mod cic_witnesses {
    use super::{check_ind_is_rec_and_siblings_exact, check_pi_sort_predicativity_sound, check_prop_large_elim_sound, check_rec_k_flag_exact, check_sort_no_girard_self_typing, IndCoreError, KLevelId, LeanKernelLevelError};
    macro_rules! cic_witness {
        ($name:ident, $field:ident : $fty:ty, $err:ty, ($($arg:ident : $aty:ty),*), $check:expr, $val:expr) => {
            #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub(super) struct $name { $field: $fty }
            impl $name {
                pub(super) const fn verify($($arg: $aty),*) -> Result<Self, $err> { match $check { Ok(()) => Ok(Self { $field: $val }), Err(e) => Err(e) } }
                pub(super) const fn $field(self) -> $fty { self.$field }
            }
        };
    }
    cic_witness!(VerifiedRecKFlag, k_flag: bool, IndCoreError, (ind_is_prop: bool, block_ind_count: usize, ctor_count: usize, single_ctor_zero_fields: bool, declared_k: bool), check_rec_k_flag_exact(ind_is_prop, block_ind_count, ctor_count, single_ctor_zero_fields, declared_k), declared_k);
    cic_witness!(VerifiedIndRecMetadata, is_rec: bool, IndCoreError, (declared_is_rec: bool, sibling_is_rec_all_match: bool, is_nested: bool, has_recursive_ctor_field: bool), check_ind_is_rec_and_siblings_exact(declared_is_rec, sibling_is_rec_all_match, is_nested, has_recursive_ctor_field), declared_is_rec);
    cic_witness!(VerifiedLargeElimProof, elim_into_prop: bool, IndCoreError, (ind_is_prop: bool, elim_into_prop: bool, block_ind_count: usize, ctor_count: usize, ctor_fields_all_prop_or_index_bound: bool), check_prop_large_elim_sound(ind_is_prop, elim_into_prop, block_ind_count, ctor_count, ctor_fields_all_prop_or_index_bound), elim_into_prop);
    cic_witness!(VerifiedPiSortTyping, sort_level: KLevelId, LeanKernelLevelError, (dom_is_prop: bool, cod_is_prop: bool, res_is_prop: bool, res_matches_imax: bool, sort_level: KLevelId), check_pi_sort_predicativity_sound(dom_is_prop, cod_is_prop, res_is_prop, res_matches_imax), sort_level);
    cic_witness!(VerifiedSortTyping, type_level: KLevelId, LeanKernelLevelError, (src_level: KLevelId, type_level: KLevelId), check_sort_no_girard_self_typing(src_level.0, type_level.0), type_level);
}
use cic_witnesses::{VerifiedIndRecMetadata, VerifiedLargeElimProof, VerifiedPiSortTyping, VerifiedRecKFlag, VerifiedSortTyping};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)] enum KLevel { Zero, Succ(KLevelId), Max(KLevelId, KLevelId), IMax(KLevelId, KLevelId), Param(u32) }
fn klevel_to_node(lvl: KLevel) -> LevelNode { match lvl { KLevel::Zero => level_node_zero(), KLevel::Succ(a) => level_node_succ(a.0), KLevel::Max(a, b) => level_node_max(a.0, b.0), KLevel::IMax(a, b) => level_node_imax(a.0, b.0), KLevel::Param(p) => level_node_param(p) } }
fn node_to_klevel(LevelNode { kind, a, b }: LevelNode) -> KLevel { match kind { LevelNodeKind::Zero => KLevel::Zero, LevelNodeKind::Succ => KLevel::Succ(KLevelId(a)), LevelNodeKind::Max => KLevel::Max(KLevelId(a), KLevelId(b)), LevelNodeKind::IMax => KLevel::IMax(KLevelId(a), KLevelId(b)), LevelNodeKind::Param => KLevel::Param(a) } }
fn map_level_core_err(err: LeanKernelLevelError) -> NoStdKernelError {
    let (code, msg) = match err {
        LeanKernelLevelError::FuelExhausted => (E_KERNEL_DEPTH_EXCEEDED, "universe level fuel exhausted"),
        LeanKernelLevelError::DepthExceeded => (E_KERNEL_DEPTH_EXCEEDED, "universe level depth exceeded"),
        LeanKernelLevelError::InvalidLevelId | LeanKernelLevelError::LevelDagCycle | LeanKernelLevelError::OffsetOverflow => (E_KERNEL_DEPTH_EXCEEDED, "invalid or overflowed universe level DAG"),
        LeanKernelLevelError::DeltaBaseHashMismatch | LeanKernelLevelError::DeltaBaseCountMismatch | LeanKernelLevelError::DeltaBaseNotSorted | LeanKernelLevelError::DeltaShadowsBaseDecl | LeanKernelLevelError::DeltaDuplicateDecl | LeanKernelLevelError::DeltaDagCycle | LeanKernelLevelError::DeltaInvalidRank => (E_KERNEL_CYCLIC_DECL, "delta level overlay invariant violated"),
    };
    NoStdKernelError::new(code, msg)
}
fn layered_slot<'a, T>(base: Option<&'a [T]>, delta: &'a [T], id: u32) -> &'a T {
    let bl = base.map_or(0, <[T]>::len);
    match check_checkpoint_and_expr_bounds(bl, delta.len(), id).and_then(|t| resolve_layered_expr_slot(id, bl, t.saturating_sub(bl))) {
        Ok(ArenaSlotLocation::Base(i)) => base.map_or_else(|| &delta[i], |b| &b[i]),
        Ok(ArenaSlotLocation::Delta(i)) => &delta[i],
        Err(_) => &delta[id as usize],
    }
}
fn check_arena_cap(base_len: usize, delta_len: usize, max_nodes: usize, cap_msg: impl FnOnce() -> String, ovf_msg: &str) -> Result<u32, NoStdKernelError> {
    check_arena_alloc_capacity(base_len, delta_len, max_nodes).map_err(|err| match err {
        ArenaCoreError::ArenaCapacityExceeded => alloc_err(cap_msg()),
        ArenaCoreError::ArenaIdOverflow | ArenaCoreError::ExprIdOutOfBounds | ArenaCoreError::BVarIndexOverflow | ArenaCoreError::SubstLenOverflow | ArenaCoreError::BinderOffsetOverflow => alloc_err(ovf_msg),
    })
}

struct FrozenLevelArena { nodes: Vec<LevelNode>, intern: BTreeMap<LevelNode, KLevelId> }
struct KLevelArena<'base> { base: Option<&'base FrozenLevelArena>, nodes: Vec<LevelNode>, intern: BTreeMap<LevelNode, KLevelId>, max_nodes: usize }
impl<'base> KLevelArena<'base> {
    fn new(max_nodes: usize) -> Self { let z = level_node_zero(); Self { base: None, nodes: vec![z], intern: BTreeMap::from([(z, KLevelId(0))]), max_nodes } }
    fn with_base(base: &'base FrozenLevelArena, max_delta_nodes: usize) -> Self { Self { base: Some(base), nodes: Vec::with_capacity(32), intern: BTreeMap::new(), max_nodes: max_delta_nodes } }
    fn freeze(self) -> FrozenLevelArena { FrozenLevelArena { nodes: self.nodes, intern: self.intern } }
    fn base_slice(&self) -> &[LevelNode] { self.base.map_or(&[], |b| b.nodes.as_slice()) }
    fn zero(&self) -> KLevelId { KLevelId(0) }
    fn get(&self, id: KLevelId) -> KLevel { node_to_klevel(*layered_slot(self.base.map(|b| b.nodes.as_slice()), &self.nodes, id.0)) }
    fn alloc(&mut self, lvl: KLevel) -> Result<KLevelId, NoStdKernelError> {
        let node = klevel_to_node(lvl);
        if let Some(&id) = self.base.and_then(|b| b.intern.get(&node)).or_else(|| self.intern.get(&node)) { return Ok(id); }
        let kid = KLevelId(check_arena_cap(self.base_slice().len(), self.nodes.len(), self.max_nodes, || "universe level arena capacity exceeded".into(), "universe level id overflow")?);
        self.nodes.push(node); self.intern.insert(node, kid); Ok(kid)
    }
    fn succ(&mut self, a: KLevelId) -> Result<KLevelId, NoStdKernelError> { self.alloc(KLevel::Succ(a)) }
    fn add_offset(&mut self, mut base: KLevelId, off: u32) -> Result<KLevelId, NoStdKernelError> { for _ in 0..off { base = self.succ(base)?; } Ok(base) }
    fn is_definitely_nonzero(&self, id: KLevelId, depth: usize) -> bool { verus_level_is_definitely_nonzero(self.base_slice(), &self.nodes, id.0, 65usize.saturating_sub(depth) as u32).unwrap_or(false) }
    fn mk_max(&mut self, a: KLevelId, b: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        match classify_max_rule(self.base_slice(), &self.nodes, a.0, b.0, 256).map_err(map_level_core_err)? {
            MaxReduction::First => Ok(a), MaxReduction::Second => Ok(b), MaxReduction::KeepMax => self.alloc(KLevel::Max(a, b)),
            MaxReduction::ShiftCommon { base_a, rem_a, base_b, rem_b, common } => { let (ar, br) = (self.add_offset(KLevelId(base_a), rem_a)?, self.add_offset(KLevelId(base_b), rem_b)?); let m = self.mk_max(ar, br)?; self.add_offset(m, common) }
        }
    }
    fn mk_imax(&mut self, a: KLevelId, b: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        match classify_imax_rule(self.base_slice(), &self.nodes, a.0, b.0, 256).map_err(map_level_core_err)? {
            IMaxReduction::Zero => Ok(self.zero()), IMaxReduction::Second => Ok(b), IMaxReduction::MaxOfBoth => self.mk_max(a, b), IMaxReduction::KeepIMax => self.alloc(KLevel::IMax(a, b)),
        }
    }
    fn subst_param(&mut self, id: KLevelId, param: u32, replacement: KLevelId, depth: usize) -> Result<KLevelId, NoStdKernelError> { self.inst_levels(id, &[param], &[replacement], depth) }
    fn find_imax_param(&self, id: KLevelId, depth: usize) -> Option<u32> {
        if depth > 64 { return None; }
        let nd = depth.saturating_add(1);
        match self.get(id) {
            KLevel::Zero | KLevel::Param(_) => None, KLevel::Succ(a) => self.find_imax_param(a, nd),
            KLevel::Max(a, b) => self.find_imax_param(a, nd).or_else(|| self.find_imax_param(b, nd)),
            KLevel::IMax(a, b) => match self.get(b) { KLevel::Param(p) => Some(p), _ => self.find_imax_param(b, nd).or_else(|| self.find_imax_param(a, nd)) },
        }
    }
    fn is_leq(&mut self, a: KLevelId, b: KLevelId, balance: i64, depth: usize) -> Result<bool, NoStdKernelError> {
        req_k!(depth <= 96, E_KERNEL_DEPTH_EXCEEDED, "universe level comparison depth exceeded");
        if a == b && balance >= 0 { return Ok(true); }
        if let Some(p) = self.find_imax_param(a, 0).or_else(|| self.find_imax_param(b, 0)) {
            let (nd, zero) = (depth.saturating_add(1), self.zero());
            let (a0, b0) = (self.subst_param(a, p, zero, 0)?, self.subst_param(b, p, zero, 0)?);
            if !self.is_leq(a0, b0, balance, nd)? { return Ok(false); }
            let pn = self.alloc(KLevel::Param(p))?; let sp = self.succ(pn)?;
            let (a1, b1) = (self.subst_param(a, p, sp, 0)?, self.subst_param(b, p, sp, 0)?);
            return self.is_leq(a1, b1, balance, nd);
        }
        verus_level_leq(self.base_slice(), &self.nodes, a.0, b.0, balance, 97usize.saturating_sub(depth) as u32).map_err(map_level_core_err)
    }
    fn is_eq(&mut self, a: KLevelId, b: KLevelId) -> Result<bool, NoStdKernelError> { Ok(a == b || (self.is_leq(a, b, 0, 0)? && self.is_leq(b, a, 0, 0)?)) }
    fn is_zero(&mut self, a: KLevelId) -> Result<bool, NoStdKernelError> {
        if self.find_imax_param(a, 0).is_none() { return is_strict_prop_sort(self.base_slice(), &self.nodes, a.0, 97).map_err(map_level_core_err); }
        let z = self.zero(); self.is_eq(a, z)
    }
    fn inst_levels(&mut self, id: KLevelId, params: &[u32], args: &[KLevelId], depth: usize) -> Result<KLevelId, NoStdKernelError> {
        check_univ_arity(params.len(), args.len(), "universe level instantiation")?;
        if params.is_empty() { return Ok(id); }
        req_k!(depth <= 128, E_KERNEL_DEPTH_EXCEEDED, "universe instantiation depth exceeded");
        let nd = depth.saturating_add(1);
        match self.get(id) {
            KLevel::Zero => Ok(id),
            KLevel::Param(p) => match params.iter().position(|&lp| lp == p) {
                Some(i) => args.get(i).copied().ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNIVERSE_ARITY_MISMATCH, "universe level argument index out of range")),
                None => Ok(id),
            },
            KLevel::Succ(inner) => { let ni = self.inst_levels(inner, params, args, nd)?; self.succ(ni) }
            lvl @ (KLevel::Max(a, b) | KLevel::IMax(a, b)) => {
                let (na, nb) = (self.inst_levels(a, params, args, nd)?, self.inst_levels(b, params, args, nd)?);
                if matches!(lvl, KLevel::Max(_, _)) { self.mk_max(na, nb) } else { self.mk_imax(na, nb) }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] struct KExprId(u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] enum KLiteral { Nat(String), Str(String) }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KExpr {
    BVar(u32), FVar(u32), Sort(KLevelId), Const { name: u32, us: Vec<KLevelId> }, App(KExprId, KExprId),
    Lam { name: u32, ty: KExprId, body: KExprId }, ForallE { name: u32, ty: KExprId, body: KExprId },
    LetE { name: u32, ty: KExprId, val: KExprId, body: KExprId }, Lit(KLiteral), Proj { type_name: u32, idx: u64, struct_expr: KExprId },
}

#[inline] const fn splitmix64(mut x: u64) -> u64 { x = x.wrapping_add(0x9e37_79b9_7f4a_7c15); x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9); x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb); x ^ (x >> 31) }
#[inline] const fn mix_u64(state: u64, v: u64) -> u64 { splitmix64(state ^ splitmix64(v)) }
fn hash_str_lit(seed: u64, s: &str) -> u64 { splitmix64(s.as_bytes().iter().fold(mix_u64(seed, s.len() as u64), |h, &b| h.wrapping_mul(0x1000_0000_01b3) ^ u64::from(b))) }
fn hash_kexpr(expr: &KExpr) -> u64 {
    match expr {
        KExpr::BVar(idx) => mix_u64(0x101, u64::from(*idx)), KExpr::FVar(id) => mix_u64(0x202, u64::from(*id)), KExpr::Sort(lvl) => mix_u64(0x303, u64::from(lvl.0)),
        KExpr::Const { name, us } => us.iter().fold(mix_u64(mix_u64(0x404, u64::from(*name)), us.len() as u64), |h, u| mix_u64(h, u64::from(u.0))),
        KExpr::App(f, a) => mix_u64(mix_u64(0x505, u64::from(f.0)), u64::from(a.0)),
        KExpr::Lam { name, ty, body } => mix_u64(mix_u64(mix_u64(0x606, u64::from(*name)), u64::from(ty.0)), u64::from(body.0)),
        KExpr::ForallE { name, ty, body } => mix_u64(mix_u64(mix_u64(0x707, u64::from(*name)), u64::from(ty.0)), u64::from(body.0)),
        KExpr::LetE { name, ty, val, body } => mix_u64(mix_u64(mix_u64(mix_u64(0x808, u64::from(*name)), u64::from(ty.0)), u64::from(val.0)), u64::from(body.0)),
        KExpr::Lit(KLiteral::Nat(s)) => hash_str_lit(0x909, s), KExpr::Lit(KLiteral::Str(s)) => hash_str_lit(0xa0a, s),
        KExpr::Proj { type_name, idx, struct_expr } => mix_u64(mix_u64(mix_u64(0xb0b, u64::from(*type_name)), *idx), u64::from(struct_expr.0)),
    }
}

struct KExprHashIndex { slots: Vec<u32>, max_probes: usize }
impl KExprHashIndex {
    fn new(initial_cap: usize) -> Self {
        let cap = if initial_cap == 0 { 0 } else { initial_cap.max(HASHCONS_MIN_TABLE_CAP).checked_next_power_of_two().unwrap_or(HASHCONS_MIN_TABLE_CAP) };
        Self { slots: vec![HASHCONS_EMPTY_SLOT; cap], max_probes: HASHCONS_MAX_PROBES }
    }
    fn find_empty_slot(slots: &[u32], max_probes: usize, hash: u64, ctx: &str) -> Result<usize, NoStdKernelError> {
        let (table_len, mut slot) = (slots.len(), open_addr_initial_slot(hash, slots.len()).ok_or_else(|| alloc_err("KExprArena empty hash table"))?);
        for _ in 0..max_probes.min(table_len) {
            if slots[slot] == HASHCONS_EMPTY_SLOT { return Ok(slot); }
            slot = open_addr_advance_slot(slot, table_len).ok_or_else(|| alloc_err("KExprArena slot advance overflow"))?;
        }
        Err(alloc_err(format!("KExprArena hash-consing probe cap exceeded {ctx} ({max_probes})")))
    }
    fn lookup_with_hash(&self, nodes: &[KExprNode], base_len: usize, expr: &KExpr, hash: u64) -> Result<Option<KExprId>, NoStdKernelError> {
        let table_len = self.slots.len();
        let Some(mut slot) = open_addr_initial_slot(hash, table_len) else { return Ok(None); };
        for _ in 0..self.max_probes.min(table_len) {
            let entry = self.slots[slot];
            if entry == HASHCONS_EMPTY_SLOT { return Ok(None); }
            let local_idx = entry as usize;
            req_k!(local_idx < nodes.len(), E_KERNEL_ALLOC_EXCEEDED, "KExprArena hash index OOB slot");
            if nodes[local_idx].expr == *expr {
                let gid = base_len.checked_add(local_idx).ok_or_else(|| alloc_err("KExprArena global ID overflow"))?;
                req_k!(gid < (HASHCONS_EMPTY_SLOT as usize), E_KERNEL_ALLOC_EXCEEDED, "KExprArena global ID sentinel collision");
                return Ok(Some(KExprId(gid as u32)));
            }
            slot = open_addr_advance_slot(slot, table_len).ok_or_else(|| alloc_err("KExprArena slot advance overflow"))?;
        }
        Err(alloc_err(format!("KExprArena hash-consing probe cap exceeded ({})", self.max_probes)))
    }
    fn grow_and_rehash(&mut self, nodes: &[KExprNode], max_nodes: usize) -> Result<(), NoStdKernelError> {
        let max_cap = max_nodes.saturating_mul(2).max(HASHCONS_MIN_TABLE_CAP).checked_next_power_of_two().ok_or_else(|| alloc_err("KExprArena hash cap overflow"))?;
        let next_cap = if self.slots.is_empty() { HASHCONS_MIN_TABLE_CAP.min(max_cap) } else { self.slots.len().checked_mul(2).ok_or_else(|| alloc_err("KExprArena hash growth overflow"))?.min(max_cap) };
        req_k!(next_cap > self.slots.len() && nodes.len() < next_cap, E_KERNEL_ALLOC_EXCEEDED, format!("KExprArena hash table reached bounded capacity ({})", self.slots.len()));
        let mut new_slots = vec![HASHCONS_EMPTY_SLOT; next_cap];
        for (idx, node) in nodes.iter().enumerate() {
            req_k!(idx < (HASHCONS_EMPTY_SLOT as usize), E_KERNEL_ALLOC_EXCEEDED, "KExprArena local index sentinel collision");
            let slot = Self::find_empty_slot(&new_slots, self.max_probes, hash_kexpr(&node.expr), "during rehash")?;
            new_slots[slot] = idx as u32;
        }
        self.slots = new_slots; Ok(())
    }
    fn reserve_empty_slot_with_hash(&mut self, nodes: &[KExprNode], hash: u64, max_nodes: usize) -> Result<usize, NoStdKernelError> {
        if open_addr_should_grow(nodes.len(), self.slots.len()) { self.grow_and_rehash(nodes, max_nodes)?; }
        Self::find_empty_slot(&self.slots, self.max_probes, hash, "on insert")
    }
}

struct KExprNode { expr: KExpr, loose_bvar_range: u32, has_fvar: bool }
struct FrozenExprArena { nodes: Vec<KExprNode>, intern: KExprHashIndex }
struct KExprArena<'base> { base: Option<&'base FrozenExprArena>, nodes: Vec<KExprNode>, intern: KExprHashIndex, max_nodes: usize }
impl<'base> KExprArena<'base> {
    fn new(max_nodes: usize) -> Self { Self { base: None, nodes: Vec::with_capacity(256), intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP), max_nodes } }
    fn with_base(base: &'base FrozenExprArena, max_delta_nodes: usize) -> Self { Self { base: Some(base), nodes: Vec::with_capacity(128), intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP), max_nodes: max_delta_nodes } }
    fn freeze(self) -> FrozenExprArena { FrozenExprArena { nodes: self.nodes, intern: self.intern } }
    fn base_len(&self) -> usize { self.base.map_or(0, |b| b.nodes.len()) }
    fn delta_len(&self) -> usize { self.nodes.len() }
    fn len(&self) -> usize { let bl = self.base_len(); check_checkpoint_base_le_total(bl, self.nodes.len()).unwrap_or_else(|_| bl.saturating_add(self.nodes.len())) }
    fn node(&self, id: KExprId) -> &KExprNode { layered_slot(self.base.map(|b| b.nodes.as_slice()), &self.nodes, id.0) }
    fn meta(&self, id: KExprId) -> ExprMeta { let n = self.node(id); ExprMeta { loose_bvar_range: n.loose_bvar_range, has_fvar: n.has_fvar } }
    fn get(&self, id: KExprId) -> &KExpr { &self.node(id).expr }
    fn loose_bvar_range(&self, id: KExprId) -> u32 { self.node(id).loose_bvar_range }
    fn has_fvar(&self, id: KExprId) -> bool { self.node(id).has_fvar }
    fn alloc(&mut self, expr: KExpr) -> Result<KExprId, NoStdKernelError> {
        let hash = hash_kexpr(&expr);
        if let Some(base) = self.base { if let Some(existing) = base.intern.lookup_with_hash(&base.nodes, 0, &expr, hash)? { return Ok(existing); } }
        let (base_len, max_nodes) = (self.base_len(), self.max_nodes);
        if let Some(existing) = self.intern.lookup_with_hash(&self.nodes, base_len, &expr, hash)? { return Ok(existing); }
        let id = check_arena_cap(base_len, self.nodes.len(), max_nodes, || format!("kernel expression arena exceeded limit ({max_nodes})"), "expression arena id overflow")?;
        req_k!(id != HASHCONS_EMPTY_SLOT && self.nodes.len() < (HASHCONS_EMPTY_SLOT as usize), E_KERNEL_ALLOC_EXCEEDED, "expression arena sentinel collision");
        let z = ExprMeta { loose_bvar_range: 0, has_fvar: false };
        let (kind, bvar_idx, c1, c2, c3) = match &expr {
            KExpr::BVar(idx) => (ExprNodeKind::BVar, *idx, z, z, z), KExpr::FVar(_) => (ExprNodeKind::FVar, 0, z, z, z),
            KExpr::Sort(_) => (ExprNodeKind::Sort, 0, z, z, z), KExpr::Const { name: _, us: _ } => (ExprNodeKind::Const, 0, z, z, z),
            KExpr::Lit(KLiteral::Nat(_)) => (ExprNodeKind::LitNat, 0, z, z, z), KExpr::Lit(KLiteral::Str(_)) => (ExprNodeKind::LitStr, 0, z, z, z),
            KExpr::App(f, a) => (ExprNodeKind::App, 0, self.meta(*f), self.meta(*a), z),
            KExpr::Lam { name: _, ty, body } => (ExprNodeKind::Lam, 0, self.meta(*ty), self.meta(*body), z),
            KExpr::ForallE { name: _, ty, body } => (ExprNodeKind::ForallE, 0, self.meta(*ty), self.meta(*body), z),
            KExpr::LetE { name: _, ty, val, body } => (ExprNodeKind::LetE, 0, self.meta(*ty), self.meta(*val), self.meta(*body)),
            KExpr::Proj { type_name: _, idx: _, struct_expr } => (ExprNodeKind::Proj, 0, self.meta(*struct_expr), z, z),
        };
        let ExprMeta { loose_bvar_range, has_fvar } = compute_expr_meta(kind, bvar_idx, c1, c2, c3).map_err(|_| alloc_err("expression BVar metadata overflow"))?;
        let slot = self.intern.reserve_empty_slot_with_hash(&self.nodes, hash, self.max_nodes)?;
        let local_idx = self.nodes.len() as u32;
        self.nodes.push(KExprNode { expr, loose_bvar_range, has_fvar }); self.intern.slots[slot] = local_idx; Ok(KExprId(id))
    }
    fn alloc_binder(&mut self, is_lam: bool, name: u32, ty: KExprId, body: KExprId) -> Result<KExprId, NoStdKernelError> { self.alloc(if is_lam { KExpr::Lam { name, ty, body } } else { KExpr::ForallE { name, ty, body } }) }
    fn mk_apps(&mut self, mut f: KExprId, args: &[KExprId]) -> Result<KExprId, NoStdKernelError> { for &a in args { f = self.alloc(KExpr::App(f, a))?; } Ok(f) }
    fn decompose_app(&self, mut e: KExprId) -> (KExprId, Vec<KExprId>) { let mut args = Vec::new(); while let KExpr::App(f, a) = *self.get(e) { args.push(a); e = f; } args.reverse(); (e, args) }
}

// ---- 2. Local Context, Big-Nat Helpers & Layered Environment Source ----
#[derive(Clone, Copy)] struct LocalDecl { id: u32, ty: KExprId, val: Option<KExprId> }
#[inline] fn is_canonical_decimal_nat(s: &str) -> bool { is_canonical_decimal_nat_bytes(s.as_bytes()) }
fn dec_decimal_str(s: &str) -> Option<String> {
    if !is_canonical_decimal_nat(s) || s == "0" { return None; }
    let mut digits: Vec<u8> = s.bytes().collect();
    for d in digits.iter_mut().rev() { if *d > b'0' { *d = d.saturating_sub(1); break; } *d = b'9'; }
    match digits.iter().position(|&b| b != b'0') { Some(idx) => core::str::from_utf8(&digits[idx..]).ok().map(String::from), None => Some("0".to_string()) }
}

const DELTA_NAME_BIT: u32 = 1u32 << 31;
const DELTA_ID_BIT: u64 = 1u64 << 63;
fn split_delta_segs(s: &str) -> Vec<(u8, &str, u64)> {
    if s.is_empty() { Vec::new() } else { s.split('.').map(|seg| seg.strip_prefix('#').filter(|n| is_canonical_decimal_nat(n)).and_then(|n| n.parse::<u64>().ok()).map_or((1u8, seg, 0u64), |v| (2u8, "", v))).collect() }
}
fn lookup_overlay_or_base<T>(overlay_val: Option<T>, verified: &BTreeSet<u32>, id: u32, base_fn: impl FnOnce() -> Option<T>) -> Option<T> { overlay_val.or_else(|| verified.contains(&id).then(base_fn).flatten()) }

#[derive(Clone, Copy)] enum KernelNameView<'a> { FullDag(&'a ExportDag), DeltaOverlay { checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay } }
impl<'a> KernelNameView<'a> {
    fn display(&self, name: u32) -> String { match *self { Self::FullDag(dag) => dag.names().display(name), Self::DeltaOverlay { checkpoint: _, overlay } if (name & DELTA_NAME_BIT) != 0 => overlay.display_delta_name(name), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.names().display(name) } }
    fn matches_dotted_str(&self, name: u32, expected: &str) -> bool { match *self { Self::FullDag(dag) => dag.names().matches_dotted_str(name, expected), Self::DeltaOverlay { checkpoint: _, overlay } if (name & DELTA_NAME_BIT) != 0 => overlay.matches_delta_name(name, expected), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.names().matches_dotted_str(name, expected) } }
    fn lookup_dotted(&self, dotted: &str) -> Option<u32> { match *self { Self::FullDag(dag) => dag.names().lookup_dotted(dotted), Self::DeltaOverlay { checkpoint, overlay } => checkpoint.lookup_name_by_display(dotted).or_else(|| overlay.delta_name_by_display.get(dotted).copied()) } }
}

#[derive(Clone, Copy)] enum KernelEnvSource<'a> { FullDag(&'a ExportDag), DeltaOverlay { checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay } }
impl<'a> KernelEnvSource<'a> {
    fn names(&self) -> KernelNameView<'a> { match *self { Self::FullDag(dag) => KernelNameView::FullDag(dag), Self::DeltaOverlay { checkpoint, overlay } => KernelNameView::DeltaOverlay { checkpoint, overlay } } }
    fn get_level(&self, id: u64) -> Option<ExportLevel> { match *self { Self::FullDag(dag) => dag.get_level(id), Self::DeltaOverlay { checkpoint: _, overlay } if (id & DELTA_ID_BIT) != 0 => overlay.levels.get(usize::try_from(id & !DELTA_ID_BIT).ok()?).copied(), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.get_level(id) } }
    fn get_expr(&self, id: u64) -> Option<&'a ExportExpr> { match *self { Self::FullDag(dag) => dag.get_expr(id), Self::DeltaOverlay { checkpoint: _, overlay } if (id & DELTA_ID_BIT) != 0 => overlay.exprs.get(usize::try_from(id & !DELTA_ID_BIT).ok()?), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.get_expr(id) } }
    fn get_decl(&self, name: u32) -> Option<&'a ExportDecl> { match *self { Self::FullDag(dag) => dag.get_decl(name), Self::DeltaOverlay { checkpoint, overlay } => overlay.decls.get(&name).or_else(|| checkpoint.verified_base_decl_ids.contains(&name).then(|| checkpoint.base_dag.get_decl(name)).flatten()) } }
    fn is_pinned_lean435_nested_decl(&self, name: u32) -> bool { match *self { Self::FullDag(dag) => dag.is_pinned_lean435_nested_decl(name), Self::DeltaOverlay { checkpoint, overlay } => !overlay.decls.contains_key(&name) && checkpoint.verified_base_decl_ids.contains(&name) && checkpoint.base_dag.is_pinned_lean435_nested_decl(name) } }
    fn inductive_siblings(&self, ty_name: u32) -> Option<&'a [u32]> { match *self { Self::FullDag(dag) => dag.inductive_siblings(ty_name), Self::DeltaOverlay { checkpoint, overlay } => lookup_overlay_or_base(overlay.inductive_siblings.get(&ty_name).map(Vec::as_slice), &checkpoint.verified_base_decl_ids, ty_name, || checkpoint.base_dag.inductive_siblings(ty_name)) } }
    fn hash_name_into(&self, name: u32, hasher: &mut blake3::Hasher) {
        match *self {
            Self::FullDag(dag) => dag.names().hash_into(name, hasher),
            Self::DeltaOverlay { checkpoint, overlay: _ } if (name & DELTA_NAME_BIT) == 0 => checkpoint.base_dag.names().hash_into(name, hasher),
            Self::DeltaOverlay { checkpoint: _, overlay } => {
                let disp = overlay.display_delta_name(name); let segs = split_delta_segs(&disp); hasher.update(&(segs.len() as u64).to_le_bytes());
                for (kind, s, v) in segs { if kind == 2 { hasher.update(&[2u8]); hasher.update(&v.to_le_bytes()); } else { hasher.update(&[1u8]); hasher.update(&(s.len() as u64).to_le_bytes()); hasher.update(s.as_bytes()); } }
            }
        }
    }
    fn cmp_names(&self, a: u32, b: u32) -> core::cmp::Ordering {
        if a == b { return core::cmp::Ordering::Equal; }
        match *self {
            Self::FullDag(dag) => dag.names().cmp_names(a, b),
            Self::DeltaOverlay { checkpoint, overlay: _ } if (a & DELTA_NAME_BIT) == 0 && (b & DELTA_NAME_BIT) == 0 => checkpoint.base_dag.names().cmp_names(a, b),
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => {
                let (da, db) = (self.names().display(a), self.names().display(b));
                let (sa, sb) = (split_delta_segs(&da), split_delta_segs(&db));
                for (xa, xb) in sa.iter().zip(sb.iter()) {
                    let ord = match (xa.0, xb.0) { (1, 1) => xa.1.cmp(xb.1), (2, 2) => xa.2.cmp(&xb.2), (1, 2) => core::cmp::Ordering::Less, (2, 1) => core::cmp::Ordering::Greater, _ => core::cmp::Ordering::Equal };
                    if ord != core::cmp::Ordering::Equal { return ord; }
                }
                sa.len().cmp(&sb.len())
            }
        }
    }
    fn compute_level_merkle_digest(&self, id: u64, memo: &mut BTreeMap<u64, [u8; 32]>, depth: usize) -> Result<[u8; 32], NoStdKernelError> {
        req_k!(depth <= MAX_NOSTD_EXPR_DEPTH, E_KERNEL_DEPTH_EXCEEDED, "universe level depth exceeded in Merkle digest");
        if let Some(&d) = memo.get(&id) { return Ok(d); }
        let (lvl, nd) = (self.get_level(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling level 0x{id:x}")))?, depth.saturating_add(1));
        let digest = match lvl {
            ExportLevel::Zero => hash_tagged_digests(b"noble-pcc-optb-level/v1\0zero", &[]),
            ExportLevel::Succ(a) => hash_tagged_digests(b"noble-pcc-optb-level/v1\0succ:", &[&self.compute_level_merkle_digest(a, memo, nd)?]),
            ExportLevel::Max(a, b) => hash_tagged_digests(b"noble-pcc-optb-level/v1\0max:", &[&self.compute_level_merkle_digest(a, memo, nd)?, &self.compute_level_merkle_digest(b, memo, nd)?]),
            ExportLevel::IMax(a, b) => hash_tagged_digests(b"noble-pcc-optb-level/v1\0imax:", &[&self.compute_level_merkle_digest(a, memo, nd)?, &self.compute_level_merkle_digest(b, memo, nd)?]),
            ExportLevel::Param(nm) => { let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-level/v1\0param:"); self.hash_name_into(nm, &mut h); *h.finalize().as_bytes() }
        };
        memo.insert(id, digest); Ok(digest)
    }
    fn compute_expr_merkle_digest(&self, id: u64, level_memo: &mut BTreeMap<u64, [u8; 32]>, expr_memo: &mut BTreeMap<u64, [u8; 32]>, depth: usize) -> Result<[u8; 32], NoStdKernelError> {
        req_k!(depth <= MAX_NOSTD_EXPR_DEPTH, E_KERNEL_DEPTH_EXCEEDED, "expr depth exceeded in Merkle digest");
        match *self {
            Self::FullDag(dag) => return dag.expr_merkle_digest(id).map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay { checkpoint, overlay: _ } if (id & DELTA_ID_BIT) == 0 => return checkpoint.base_dag.expr_merkle_digest(id).map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => {}
        }
        if let Some(&d) = expr_memo.get(&id) { return Ok(d); }
        let (expr, nd) = (self.get_expr(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expr 0x{id:x}")))?, depth.saturating_add(1));
        let digest = match expr {
            ExportExpr::MData { inner } => self.compute_expr_merkle_digest(*inner, level_memo, expr_memo, nd)?,
            ExportExpr::BVar(v) => hash_tagged_digests(b"noble-pcc-optb-expr/v2\0bvar:", &[&v.to_le_bytes()]),
            ExportExpr::Sort(lid) => hash_tagged_digests(b"noble-pcc-optb-expr/v2\0sort:", &[&self.compute_level_merkle_digest(*lid, level_memo, 0)?]),
            ExportExpr::Const { name, us } => {
                let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-expr/v2\0const:"); self.hash_name_into(*name, &mut h); h.update(&(us.len() as u64).to_le_bytes());
                for &u in us { h.update(&self.compute_level_merkle_digest(u, level_memo, 0)?); } *h.finalize().as_bytes()
            }
            ExportExpr::App { fn_expr: a, arg_expr: b } | ExportExpr::Lam { binder_name: _, binder_info: _, ty: a, body: b } | ExportExpr::ForallE { binder_name: _, binder_info: _, ty: a, body: b } => {
                let tag: &[u8] = match expr { ExportExpr::App { fn_expr: _, arg_expr: _ } => b"noble-pcc-optb-expr/v2\0app:", ExportExpr::Lam { binder_name: _, binder_info: _, ty: _, body: _ } => b"noble-pcc-optb-expr/v2\0lam:", _ => b"noble-pcc-optb-expr/v2\0forall:" };
                hash_tagged_digests(tag, &[&self.compute_expr_merkle_digest(*a, level_memo, expr_memo, nd)?, &self.compute_expr_merkle_digest(*b, level_memo, expr_memo, nd)?])
            }
            ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => hash_tagged_digests(b"noble-pcc-optb-expr/v2\0let:", &[&self.compute_expr_merkle_digest(*ty, level_memo, expr_memo, nd)?, &self.compute_expr_merkle_digest(*val, level_memo, expr_memo, nd)?, &self.compute_expr_merkle_digest(*body, level_memo, expr_memo, nd)?]),
            ExportExpr::Proj { type_name, idx, struct_expr } => {
                let sh = self.compute_expr_merkle_digest(*struct_expr, level_memo, expr_memo, nd)?;
                let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-expr/v2\0proj:"); self.hash_name_into(*type_name, &mut h); h.update(&idx.to_le_bytes()); h.update(&sh); *h.finalize().as_bytes()
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) | ExportExpr::Lit(ExportLit::StrVal(s)) => hash_tagged_digests(if matches!(expr, ExportExpr::Lit(ExportLit::NatVal(_))) { b"noble-pcc-optb-expr/v2\0nat:" } else { b"noble-pcc-optb-expr/v2\0str:" }, &[&(s.len() as u64).to_le_bytes(), s.as_bytes()]),
        };
        expr_memo.insert(id, digest); Ok(digest)
    }
    fn collect_expr_const_deps(&self, root_id: u64, deps: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> { collect_expr_deps_in_env(self, root_id, false, deps).map_err(|e| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, e.message)) }
    fn compute_transitive_decl_digest_inner(&self, name: u32, visiting: &mut BTreeSet<u32>, decl_memo: &mut BTreeMap<u32, [u8; 32]>, level_memo: &mut BTreeMap<u64, [u8; 32]>, expr_memo: &mut BTreeMap<u64, [u8; 32]>, decl_depth: usize) -> Result<([u8; 32], bool), NoStdKernelError> {
        req_k!(decl_depth <= MAX_NOSTD_EXPR_DEPTH, E_KERNEL_DEPTH_EXCEEDED, "decl depth exceeded in Merkle digest");
        if visiting.contains(&name) { let mut cyc = blake3::Hasher::new(); cyc.update(b"noble-pcc-optb-cycle/v1\0"); self.hash_name_into(name, &mut cyc); return Ok((*cyc.finalize().as_bytes(), true)); }
        if let Some(&cached) = decl_memo.get(&name) { return Ok((cached, false)); }
        let decl = self.get_decl(name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("decl `{}` absent", self.names().display(name))))?;
        let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *decl;
        visiting.insert(name);
        let (mut hasher, mut deps) = (blake3::Hasher::new(), BTreeSet::new());
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes()); hasher.update(&[0u8]); hasher.update(kind.as_str().as_bytes()); hasher.update(&[0u8]);
        self.hash_name_into(name, &mut hasher); hasher.update(&(level_params.len() as u64).to_le_bytes());
        for &lp in level_params { self.hash_name_into(lp, &mut hasher); }
        hasher.update(&self.compute_expr_merkle_digest(type_expr, level_memo, expr_memo, 0)?); self.collect_expr_const_deps(type_expr, &mut deps)?;
        match value_expr {
            Some(v) => { hasher.update(&[1u8]); hasher.update(&self.compute_expr_merkle_digest(v, level_memo, expr_memo, 0)?); self.collect_expr_const_deps(v, &mut deps)?; }
            None => { hasher.update(&[0u8]); }
        }
        if let Some(siblings) = self.inductive_siblings(name) {
            for &sib in siblings.iter().filter(|&&s| s != name) {
                if let Some(ExportDecl { name: _, kind: skind, level_params: ref slps, type_expr: s_ty, value_expr: _, detail: _ }) = self.get_decl(sib) {
                    hasher.update(b"ind-sib:"); hasher.update(skind.as_str().as_bytes()); hasher.update(&[0u8]);
                    self.hash_name_into(sib, &mut hasher); hasher.update(&(slps.len() as u64).to_le_bytes());
                    for &lp in slps { self.hash_name_into(lp, &mut hasher); }
                    hasher.update(&self.compute_expr_merkle_digest(*s_ty, level_memo, expr_memo, 0)?); self.collect_expr_const_deps(*s_ty, &mut deps)?;
                }
            }
            for &sib in siblings { deps.remove(&sib); }
        }
        let mut ordered_deps: Vec<u32> = deps.into_iter().collect(); ordered_deps.sort_by(|&a, &b| self.cmp_names(a, b));
        let mut hit_cycle = false; hasher.update(&(ordered_deps.len() as u64).to_le_bytes());
        for dep in ordered_deps {
            if self.get_decl(dep).is_some() {
                let (dd, dc) = self.compute_transitive_decl_digest_inner(dep, visiting, decl_memo, level_memo, expr_memo, decl_depth.saturating_add(1))?;
                hit_cycle |= dc; hasher.update(b"dep:"); self.hash_name_into(dep, &mut hasher); hasher.update(&dd);
            } else { hasher.update(b"ext:"); self.hash_name_into(dep, &mut hasher); }
        }
        visiting.remove(&name); let digest = *hasher.finalize().as_bytes();
        if !hit_cycle { decl_memo.insert(name, digest); }
        Ok((digest, hit_cycle))
    }
    fn compute_transitive_decl_digest_by_id(&self, decl_id: u32) -> Result<[u8; 32], NoStdKernelError> {
        match *self {
            Self::FullDag(dag) => dag.compute_transitive_decl_digest(&dag.names().display(decl_id)).map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay { checkpoint, overlay } if !overlay.decls.contains_key(&decl_id) && checkpoint.verified_base_decl_ids.contains(&decl_id) => checkpoint.base_dag.compute_transitive_decl_digest(&checkpoint.base_dag.names().display(decl_id)).map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => Ok(self.compute_transitive_decl_digest_inner(decl_id, &mut BTreeSet::new(), &mut BTreeMap::new(), &mut BTreeMap::new(), &mut BTreeMap::new(), 0)?.0),
        }
    }
    fn compute_transitive_decl_digest(&self, decl_name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let id = self.names().lookup_dotted(decl_name).ok_or_else(|| OptionBNoStdError::new(crate::option_b_dag::E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("decl `{decl_name}` absent")))?;
        self.compute_transitive_decl_digest_by_id(id).map_err(|e| OptionBNoStdError::new(e.code, e.message))
    }
}
impl AstEnvView for KernelEnvSource<'_> {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> { self.get_level(id) }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> { self.get_expr(id) }
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool { self.names().matches_dotted_str(name, expected) }
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32> { self.names().lookup_dotted(dotted) }
}
struct DeltaEnvOverlay { delta_names: Vec<String>, delta_name_by_display: BTreeMap<String, u32>, levels: Vec<ExportLevel>, exprs: Vec<ExportExpr>, decls: BTreeMap<u32, ExportDecl>, decl_order: Vec<u32>, inductive_siblings: BTreeMap<u32, Vec<u32>> }
impl DeltaEnvOverlay {
    fn display_delta_name(&self, id: u32) -> String { self.delta_names.get((id & !DELTA_NAME_BIT) as usize).cloned().unwrap_or_default() }
    fn matches_delta_name(&self, id: u32, expected: &str) -> bool { self.delta_names.get((id & !DELTA_NAME_BIT) as usize).is_some_and(|s| s.as_str() == expected) }
}

// ---- 3. Embedded CIC Typechecker Engine ----
struct KernelChecker<'a, O: UnfoldObserver = NoOpUnfoldObserver> {
    dag: KernelEnvSource<'a>, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O, steps: u64,
    levels: KLevelArena<'a>, exprs: KExprArena<'a>,
    base_export_level_map: Option<&'a BTreeMap<u64, KLevelId>>, base_export_expr_map: Option<&'a BTreeMap<u64, KExprId>>,
    export_level_map: BTreeMap<u64, KLevelId>, export_expr_map: BTreeMap<u64, KExprId>, lctx: Vec<LocalDecl>, next_fvar: u32,
    base_checked_type_cache: Option<&'a BTreeMap<KExprId, KExprId>>, base_inferred_type_cache: Option<&'a BTreeMap<KExprId, KExprId>>, base_closed_whnf_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    checked_type_cache: BTreeMap<KExprId, KExprId>, inferred_type_cache: BTreeMap<KExprId, KExprId>, closed_whnf_cache: BTreeMap<KExprId, KExprId>,
    decl_checked_type_cache: BTreeMap<KExprId, KExprId>, decl_inferred_type_cache: BTreeMap<KExprId, KExprId>, decl_whnf_cache: BTreeMap<KExprId, KExprId>, decl_def_eq_true_cache: BTreeSet<(KExprId, KExprId)>,
    nm_nat: Option<u32>, nm_nat_zero: Option<u32>, nm_nat_succ: Option<u32>, nm_string: Option<u32>, nm_bool_true: Option<u32>, nm_bool_false: Option<u32>,
    nat_pin_ok: Option<bool>, string_pin_ok: Option<bool>, nat_op_pin_ok: [Option<bool>; 8], env_epoch: u64, base_env_epoch: u64,
}
#[derive(Clone, Copy)] enum OffsetRewrite<'s> { Instantiate(&'s [KExprId]), AbstractFVar(u32) }
struct IndDetailRef<'a> { decl: &'a ExportDecl, num_params: u64, num_indices: u64, all: &'a [u32], ctors: &'a [u32], is_rec: bool, is_reflexive: bool, num_nested: u64 }
struct CtorDetailRef<'a> { decl: &'a ExportDecl, induct: u32, cidx: u64, num_params: u64, num_fields: u64 }

fn lookup_export_cache<V: Copy>(base: Option<&BTreeMap<u64, V>>, delta: &BTreeMap<u64, V>, export_id: u64) -> Option<V> {
    ((export_id & DELTA_ID_BIT) == 0).then(|| base.and_then(|m| m.get(&export_id).copied())).flatten().or_else(|| delta.get(&export_id).copied())
}
fn push_kexpr_children(expr: &KExpr, nd: usize, worklist: &mut Vec<(KExprId, usize)>) {
    match *expr {
        KExpr::App(f, a) => worklist.extend([(a, nd), (f, nd)]),
        KExpr::Lam { name: _, ty, body } | KExpr::ForallE { name: _, ty, body } => worklist.extend([(body, nd), (ty, nd)]),
        KExpr::LetE { name: _, ty, val, body } => worklist.extend([(body, nd), (val, nd), (ty, nd)]),
        KExpr::Proj { type_name: _, idx: _, struct_expr } => worklist.push((struct_expr, nd)),
        KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => {}
    }
}

impl<'a, O: UnfoldObserver> KernelChecker<'a, O> {
    fn from_parts(env: KernelEnvSource<'a>, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O, checkpoint: Option<&'a BaseEnvCheckpoint>, overlay_decls_len: usize) -> Self {
        let (names, use_base, mut nat_op_pin_ok) = (env.names(), eval_mode.uses_memos_and_fastpaths(), [None; 8]);
        let (base_env_epoch, env_epoch) = match checkpoint {
            Some(cp) => {
                for (slot, &val) in cp.nat_op_pin_ok.iter().enumerate() { if val { nat_op_pin_ok[slot] = Some(true); } }
                let c = cp.closure_blake3; let be = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
                (be, be ^ (overlay_decls_len as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1)
            }
            None => (0, 1),
        };
        Self {
            dag: env, limits, eval_mode, observer, steps: 0,
            levels: checkpoint.map_or_else(|| KLevelArena::new(limits.max_expr_nodes), |cp| KLevelArena::with_base(&cp.levels, limits.max_expr_nodes)),
            exprs: checkpoint.map_or_else(|| KExprArena::new(limits.max_expr_nodes), |cp| KExprArena::with_base(&cp.exprs, limits.max_expr_nodes)),
            base_export_level_map: checkpoint.map(|cp| &cp.export_level_map), base_export_expr_map: checkpoint.map(|cp| &cp.export_expr_map),
            export_level_map: BTreeMap::new(), export_expr_map: BTreeMap::new(), lctx: Vec::with_capacity(64), next_fvar: 1,
            base_checked_type_cache: checkpoint.filter(|_| use_base).map(|cp| &cp.checked_type_cache), base_inferred_type_cache: checkpoint.filter(|_| use_base).map(|cp| &cp.inferred_type_cache),
            base_closed_whnf_cache: checkpoint.filter(|_| use_base).map(|cp| &cp.closed_whnf_cache), checked_type_cache: BTreeMap::new(), inferred_type_cache: BTreeMap::new(), closed_whnf_cache: BTreeMap::new(),
            decl_checked_type_cache: BTreeMap::new(), decl_inferred_type_cache: BTreeMap::new(), decl_whnf_cache: BTreeMap::new(), decl_def_eq_true_cache: BTreeSet::new(),
            nm_nat: names.lookup_dotted("Nat"), nm_nat_zero: names.lookup_dotted("Nat.zero"), nm_nat_succ: names.lookup_dotted("Nat.succ"),
            nm_string: names.lookup_dotted("String"), nm_bool_true: names.lookup_dotted("Bool.true"), nm_bool_false: names.lookup_dotted("Bool.false"),
            nat_pin_ok: checkpoint.and_then(|cp| cp.nat_pin_ok.then_some(true)), string_pin_ok: checkpoint.and_then(|cp| cp.string_pin_ok.then_some(true)), nat_op_pin_ok, env_epoch, base_env_epoch,
        }
    }
    fn new_with_mode_and_observer(dag: &'a ExportDag, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O) -> Self { Self::from_parts(KernelEnvSource::FullDag(dag), limits, eval_mode, observer, None, 0) }
    fn new_with_delta_mode_and_observer(checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O) -> Self { Self::from_parts(KernelEnvSource::DeltaOverlay { checkpoint, overlay }, limits, eval_mode, observer, Some(checkpoint), overlay.decls.len()) }
    fn get_ind_opt(&self, name: u32) -> Option<IndDetailRef<'a>> {
        let decl = self.dag.get_decl(name)?;
        match decl.detail { ExportDeclDetail::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested } => Some(IndDetailRef { decl, num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested }), _ => None }
    }
    fn get_ctor_opt(&self, name: u32) -> Option<CtorDetailRef<'a>> {
        let decl = self.dag.get_decl(name)?;
        match decl.detail { ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => Some(CtorDetailRef { decl, induct, cidx, num_params, num_fields }), _ => None }
    }
    fn require_ind(&self, name: u32, code: &'static str, msg: impl FnOnce() -> String) -> Result<IndDetailRef<'a>, NoStdKernelError> { self.get_ind_opt(name).ok_or_else(|| NoStdKernelError::new(code, msg())) }
    fn require_ctor(&self, name: u32, code: &'static str, msg: impl FnOnce() -> String) -> Result<CtorDetailRef<'a>, NoStdKernelError> { match self.get_ctor_opt(name) { Some(c) => Ok(c), None => kfail(code, msg()) } }

    #[inline] fn lookup_closed_memo(&self, e: KExprId, kind: MemoCacheKind) -> Option<KExprId> {
        if !self.eval_mode.uses_memos_and_fastpaths() { return None; }
        let (lbr, has_fv) = (self.exprs.loose_bvar_range(e), self.exprs.has_fvar(e));
        if !is_expr_closed_for_memo(lbr, has_fv) { return None; }
        let query = ClosedTermCacheKey { env_epoch: self.env_epoch, univ_context_hash: 0, expr_id: e.0, kind };
        let (local_map, base_map) = match kind { MemoCacheKind::ClosedWhnf => (&self.closed_whnf_cache, self.base_closed_whnf_cache), MemoCacheKind::CheckedType => (&self.checked_type_cache, self.base_checked_type_cache), MemoCacheKind::InferredType => (&self.inferred_type_cache, self.base_inferred_type_cache) };
        for (map_opt, epoch, allow_base) in [(Some(local_map), self.env_epoch, false), (base_map, self.base_env_epoch, true)] {
            if let Some(&cached) = map_opt.and_then(|m| m.get(&e)) {
                let entry = ClosedTermCacheKey { env_epoch: epoch, univ_context_hash: 0, expr_id: e.0, kind };
                if decide_memo_lookup(entry, query, lbr, has_fv, allow_base, self.base_env_epoch) { return Some(cached); }
            }
        }
        None
    }
    #[inline] fn budget_state(&self) -> DriverBudgetState { DriverBudgetState { steps: self.steps, max_steps: self.limits.max_steps, max_depth: self.limits.max_depth } }
    #[inline] fn axiom_denial_code(&self) -> &'static str { match self.dag { KernelEnvSource::FullDag(_) => E_KERNEL_FORBIDDEN_AXIOM, KernelEnvSource::DeltaOverlay { checkpoint: _, overlay: _ } => E_DELTA_FORBIDDEN_AXIOM } }
    #[inline] fn is_delta_decl_id(&self, name: u32) -> bool { match self.dag { KernelEnvSource::FullDag(_) => false, KernelEnvSource::DeltaOverlay { checkpoint: _, overlay } => overlay.decls.contains_key(&name) } }
    #[inline] fn map_driver_step_err(&self, err: DriverCoreError) -> NoStdKernelError {
        let (code, msg): (&'static str, String) = match err {
            DriverCoreError::DepthExceeded => (E_KERNEL_DEPTH_EXCEEDED, format!("kernel logical depth exceeded ({})", self.limits.max_depth)),
            DriverCoreError::FuelExhausted | DriverCoreError::InvalidLimits => (E_KERNEL_FUEL_EXHAUSTED, format!("kernel step fuel exhausted ({})", self.limits.max_steps)),
            DriverCoreError::UniverseArityMismatch => (E_KERNEL_UNIVERSE_ARITY_MISMATCH, "universe parameter arity mismatch".into()),
            DriverCoreError::InvalidNatLit => (E_KERNEL_INVALID_NAT_LIT, "invalid Nat literal".into()),
            DriverCoreError::UnboundBVar => (E_KERNEL_UNBOUND_BVAR, "unbound de Bruijn variable".into()),
            DriverCoreError::UnknownConst => (E_KERNEL_UNKNOWN_CONST, "reference to unknown constant".into()),
            DriverCoreError::NotAType => (E_KERNEL_NOT_A_TYPE, "expression is not a type (Sort u)".into()),
            DriverCoreError::NotAFunction => (E_KERNEL_NOT_A_FUNCTION, "application head is not a function".into()),
            DriverCoreError::TheoremNotProp => (E_KERNEL_THEOREM_NOT_PROP, "theorem type does not live in Prop".into()),
            DriverCoreError::ForbiddenAxiom | DriverCoreError::ForgedAxiomDigest => (self.axiom_denial_code(), "forbidden or forged axiom".into()),
            DriverCoreError::InvalidProj => (E_KERNEL_INVALID_PROJ, "invalid structure projection".into()),
            DriverCoreError::IllegalPropElim => (E_KERNEL_ILLEGAL_PROP_ELIM, "illegal Prop elimination".into()),
            DriverCoreError::InvalidQuot => (E_KERNEL_INVALID_QUOT, "invalid quotient declaration".into()),
            DriverCoreError::InvalidInd | DriverCoreError::UnpinnedNestedInductive | DriverCoreError::UnpinnedLiteralType => (E_KERNEL_INVALID_IND, "invalid inductive declaration".into()),
            DriverCoreError::InvalidCtor | DriverCoreError::NonStrictlyPositive => (E_KERNEL_INVALID_CTOR, "invalid constructor declaration".into()),
            DriverCoreError::InvalidRec => (E_KERNEL_INVALID_REC, "invalid recursor declaration".into()),
            DriverCoreError::DuplicateLevelParam => (E_KERNEL_UNBOUND_LEVEL_PARAM, "duplicate or unbound universe level param".into()),
            DriverCoreError::ArenaCapacityExceeded => (E_KERNEL_ALLOC_EXCEEDED, "arena capacity exceeded".into()),
            DriverCoreError::DeclLimitExceeded => (E_KERNEL_DECL_LIMIT_EXCEEDED, "declaration limit exceeded".into()),
            DriverCoreError::TypeMismatch | DriverCoreError::InvalidDecl | DriverCoreError::DeltaBaseHashMismatch | DriverCoreError::DeltaBaseCountMismatch | DriverCoreError::DeltaShadowsBaseDecl | DriverCoreError::DeltaDuplicateDecl | DriverCoreError::DeltaDagCycle | DriverCoreError::StatementBindingInvalid => (E_KERNEL_TYPE_MISMATCH, "kernel driver check rejected".into()),
        };
        NoStdKernelError::new(code, msg)
    }

    fn verify_pinned_builtin_ind(&self, nm_opt: Option<u32>, expected_ctors: usize, expected_is_rec: bool, dotted: &str, verify_digest: fn(bool, &[u8; 32]) -> bool) -> bool {
        let structural_ok = nm_opt.and_then(|nm| self.get_ind_opt(nm)).is_some_and(|i| i.decl.level_params.is_empty() && i.num_params == 0 && i.num_indices == 0 && !i.is_reflexive && i.num_nested == 0 && i.ctors.len() == expected_ctors && i.is_rec == expected_is_rec);
        self.dag.compute_transitive_decl_digest(dotted).is_ok_and(|d| verify_digest(structural_ok, &d))
    }
    fn is_pinned_builtin(&mut self, is_string: bool) -> bool {
        if let Some(c) = if is_string { self.string_pin_ok } else { self.nat_pin_ok } { return c; }
        let ok = if is_string { self.verify_pinned_builtin_ind(self.nm_string, 1, false, "String", verify_pinned_string_digest) } else { self.verify_pinned_builtin_ind(self.nm_nat, 2, true, "Nat", verify_pinned_nat_digest) };
        if is_string { self.string_pin_ok = Some(ok); } else { self.nat_pin_ok = Some(ok); } ok
    }
    fn is_pinned_lean435_nat(&mut self) -> bool { self.is_pinned_builtin(false) }
    fn is_pinned_lean435_string(&mut self) -> bool { self.is_pinned_builtin(true) }
    fn is_pinned_lean435_nat_op(&mut self, op: NatBuiltinOp) -> bool {
        if !self.is_pinned_lean435_nat() { return false; }
        let slot = op as usize;
        if let Some(c) = self.nat_op_pin_ok[slot] { return c; }
        let ok = self.dag.compute_transitive_decl_digest(op.meta().0).is_ok_and(|d| verify_pinned_nat_op_digest(op as u8, true, &d));
        self.nat_op_pin_ok[slot] = Some(ok); ok
    }
    #[inline] fn consume_step(&mut self) -> Result<(), NoStdKernelError> { self.steps = consume_fuel(self.steps, self.limits.max_steps).map_err(|_| NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, format!("fuel exhausted ({})", self.limits.max_steps)))?; Ok(()) }
    #[inline] fn check_depth(&self, depth: usize) -> Result<(), NoStdKernelError> { check_depth_bound(depth, self.limits.max_depth).map_err(|_| NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, format!("depth exceeded ({})", self.limits.max_depth))) }
    #[inline] fn check_budget(&mut self, depth: usize) -> Result<(), NoStdKernelError> { self.steps = check_driver_depth_and_step(self.budget_state(), depth).map_err(|err| self.map_driver_step_err(err))?.steps; Ok(()) }

    fn import_level(&mut self, export_id: u64, allowed_params: Option<&BTreeSet<u32>>, depth: usize) -> Result<KLevelId, NoStdKernelError> {
        self.check_depth(depth)?; self.consume_step()?;
        if allowed_params.is_none() { if let Some(kid) = lookup_export_cache(self.base_export_level_map, &self.export_level_map, export_id) { return Ok(kid); } }
        let (raw, nd) = (self.dag.get_level(export_id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling level {export_id}")))?, depth.saturating_add(1));
        let kid = match raw {
            ExportLevel::Zero => self.levels.zero(),
            ExportLevel::Succ(a) => { let ka = self.import_level(a, allowed_params, nd)?; self.levels.succ(ka)? }
            ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => { let (ka, kb) = (self.import_level(a, allowed_params, nd)?, self.import_level(b, allowed_params, nd)?); if matches!(raw, ExportLevel::Max(_, _)) { self.levels.mk_max(ka, kb)? } else { self.levels.mk_imax(ka, kb)? } }
            ExportLevel::Param(nm) => { req_k!(!allowed_params.is_some_and(|a| !a.contains(&nm)), E_KERNEL_UNBOUND_LEVEL_PARAM, format!("unbound level param `{}`", self.dag.names().display(nm))); self.levels.alloc(KLevel::Param(nm))? }
        };
        if allowed_params.is_none() { self.export_level_map.insert(export_id, kid); }
        Ok(kid)
    }
    fn validate_expr_level_params(&mut self, root_id: u64, allowed: &BTreeSet<u32>) -> Result<(), NoStdKernelError> {
        let (mut stack, mut visited) = (vec![root_id], BTreeSet::new());
        while let Some(id) = stack.pop() {
            if !visited.insert(id) { continue; }
            self.consume_step()?;
            let expr = self.dag.get_expr(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expr {id}")))?;
            match expr {
                ExportExpr::Sort(lid) => { let _ = self.import_level(*lid, Some(allowed), 0)?; }
                ExportExpr::Const { name: _, us } => us.iter().try_for_each(|&u| self.import_level(u, Some(allowed), 0).map(|_| ()))?,
                ExportExpr::Lit(ExportLit::NatVal(s)) if !is_canonical_decimal_nat(s) => return kfail(E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")),
                _ => push_export_expr_children(expr, &mut stack),
            }
        }
        Ok(())
    }
    fn import_expr(&mut self, export_id: u64, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?; self.consume_step()?;
        if let Some(kid) = lookup_export_cache(self.base_export_expr_map, &self.export_expr_map, export_id) { return Ok(kid); }
        let (expr, nd) = (self.dag.get_expr(export_id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expr {export_id}")))?, depth.saturating_add(1));
        let kid = match expr {
            ExportExpr::MData { inner } => self.import_expr(*inner, nd)?,
            ExportExpr::BVar(idx) => self.exprs.alloc(KExpr::BVar(u32::try_from(*idx).map_err(|_| NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, "BVar > u32"))?))?,
            ExportExpr::Sort(lid) => { let kl = self.import_level(*lid, None, nd)?; self.exprs.alloc(KExpr::Sort(kl))? }
            ExportExpr::Const { name, us } => { let kus = us.iter().map(|&u| self.import_level(u, None, nd)).collect::<Result<Vec<_>, _>>()?; self.exprs.alloc(KExpr::Const { name: *name, us: kus })? }
            ExportExpr::App { fn_expr, arg_expr } => { let (kf, ka) = (self.import_expr(*fn_expr, nd)?, self.import_expr(*arg_expr, nd)?); self.exprs.alloc(KExpr::App(kf, ka))? }
            ExportExpr::Lam { binder_name, binder_info: _, ty, body } | ExportExpr::ForallE { binder_name, binder_info: _, ty, body } => {
                let is_lam = matches!(expr, ExportExpr::Lam { binder_name: _, binder_info: _, ty: _, body: _ });
                let (kt, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*body, nd)?);
                self.exprs.alloc_binder(is_lam, *binder_name, kt, kb)?
            }
            ExportExpr::LetE { decl_name, ty, val, body, nondep: _ } => { let (kt, kv, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*val, nd)?, self.import_expr(*body, nd)?); self.exprs.alloc(KExpr::LetE { name: *decl_name, ty: kt, val: kv, body: kb })? }
            ExportExpr::Lit(ExportLit::NatVal(s)) => { req_k!(is_canonical_decimal_nat(s), E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")); self.exprs.alloc(KExpr::Lit(KLiteral::Nat(s.clone())))? }
            ExportExpr::Lit(ExportLit::StrVal(s)) => self.exprs.alloc(KExpr::Lit(KLiteral::Str(s.clone())))?,
            ExportExpr::Proj { type_name, idx, struct_expr } => { let ks = self.import_expr(*struct_expr, nd)?; self.exprs.alloc(KExpr::Proj { type_name: *type_name, idx: *idx, struct_expr: ks })? }
        };
        self.export_expr_map.insert(export_id, kid); Ok(kid)
    }

    fn instantiate_rev(&mut self, e: KExprId, subst: &[KExprId], offset: u32, depth: usize) -> Result<KExprId, NoStdKernelError> { self.rewrite_offset_memo(e, OffsetRewrite::Instantiate(subst), offset, depth, &mut BTreeMap::new()) }
    fn instantiate1(&mut self, e: KExprId, val: KExprId) -> Result<KExprId, NoStdKernelError> { self.instantiate_rev(e, &[val], 0, 0) }
    fn abstract_fvar(&mut self, e: KExprId, fvar_id: u32, offset: u32, depth: usize) -> Result<KExprId, NoStdKernelError> { self.rewrite_offset_memo(e, OffsetRewrite::AbstractFVar(fvar_id), offset, depth, &mut BTreeMap::new()) }
    fn alloc_if_changed_app(&mut self, orig: KExprId, f: KExprId, a: KExprId, nf: KExprId, na: KExprId) -> Result<KExprId, NoStdKernelError> { if nf == f && na == a { Ok(orig) } else { self.exprs.alloc(KExpr::App(nf, na)) } }
    fn alloc_if_changed_binder(&mut self, orig: KExprId, is_lam: bool, name: u32, ty: KExprId, body: KExprId, nt: KExprId, nb: KExprId) -> Result<KExprId, NoStdKernelError> { if nt == ty && nb == body { Ok(orig) } else { self.exprs.alloc_binder(is_lam, name, nt, nb) } }
    fn alloc_if_changed_let(&mut self, orig: KExprId, name: u32, old: (KExprId, KExprId, KExprId), new: (KExprId, KExprId, KExprId)) -> Result<KExprId, NoStdKernelError> { if new == old { Ok(orig) } else { self.exprs.alloc(KExpr::LetE { name, ty: new.0, val: new.1, body: new.2 }) } }
    fn alloc_if_changed_proj(&mut self, orig: KExprId, type_name: u32, idx: u64, old: KExprId, new: KExprId) -> Result<KExprId, NoStdKernelError> { if new == old { Ok(orig) } else { self.exprs.alloc(KExpr::Proj { type_name, idx, struct_expr: new }) } }

    fn rewrite_offset_memo(&mut self, e: KExprId, mode: OffsetRewrite<'_>, offset: u32, depth: usize, memo: &mut BTreeMap<(KExprId, u32), KExprId>) -> Result<KExprId, NoStdKernelError> {
        if self.eval_mode.uses_memos_and_fastpaths() {
            let skip = match mode { OffsetRewrite::Instantiate(subst) => can_skip_instantiate(self.exprs.loose_bvar_range(e), offset, subst.len()), OffsetRewrite::AbstractFVar(_) => can_skip_abstract_fvar(self.exprs.has_fvar(e), self.exprs.loose_bvar_range(e), offset) };
            if skip { return Ok(e); }
            if let Some(&cached) = memo.get(&(e, offset)) { return Ok(cached); }
        } else if matches!(mode, OffsetRewrite::Instantiate(subst) if subst.is_empty()) { return Ok(e); }
        self.check_budget(depth)?; let nd = depth.saturating_add(1);
        let res = match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => match mode {
                OffsetRewrite::Instantiate(subst) => match classify_instantiate_rev_bvar(idx, offset, subst.len()).map_err(|_| alloc_err("BVar subst overflow"))? {
                    SubstBVarAction::KeepBound => { check_bvar_within_depth(idx, offset).map_err(|_| NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, format!("BVar({idx}) > {offset}")))?; e }
                    SubstBVarAction::ReplaceWithSubst { subst_pos } => subst[subst_pos],
                    SubstBVarAction::ShiftDown { new_idx } => self.exprs.alloc(KExpr::BVar(new_idx))?,
                },
                OffsetRewrite::AbstractFVar(_) => { let sh = shift_bvar_up_for_abstract(idx, offset).map_err(|_| alloc_err("BVar shift overflow"))?; if sh == idx { e } else { self.exprs.alloc(KExpr::BVar(sh))? } }
            },
            KExpr::FVar(id) => match mode { OffsetRewrite::AbstractFVar(fid) if id == fid => self.exprs.alloc(KExpr::BVar(offset))?, OffsetRewrite::Instantiate(_) | OffsetRewrite::AbstractFVar(_) => e },
            KExpr::App(f, a) => { let (nf, na) = (self.rewrite_offset_memo(f, mode, offset, nd, memo)?, self.rewrite_offset_memo(a, mode, offset, nd, memo)?); self.alloc_if_changed_app(e, f, a, nf, na)? }
            KExpr::Lam { name, ty, body } | KExpr::ForallE { name, ty, body } => {
                let (is_lam, next_off) = (matches!(self.exprs.get(e), KExpr::Lam { name: _, ty: _, body: _ }), checked_next_binder_offset(offset).map_err(|_| NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "binder offset overflow"))?);
                let (nt, nb) = (self.rewrite_offset_memo(ty, mode, offset, nd, memo)?, self.rewrite_offset_memo(body, mode, next_off, nd, memo)?);
                self.alloc_if_changed_binder(e, is_lam, name, ty, body, nt, nb)?
            }
            KExpr::LetE { name, ty, val, body } => {
                let next_off = checked_next_binder_offset(offset).map_err(|_| NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "binder offset overflow"))?;
                let (nt, nv, nb) = (self.rewrite_offset_memo(ty, mode, offset, nd, memo)?, self.rewrite_offset_memo(val, mode, offset, nd, memo)?, self.rewrite_offset_memo(body, mode, next_off, nd, memo)?);
                self.alloc_if_changed_let(e, name, (ty, val, body), (nt, nv, nb))?
            }
            KExpr::Proj { type_name, idx, struct_expr } => { let ns = self.rewrite_offset_memo(struct_expr, mode, offset, nd, memo)?; self.alloc_if_changed_proj(e, type_name, idx, struct_expr, ns)? }
            KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => e,
        };
        if self.eval_mode.uses_memos_and_fastpaths() && memo.len() < 65_536 { memo.insert((e, offset), res); }
        Ok(res)
    }
    fn inst_expr_levels(&mut self, e: KExprId, params: &[u32], args: &[KLevelId], depth: usize) -> Result<KExprId, NoStdKernelError> {
        check_univ_arity(params.len(), args.len(), "universe expression instantiation")?;
        if params.is_empty() { return Ok(e); }
        self.check_depth(depth)?; self.consume_step()?; let nd = depth.saturating_add(1);
        match self.exprs.get(e).clone() {
            KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Lit(_) => Ok(e),
            KExpr::Sort(l) => { let nl = self.levels.inst_levels(l, params, args, 0)?; if nl == l { Ok(e) } else { self.exprs.alloc(KExpr::Sort(nl)) } }
            KExpr::Const { name, us } => { let (mut ch, mut nus) = (false, Vec::with_capacity(us.len())); for u in us { let nu = self.levels.inst_levels(u, params, args, 0)?; ch |= nu != u; nus.push(nu); } if !ch { Ok(e) } else { self.exprs.alloc(KExpr::Const { name, us: nus }) } }
            KExpr::App(f, a) => { let (nf, na) = (self.inst_expr_levels(f, params, args, nd)?, self.inst_expr_levels(a, params, args, nd)?); self.alloc_if_changed_app(e, f, a, nf, na) }
            KExpr::Lam { name, ty, body } | KExpr::ForallE { name, ty, body } => { let is_lam = matches!(self.exprs.get(e), KExpr::Lam { name: _, ty: _, body: _ }); let (nt, nb) = (self.inst_expr_levels(ty, params, args, nd)?, self.inst_expr_levels(body, params, args, nd)?); self.alloc_if_changed_binder(e, is_lam, name, ty, body, nt, nb) }
            KExpr::LetE { name, ty, val, body } => { let (nt, nv, nb) = (self.inst_expr_levels(ty, params, args, nd)?, self.inst_expr_levels(val, params, args, nd)?, self.inst_expr_levels(body, params, args, nd)?); self.alloc_if_changed_let(e, name, (ty, val, body), (nt, nv, nb)) }
            KExpr::Proj { type_name, idx, struct_expr } => { let ns = self.inst_expr_levels(struct_expr, params, args, nd)?; self.alloc_if_changed_proj(e, type_name, idx, struct_expr, ns) }
        }
    }
    fn alloc_const0(&mut self, name: u32) -> Result<KExprId, NoStdKernelError> { self.exprs.alloc(KExpr::Const { name, us: Vec::new() }) }
    fn push_local(&mut self, ty: KExprId, val: Option<KExprId>) -> Result<(u32, KExprId), NoStdKernelError> {
        let id = self.next_fvar; self.next_fvar = self.next_fvar.checked_add(1).ok_or_else(|| alloc_err("FVar overflow"))?;
        self.lctx.push(LocalDecl { id, ty, val }); Ok((id, self.exprs.alloc(KExpr::FVar(id))?))
    }
    fn lookup_local(&self, id: u32) -> Option<LocalDecl> { self.lctx.iter().rev().find(|d| d.id == id).copied() }

    fn eval_nat_u128(&mut self, e: KExprId, depth: usize) -> Result<Option<u128>, NoStdKernelError> {
        let w = self.whnf(e, depth.saturating_add(1))?;
        match self.exprs.get(w).clone() {
            KExpr::Lit(KLiteral::Nat(s)) => Ok(is_canonical_decimal_nat(&s).then(|| s.parse::<u128>().ok()).flatten()),
            KExpr::Const { name, us } if us.is_empty() && Some(name) == self.nm_nat_zero => Ok(Some(0)),
            KExpr::App(f, a) if matches!(self.exprs.get(f), KExpr::Const { name, us } if us.is_empty() && Some(*name) == self.nm_nat_succ) => Ok(self.eval_nat_u128(a, depth.saturating_add(1))?.and_then(|n| n.checked_add(1))),
            _ => Ok(None),
        }
    }
    fn try_reduce_nat_builtin(&mut self, name: u32, args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        if args.len() != 2 { return Ok(None); }
        let Some(op) = NatBuiltinOp::ALL.into_iter().find(|op| self.dag.names().matches_dotted_str(name, op.meta().0)) else { return Ok(None); };
        if !self.is_pinned_lean435_nat_op(op) { return Ok(None); }
        let (Some(a), Some(b)) = (self.eval_nat_u128(args[0], depth.saturating_add(1))?, self.eval_nat_u128(args[1], depth.saturating_add(1))?) else { return Ok(None); };
        match eval_pinned_nat_builtin(op.meta().1, true, a, b) {
            NatBuiltinOutcome::BoolVal(flag) => Ok(match if flag { self.nm_bool_true } else { self.nm_bool_false } { Some(bn) => Some(self.alloc_const0(bn)?), None => None }),
            NatBuiltinOutcome::NatVal(v) => Ok(Some(self.exprs.alloc(KExpr::Lit(KLiteral::Nat(v.to_string())))?)),
            NatBuiltinOutcome::FallbackToCic => Ok(None),
        }
    }
    fn expand_nat_lit_step(&mut self, e: KExprId) -> Result<Option<KExprId>, NoStdKernelError> {
        let KExpr::Lit(KLiteral::Nat(s)) = self.exprs.get(e).clone() else { return Ok(None); };
        let is_canon = is_canonical_decimal_nat_bytes(s.as_bytes());
        match guard_nat_lit_expand(is_canon, is_canon && self.is_pinned_lean435_nat()) { Err(_) => return kfail(E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")), Ok(false) => return Ok(None), Ok(true) => {} }
        if s == "0" { return Ok(match self.nm_nat_zero { Some(z) => Some(self.alloc_const0(z)?), None => None }); }
        let (Some(succ), Some(prev)) = (self.nm_nat_succ, dec_decimal_str(&s)) else { return Ok(None); };
        let (sc, pe) = (self.alloc_const0(succ)?, self.exprs.alloc(KExpr::Lit(KLiteral::Nat(prev)))?);
        Ok(Some(self.exprs.alloc(KExpr::App(sc, pe))?))
    }
    fn expand_structure_to_ctor(&mut self, ind_name: u32, major: KExprId, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let Some(ind) = self.get_ind_opt(ind_name) else { return Ok(None); };
        let is_struct = is_valid_struct_proj_target(ind.is_rec, ind.num_indices, ind.ctors.len(), ind.all.len(), ind.num_nested);
        if !is_struct { return Ok(None); }
        let Some(ctor) = self.get_ctor_opt(ind.ctors[0]) else { return Ok(None); };
        let nd = depth.saturating_add(1);
        let major_ty = self.infer_type_core(major, false, nd)?; let major_ty_whnf = self.whnf(major_ty, nd)?;
        let major_is_prop = self.is_prop_type(major_ty_whnf, depth)?;
        let (ty_head, ty_args) = self.exprs.decompose_app(major_ty_whnf);
        let KExpr::Const { name: ty_ind, us: ty_us } = self.exprs.get(ty_head).clone() else { return Ok(None); };
        if !guard_struct_eta_expand(is_struct, major_is_prop, ty_ind == ind_name, ty_args.len(), ind.num_params) { return Ok(None); }
        let ctor_c = self.exprs.alloc(KExpr::Const { name: ind.ctors[0], us: ty_us })?;
        let mut res = self.exprs.mk_apps(ctor_c, &ty_args)?;
        for idx in 0..ctor.num_fields { let proj = self.exprs.alloc(KExpr::Proj { type_name: ind_name, idx, struct_expr: major })?; res = self.exprs.alloc(KExpr::App(res, proj))?; }
        Ok(Some(res))
    }
    fn instantiate_rec_rhs(&mut self, rec_decl: &'a ExportDecl, rhs_id: u64, rec_us: &[KLevelId], depth: usize) -> Result<KExprId, NoStdKernelError> {
        let rhs_raw = self.import_expr(rhs_id, depth)?; self.inst_expr_levels(rhs_raw, &rec_decl.level_params, rec_us, depth)
    }
    fn try_reduce_rec(&mut self, rec_decl: &'a ExportDecl, rec_us: &[KLevelId], args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } = rec_decl.detail else { return Ok(None); };
        let Some(RecReductionLayout { pm_end, major_idx, tail_start }) = compute_rec_reduction_layout(num_params, num_motives, num_minors, num_indices, args.len(), rec_decl.level_params.len(), rec_us.len()).map_err(|_| NoStdKernelError::new(E_KERNEL_UNIVERSE_ARITY_MISMATCH, "recursor univ arity"))? else { return Ok(None); };
        let v_major = check_inductive_recursor_major_bounds(num_params, num_motives, num_minors, num_indices, args.len()).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, "recursor major OOB"))?;
        req_k!(v_major == major_idx, E_KERNEL_INVALID_REC, "recursor major mismatch");
        let (major_raw, nd) = (args[v_major], depth.saturating_add(1));
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let mty = self.infer_type_core(major_raw, false, nd)?; let mty_w = self.whnf(mty, nd)?;
            let (ty_head, _) = self.exprs.decompose_app(mty_w);
            if let KExpr::Const { name: ind_name, us: ind_us } = self.exprs.get(ty_head).clone() {
                let (ind_ok, lp_ok) = (ind_name == all[0], self.dag.get_decl(rules[0].ctor).is_some_and(|cd| cd.level_params.len() == ind_us.len()));
                if ind_ok && lp_ok {
                    let cc = self.exprs.alloc(KExpr::Const { name: rules[0].ctor, us: ind_us })?;
                    let capp = self.exprs.mk_apps(cc, &args[..num_params as usize])?;
                    let cty = self.infer_type_core(capp, false, nd)?;
                    let eq = self.is_def_eq_core(cty, mty_w, nd)?;
                    if guard_k_like_reduction(k, rules.len(), rules[0].nfields, all.len(), ind_ok, lp_ok, eq) {
                        let rhs = self.instantiate_rec_rhs(rec_decl, rules[0].rhs, rec_us, nd)?;
                        let out = self.exprs.mk_apps(rhs, &args[..pm_end])?;
                        return Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?));
                    }
                }
            }
        }
        let mut major = self.whnf(major_raw, nd)?;
        if let Some(exp) = self.expand_nat_lit_step(major)? { major = exp; }
        let (mut m_head, mut m_args) = self.exprs.decompose_app(major);
        if !matches!(self.exprs.get(m_head), KExpr::Const { name, us: _ } if rules.iter().any(|r| r.ctor == *name)) && all.len() == 1 {
            if let Some(eta) = self.expand_structure_to_ctor(all[0], major, nd)? { (m_head, m_args) = self.exprs.decompose_app(eta); }
        }
        let KExpr::Const { name: ctor_name, us: _ } = *self.exprs.get(m_head) else { return Ok(None); };
        let Some(rule) = rules.iter().find(|r| r.ctor == ctor_name) else { return Ok(None); };
        let Some((fs, fe)) = validate_iota_ctor_args(num_params, rule.nfields, m_args.len()) else { return Ok(None); };
        let rhs = self.instantiate_rec_rhs(rec_decl, rule.rhs, rec_us, nd)?;
        let out = self.exprs.mk_apps(rhs, &args[..pm_end])?; let out = self.exprs.mk_apps(out, &m_args[fs..fe])?;
        Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?))
    }
    fn try_reduce_quot(&mut self, qkind: QuotKind, args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let core_qk = match qkind { QuotKind::Type => CoreQuotKind::Type, QuotKind::Ctor => CoreQuotKind::Ctor, QuotKind::Lift => CoreQuotKind::Lift, QuotKind::Ind => CoreQuotKind::Ind };
        let Some(QuotReductionLayout { f_idx: _, major_idx, tail_start: _ }) = guard_quot_reduction(core_qk, args.len(), true, 3) else { return Ok(None); };
        let major = self.whnf(args[major_idx], depth.saturating_add(1))?; let (m_head, m_args) = self.exprs.decompose_app(major);
        let is_qc = matches!(*self.exprs.get(m_head), KExpr::Const { name, us: _ } if self.dag.get_decl(name).is_some_and(|d| matches!(d.detail, ExportDeclDetail::Quot { quot_kind: QuotKind::Ctor })));
        let Some(QuotReductionLayout { f_idx, major_idx: _, tail_start }) = guard_quot_reduction(core_qk, args.len(), is_qc, m_args.len()) else { return Ok(None); };
        let out = self.exprs.alloc(KExpr::App(args[f_idx], m_args[2]))?; Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?))
    }
    fn try_reduce_proj(&mut self, type_name: u32, idx: u64, struct_expr: KExprId, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let s = self.whnf(struct_expr, depth.saturating_add(1))?; let (head, args) = self.exprs.decompose_app(s);
        let KExpr::Const { name: ctor_name, us: _ } = *self.exprs.get(head) else { return Ok(None); };
        let Some(c) = self.get_ctor_opt(ctor_name) else { return Ok(None); };
        Ok(guard_proj_reduction(c.induct, type_name, idx, c.num_params, c.num_fields, args.len()).map(|pos| args[pos]))
    }
    #[inline] fn step_whnf(&mut self, depth: usize, input: WhnfStepInput) -> Result<WhnfStepAction, NoStdKernelError> {
        let (nb, act) = whnf_driver_step(self.budget_state(), depth, input).map_err(|err| self.map_driver_step_err(err))?; self.steps = nb.steps; Ok(act)
    }
    fn whnf_core_app(&mut self, e: KExprId, depth: usize) -> Result<(KExprId, bool), NoStdKernelError> {
        let (nd, (head, args)) = (depth.saturating_add(1), self.exprs.decompose_app(e));
        let head_w = self.whnf_core(head, nd)?;
        let head_is_lam = matches!(self.exprs.get(head_w), KExpr::Lam { name: _, ty: _, body: _ });
        let (mut lam_chain, mut lam_body) = (0usize, head_w);
        if head_is_lam {
            let max_beta = if self.eval_mode.uses_memos_and_fastpaths() { args.len() } else { args.len().min(1) };
            while lam_chain < max_beta { if let KExpr::Lam { name: _, ty: _, body } = *self.exprs.get(lam_body) { lam_body = body; lam_chain = lam_chain.saturating_add(1); } else { break; } }
        }
        let const_head = match self.exprs.get(head_w).clone() { KExpr::Const { name, us } => Some((name, us)), _ => None };
        let (head_is_rec, head_is_quot, head_is_def_no_us) = match const_head {
            Some((name, ref us)) => match self.dag.get_decl(name).map(|d| &d.detail) {
                Some(ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }) => (true, false, false),
                Some(ExportDeclDetail::Quot { quot_kind: _ }) => (false, true, false),
                Some(ExportDeclDetail::Def { hints: _ }) if us.is_empty() => (false, false, true),
                _ => (false, false, false),
            },
            None => (false, false, false),
        };
        let reduced = match self.step_whnf(depth, WhnfStepInput::App { head_is_lam, lam_chain_len: lam_chain, args_len: args.len(), head_is_rec, head_is_quot, head_is_def_no_us, head_changed: head_w != head })? {
            WhnfStepAction::ReduceBetaBatch { applied } => { let inst = self.instantiate_rev(lam_body, &args[..applied], 0, nd)?; return Ok((self.exprs.mk_apps(inst, &args[applied..])?, true)); }
            WhnfStepAction::TryReduceRec => match const_head { Some((n, us)) => match self.dag.get_decl(n) { Some(d) => self.try_reduce_rec(d, &us, &args, nd)?, None => None }, None => None },
            WhnfStepAction::TryReduceQuot => match const_head.and_then(|(n, _)| self.dag.get_decl(n)) { Some(ExportDecl { detail: ExportDeclDetail::Quot { quot_kind }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) => self.try_reduce_quot(*quot_kind, &args, nd)?, _ => None },
            WhnfStepAction::TryReduceNatBuiltin if self.eval_mode.uses_memos_and_fastpaths() => match const_head { Some((n, _)) => self.try_reduce_nat_builtin(n, &args, nd)?, None => None },
            WhnfStepAction::RebuildAppWithNewHead => return Ok((self.exprs.mk_apps(head_w, &args)?, false)),
            WhnfStepAction::TryReduceNatBuiltin => None,
            WhnfStepAction::ReturnCurrent | WhnfStepAction::ReduceZetaFVar | WhnfStepAction::ReduceZetaLet | WhnfStepAction::ReduceProj | WhnfStepAction::UnfoldDef => return Ok((e, false)),
        };
        if let Some(r) = reduced { Ok((r, true)) } else { Ok((if head_w != head { self.exprs.mk_apps(head_w, &args)? } else { e }, false)) }
    }
    fn whnf_core_step(&mut self, e: KExprId, depth: usize) -> Result<(KExprId, bool), NoStdKernelError> {
        match self.exprs.get(e).clone() {
            KExpr::BVar(_) | KExpr::Sort(_) | KExpr::Lit(_) | KExpr::Const { name: _, us: _ } | KExpr::Lam { name: _, ty: _, body: _ } | KExpr::ForallE { name: _, ty: _, body: _ } => { let _ = self.step_whnf(depth, WhnfStepInput::WeakHeadValue)?; Ok((e, false)) }
            KExpr::FVar(id) => { let lv = self.lookup_local(id).and_then(|ld| ld.val); Ok(if matches!(self.step_whnf(depth, WhnfStepInput::FVar { has_local_val: lv.is_some() })?, WhnfStepAction::ReduceZetaFVar) { lv.map_or((e, false), |v| (v, true)) } else { (e, false) }) }
            KExpr::LetE { name: _, ty: _, val, body } => { let _ = self.step_whnf(depth, WhnfStepInput::LetE)?; Ok((self.instantiate1(body, val)?, true)) }
            KExpr::Proj { type_name, idx, struct_expr } => { let r = self.try_reduce_proj(type_name, idx, struct_expr, depth.saturating_add(1))?; Ok(if matches!(self.step_whnf(depth, WhnfStepInput::Proj { reduced: r.is_some() })?, WhnfStepAction::ReduceProj) { r.map_or((e, false), |v| (v, true)) } else { (e, false) }) }
            KExpr::App(_, _) => self.whnf_core_app(e, depth),
        }
    }
    fn whnf_core(&mut self, mut e: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        while let (next, true) = { let step = self.whnf_core_step(e, depth)?; if !step.1 { return Ok(step.0); } step } { e = next; }
        Ok(e)
    }
    fn try_unfold_def(&mut self, e: KExprId, context: DeltaUnfoldContext, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let (head, args) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us } = self.exprs.get(head).clone() else { return Ok(None); };
        let Some(decl) = self.dag.get_decl(name) else { return Ok(None); };
        let (is_def, has_val, exp_lps, act_us) = (decl.kind == ExportDeclKind::Def, decl.value_expr.is_some(), decl.level_params.len(), us.len());
        let should = if O::IS_NOOP { guard_delta_unfold(is_def, has_val, exp_lps, act_us) } else { let d = self.dag.names().display(name); guard_delta_unfold_observed(&mut self.observer, &d, context, is_def, has_val, exp_lps, act_us) }
            .map_err(|_| NoStdKernelError::new(E_KERNEL_UNIVERSE_ARITY_MISMATCH, format!("def `{}` univ arity", self.dag.names().display(name))))?;
        let Some(val_id) = should.then_some(decl.value_expr).flatten() else { return Ok(None); };
        let nd = depth.saturating_add(1);
        let val_k = self.import_expr(val_id, nd)?; let val_inst = self.inst_expr_levels(val_k, &decl.level_params, &us, nd)?;
        Ok(Some(self.exprs.mk_apps(val_inst, &args)?))
    }
    fn record_memo_expr(&mut self, key: KExprId, lbr: u32, has_fv: bool, val: KExprId, kind: MemoCacheKind) {
        if !self.eval_mode.uses_memos_and_fastpaths() { return; }
        let put = |m: &mut BTreeMap<KExprId, KExprId>, k, v| { if m.len() < 65_536 { m.insert(k, v); } };
        if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(lbr, has_fv, DriverMemoVerdict::VerifiedExpr(val.0)) {
            let cid = KExprId(id);
            match kind { MemoCacheKind::ClosedWhnf => { self.closed_whnf_cache.insert(key, cid); } MemoCacheKind::InferredType => { self.inferred_type_cache.insert(key, cid); } MemoCacheKind::CheckedType => { self.inferred_type_cache.insert(key, cid); self.checked_type_cache.insert(key, cid); } }
            return;
        }
        if lbr != 0 { return; }
        match kind { MemoCacheKind::ClosedWhnf => put(&mut self.decl_whnf_cache, key, val), MemoCacheKind::InferredType => put(&mut self.decl_inferred_type_cache, key, val), MemoCacheKind::CheckedType => { put(&mut self.decl_inferred_type_cache, key, val); put(&mut self.decl_checked_type_cache, key, val); } }
    }
    fn whnf(&mut self, orig: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let (ns, nd) = check_whnf_step_budget_and_depth(self.steps, self.limits.max_steps, depth, self.limits.max_depth).map_err(|err| match err { WhnfCoreError::DepthExceeded => NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, format!("depth exceeded ({})", self.limits.max_depth)), _ => NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, format!("fuel exhausted ({})", self.limits.max_steps)) })?;
        self.steps = ns;
        if let Some(c) = self.lookup_closed_memo(orig, MemoCacheKind::ClosedWhnf) { return Ok(c); }
        let (lbr, fv) = (self.exprs.loose_bvar_range(orig), self.exprs.has_fvar(orig));
        if self.eval_mode.uses_memos_and_fastpaths() && lbr == 0 { if let Some(c) = self.decl_whnf_cache.get(&orig).copied() { return Ok(c); } }
        let mut e = self.whnf_core(orig, nd)?;
        while let Some(u) = self.try_unfold_def(e, DeltaUnfoldContext::Whnf, nd)? { e = self.whnf_core(u, nd)?; }
        self.record_memo_expr(orig, lbr, fv, e, MemoCacheKind::ClosedWhnf); Ok(e)
    }

    fn infer_whnf_sort(&mut self, ty: KExprId, check: bool, depth: usize) -> Result<Option<KLevelId>, NoStdKernelError> {
        let nd = depth.saturating_add(1); let s = self.infer_type_core(ty, check, nd)?; let sw = self.whnf(s, nd)?;
        Ok(match *self.exprs.get(sw) { KExpr::Sort(u) => Some(u), _ => None })
    }
    fn ensure_sort(&mut self, ty: KExprId, depth: usize) -> Result<KLevelId, NoStdKernelError> { self.infer_whnf_sort(ty, true, depth)?.ok_or_else(|| NoStdKernelError::new(E_KERNEL_NOT_A_TYPE, "expected Sort u")) }
    fn is_prop_type(&mut self, ty: KExprId, depth: usize) -> Result<bool, NoStdKernelError> { match self.infer_whnf_sort(ty, false, depth)? { Some(u) => self.levels.is_zero(u), None => Ok(false) } }
    fn check_prop_proj_field(&mut self, struct_is_prop: bool, field_ty: KExprId, type_name: u32, depth: usize, err_msg: impl FnOnce(String) -> String) -> Result<(), NoStdKernelError> {
        let is_prop = !struct_is_prop || self.is_prop_type(field_ty, depth)?;
        check_proj_prop_field_guard(struct_is_prop, is_prop).map_err(|_| NoStdKernelError::new(E_KERNEL_ILLEGAL_PROP_ELIM, err_msg(self.dag.names().display(type_name))))
    }
    fn infer_proj_type(&mut self, type_name: u32, idx: u64, struct_expr: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let nd = depth.saturating_add(1);
        let s_ty = self.infer_type_core(struct_expr, check, nd)?; let s_ty_w = self.whnf(s_ty, nd)?;
        let (head, ty_args) = self.exprs.decompose_app(s_ty_w);
        let KExpr::Const { name: ind_name, us: ind_us } = self.exprs.get(head).clone() else { return kfail(E_KERNEL_INVALID_PROJ, "Proj target not inductive"); };
        let ind = self.require_ind(ind_name, E_KERNEL_INVALID_PROJ, || "Proj typeName not inductive".into())?;
        req_k!(!ind.ctors.is_empty(), E_KERNEL_INVALID_PROJ, "Proj requires 1-ctor structure");
        let ctor = self.require_ctor(ind.ctors[0], E_KERNEL_INVALID_PROJ, || "Proj ctor missing".into())?;
        check_proj_header_typing(ProjTypingInput { ind_matches_type_name: ind_name == type_name, is_rec: ind.is_rec, num_indices: ind.num_indices, ctors_len: ind.ctors.len(), all_len: ind.all.len(), num_nested: ind.num_nested, ty_args_len: ty_args.len(), num_params: ind.num_params, proj_idx: idx, num_fields: ctor.num_fields, ind_us_len: ind_us.len(), ctor_lps_len: ctor.decl.level_params.len() })
            .map_err(|err| match err { IndCoreError::LevelArityMismatch => NoStdKernelError::new(E_KERNEL_UNIVERSE_ARITY_MISMATCH, "Proj ctor univ arity"), _ => NoStdKernelError::new(E_KERNEL_INVALID_PROJ, "invalid Proj structure") })?;
        let ctor_ty_raw = self.import_expr(ctor.decl.type_expr, nd)?;
        let mut cur_ty = self.inst_expr_levels(ctor_ty_raw, &ctor.decl.level_params, &ind_us, nd)?;
        for &parg in &ty_args {
            cur_ty = self.whnf(cur_ty, nd)?;
            let KExpr::ForallE { name: _, ty: _, body } = *self.exprs.get(cur_ty) else { return kfail(E_KERNEL_INVALID_PROJ, "malformed struct param telescope"); };
            cur_ty = self.instantiate1(body, parg)?;
        }
        let struct_is_prop = self.is_prop_type(s_ty_w, nd)?;
        for prev_i in 0..idx {
            cur_ty = self.whnf(cur_ty, nd)?;
            let KExpr::ForallE { name: _, ty: prev_ty, body } = *self.exprs.get(cur_ty) else { return kfail(E_KERNEL_INVALID_PROJ, "malformed struct field telescope"); };
            self.check_prop_proj_field(struct_is_prop, prev_ty, type_name, nd, |tn| format!("illegal Prop proj `{tn}` prior field {prev_i}"))?;
            let pp = self.exprs.alloc(KExpr::Proj { type_name, idx: prev_i, struct_expr })?; cur_ty = self.instantiate1(body, pp)?;
        }
        cur_ty = self.whnf(cur_ty, nd)?;
        let KExpr::ForallE { name: _, ty: field_ty, body: _ } = *self.exprs.get(cur_ty) else { return kfail(E_KERNEL_INVALID_PROJ, "malformed struct field type"); };
        self.check_prop_proj_field(struct_is_prop, field_ty, type_name, nd, |tn| format!("illegal Prop proj `{tn}` field {idx}"))?;
        Ok(field_ty)
    }
    fn infer_type_core(&mut self, e: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let (memo_kind, e_lbr, e_has_fv) = (if check { MemoCacheKind::CheckedType } else { MemoCacheKind::InferredType }, self.exprs.loose_bvar_range(e), self.exprs.has_fvar(e));
        let cached_opt = self.lookup_closed_memo(e, memo_kind);
        let ck = ClosedTermCacheKey { env_epoch: self.env_epoch, univ_context_hash: 0, expr_id: e.0, kind: memo_kind };
        let (nb, act) = infer_type_driver_step(self.budget_state(), depth, InferStepInput::Enter { has_cached_hit: cached_opt.is_some(), cached_expr_id: cached_opt.map_or(0, |c| c.0), entry_key: ck, query_key: ck, query_loose_bvar_range: e_lbr, query_has_fvar: e_has_fv, allow_base_overlay: true, base_env_epoch: self.base_env_epoch }).map_err(|err| self.map_driver_step_err(err))?;
        self.steps = nb.steps;
        if let InferStepAction::ReturnCached(id) = act { return Ok(KExprId(id)); }
        if self.eval_mode.uses_memos_and_fastpaths() && e_lbr == 0 {
            if let Some(c) = if check { self.decl_checked_type_cache.get(&e).copied() } else { self.decl_inferred_type_cache.get(&e).or_else(|| self.decl_checked_type_cache.get(&e)).copied() } { return Ok(c); }
        }
        let nd = depth.saturating_add(1);
        let result = match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => return kfail(E_KERNEL_UNBOUND_BVAR, format!("unbound BVar({idx})")),
            KExpr::FVar(id) => self.lookup_local(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, format!("unknown FVar({id})")))?.ty,
            KExpr::Sort(u) => {
                let next_d = check_sort_typing_level_bound(u.0, self.levels.base_slice().len(), self.levels.nodes.len(), self.levels.max_nodes).map_err(map_level_core_err)?;
                let su = self.levels.succ(u)?; req_k!(self.levels.nodes.len() <= next_d, E_KERNEL_ALLOC_EXCEEDED, "Sort succ bound");
                self.exprs.alloc(KExpr::Sort(VerifiedSortTyping::verify(u, su).map_err(map_level_core_err)?.type_level()))?
            }
            KExpr::Lit(KLiteral::Nat(s)) => {
                let present = self.nm_nat.is_some_and(|n| self.dag.get_decl(n).is_some()); let pinned = present && self.is_pinned_lean435_nat();
                check_nat_literal_typing(s.as_bytes(), present, pinned).map_err(|err| match err { IndCoreError::InvalidNatLit => NoStdKernelError::new(E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")), _ if !present => NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "missing Nat"), _ => NoStdKernelError::new(E_KERNEL_INVALID_IND, "unpinned Nat") })?;
                let nm = self.nm_nat.ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "missing Nat"))?; self.alloc_const0(nm)?
            }
            KExpr::Lit(KLiteral::Str(_)) => {
                let present = self.nm_string.is_some_and(|n| self.dag.get_decl(n).is_some()); let pinned = present && self.is_pinned_lean435_string();
                check_string_literal_typing(present, pinned).map_err(|_| NoStdKernelError::new(if !present { E_KERNEL_UNKNOWN_CONST } else { E_KERNEL_INVALID_IND }, "missing or unpinned String"))?;
                let nm = self.nm_string.ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "missing String"))?; self.alloc_const0(nm)?
            }
            KExpr::Const { name, us } => {
                let decl = self.dag.get_decl(name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("undeclared `{}`", self.dag.names().display(name))))?;
                check_const_universe_arity(decl.level_params.len(), us.len()).map_err(|_| NoStdKernelError::new(E_KERNEL_LEVEL_ARITY_MISMATCH, "const univ arity"))?;
                let ty_k = self.import_expr(decl.type_expr, nd)?; self.inst_expr_levels(ty_k, &decl.level_params, &us, nd)?
            }
            KExpr::App(f, a) => {
                let f_ty = self.infer_type_core(f, check, nd)?; let f_ty_w = self.whnf(f_ty, nd)?;
                let KExpr::ForallE { name: _, ty: dom, body: cod } = *self.exprs.get(f_ty_w) else { let _ = check_app_typing(false, check, false); return kfail(E_KERNEL_NOT_A_FUNCTION, "app head not ForallE"); };
                let arg_ok = !check || { let a_ty = self.infer_type_core(a, true, nd)?; self.is_def_eq_core(a_ty, dom, nd)? };
                check_app_typing(true, check, arg_ok).map_err(|_| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, "app arg type mismatch"))?;
                self.instantiate1(cod, a)?
            }
            KExpr::Lam { name, ty, body } => {
                if check { let _ = self.ensure_sort(ty, nd)?; }
                let (fv_id, fv) = self.push_local(ty, None)?; let op = self.instantiate1(body, fv)?;
                let bt = self.infer_type_core(op, check, nd); self.lctx.pop();
                let abs = self.abstract_fvar(bt?, fv_id, 0, nd)?; self.exprs.alloc(KExpr::ForallE { name, ty, body: abs })?
            }
            KExpr::ForallE { name: _, ty, body } => {
                let u_opt = self.infer_whnf_sort(ty, check, depth)?;
                check_pi_typing(u_opt.is_some(), true).map_err(|_| NoStdKernelError::new(E_KERNEL_NOT_A_TYPE, "ForallE dom not Sort"))?;
                let Some(u) = u_opt else { return kfail(E_KERNEL_NOT_A_TYPE, "ForallE dom not Sort"); };
                let (_, fv) = self.push_local(ty, None)?; let op = self.instantiate1(body, fv)?;
                let vr = self.infer_whnf_sort(op, check, depth); self.lctx.pop(); let v_opt = vr?;
                check_pi_typing(true, v_opt.is_some()).map_err(|_| NoStdKernelError::new(E_KERNEL_NOT_A_TYPE, "ForallE cod not Sort"))?;
                let Some(v) = v_opt else { return kfail(E_KERNEL_NOT_A_TYPE, "ForallE cod not Sort"); };
                let im = self.levels.mk_imax(u, v)?;
                let (dp, cp, rp) = (self.levels.is_zero(u)?, self.levels.is_zero(v)?, self.levels.is_zero(im)?);
                let rm = self.levels.is_leq(v, im, 0, 0)? && (!self.levels.is_definitely_nonzero(v, 0) || self.levels.is_leq(u, im, 0, 0)?);
                self.exprs.alloc(KExpr::Sort(VerifiedPiSortTyping::verify(dp, cp, rp, rm, im).map_err(map_level_core_err)?.sort_level()))?
            }
            KExpr::LetE { name: _, ty, val, body } => {
                if check { let _ = self.ensure_sort(ty, nd)?; let vt = self.infer_type_core(val, true, nd)?; let eq = self.is_def_eq_core(vt, ty, nd)?; check_let_typing(true, true, eq).map_err(|_| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, "LetE val mismatch"))?; }
                let (fv_id, fv) = self.push_local(ty, Some(val))?; let op = self.instantiate1(body, fv)?;
                let bt = self.infer_type_core(op, check, nd); self.lctx.pop();
                let abs = self.abstract_fvar(bt?, fv_id, 0, nd)?; self.instantiate1(abs, val)?
            }
            KExpr::Proj { type_name, idx, struct_expr } => self.infer_proj_type(type_name, idx, struct_expr, check, depth)?,
        };
        self.record_memo_expr(e, e_lbr, e_has_fv, result, memo_kind); Ok(result)
    }

    fn level_list_eq(&mut self, us1: &[KLevelId], us2: &[KLevelId]) -> Result<bool, NoStdKernelError> {
        if us1.len() != us2.len() { return Ok(false); }
        for (&u1, &u2) in us1.iter().zip(us2.iter()) { if !self.levels.is_eq(u1, u2)? { return Ok(false); } } Ok(true)
    }
    fn def_unfold_hint(&self, e: KExprId) -> Option<CoreReducibilityHint> {
        let (head, _) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us: _ } = *self.exprs.get(head) else { return None; };
        match self.dag.get_decl(name)?.detail { ExportDeclDetail::Def { hints: ReducibilityHint::Abbrev } => Some(CoreReducibilityHint::Abbrev), ExportDeclDetail::Def { hints: ReducibilityHint::Regular(h) } => Some(CoreReducibilityHint::Regular(h)), ExportDeclDetail::Def { hints: ReducibilityHint::Opaque } => Some(CoreReducibilityHint::Opaque), _ => None }
    }
    fn is_def_eq_args(&mut self, a1: &[KExprId], a2: &[KExprId], depth: usize) -> Result<bool, NoStdKernelError> {
        if a1.len() != a2.len() { return Ok(false); }
        for (&x, &y) in a1.iter().zip(a2.iter()) { if !self.is_def_eq_core(x, y, depth.saturating_add(1))? { return Ok(false); } } Ok(true)
    }
    #[inline] fn step_def_eq(&mut self, depth: usize, input: DefEqStepInput) -> Result<DefEqStepAction, NoStdKernelError> {
        let (nb, act) = is_def_eq_driver_step(self.budget_state(), depth, self.levels.base_slice(), &self.levels.nodes, input).map_err(|err| self.map_driver_step_err(err))?; self.steps = nb.steps; Ok(act)
    }
    #[inline] fn check_def_eq_fuel(&mut self, t: KExprId, s: KExprId, t_arity: usize, s_arity: usize, heads_eq: bool) -> Result<bool, NoStdKernelError> {
        let (ns, matched) = check_def_eq_fuel_and_structural_match(self.steps, self.limits.max_steps, t.0, s.0, t_arity, s_arity, heads_eq).map_err(|_| NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, format!("fuel exhausted ({})", self.limits.max_steps)))?;
        self.steps = ns; Ok(matched)
    }
    fn try_unfold_whnf(&mut self, e: KExprId, ctx: DeltaUnfoldContext, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> { match self.try_unfold_def(e, ctx, depth)? { Some(u) => Ok(Some(self.whnf_core(u, depth)?)), None => Ok(None) } }
    fn try_proof_irrel(&mut self, t: KExprId, s: KExprId, depth: usize) -> Result<Option<bool>, NoStdKernelError> {
        let sp = |e: &KExpr| matches!(e, KExpr::Sort(_) | KExpr::ForallE { name: _, ty: _, body: _ });
        let (ls, rs) = (sp(self.exprs.get(t)), sp(self.exprs.get(s))); if ls || rs { return Ok(None); }
        let nd = depth.saturating_add(1); let t_ty = self.infer_type_core(t, false, nd)?;
        let Some(u) = self.infer_whnf_sort(t_ty, false, depth)? else { return Ok(None); };
        match self.step_def_eq(depth, DefEqStepInput::FastCheck { lhs_id: t.0, rhs_id: s.0, lhs_is_sort_or_pi: ls, rhs_is_sort_or_pi: rs, has_inferred_sort: true, sort_level: u.0, level_fuel: 256 })? {
            DefEqStepAction::ReturnBool(b) => Ok(Some(b)),
            DefEqStepAction::ApplyProofIrrelCheckTypes => { let s_ty = self.infer_type_core(s, false, nd)?; Ok(Some(self.is_def_eq_core(t_ty, s_ty, nd)?)) }
            DefEqStepAction::ContinueStructural | DefEqStepAction::ExpandLeftNatLit | DefEqStepAction::ExpandRightNatLit | DefEqStepAction::CompareBinderPair | DefEqStepAction::ApplyFunEtaLeft | DefEqStepAction::ApplyFunEtaRight | DefEqStepAction::UnfoldLeftDelta | DefEqStepAction::UnfoldRightDelta | DefEqStepAction::RetryAfterFullWhnf | DefEqStepAction::FallbackNeutralOrStructEta => Ok(None),
        }
    }
    fn try_eta_struct(&mut self, ctor_side: KExprId, other_side: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let (head, args) = self.exprs.decompose_app(ctor_side);
        let KExpr::Const { name: cn, us: _ } = *self.exprs.get(head) else { return Ok(false); };
        let (Some(ctor), Some(ind)) = (self.get_ctor_opt(cn), self.get_ctor_opt(cn).and_then(|c| self.get_ind_opt(c.induct))) else { return Ok(false); };
        let is_st = is_valid_struct_proj_target(ind.is_rec, ind.num_indices, ind.ctors.len(), ind.all.len(), ind.num_nested);
        if guard_struct_eta_def_eq(is_st, args.len(), ctor.num_params, ctor.num_fields, true).is_none() { return Ok(false); }
        let nd = depth.saturating_add(1);
        let (ty1, ty2) = (self.infer_type_core(ctor_side, false, nd)?, self.infer_type_core(other_side, false, nd)?);
        let eq = self.is_def_eq_core(ty1, ty2, nd)?;
        let Some(ps) = guard_struct_eta_def_eq(is_st, args.len(), ctor.num_params, ctor.num_fields, eq) else { return Ok(false); };
        for i in 0..ctor.num_fields { let p = self.exprs.alloc(KExpr::Proj { type_name: ctor.induct, idx: i, struct_expr: other_side })?; if !self.is_def_eq_core(args[ps.saturating_add(i as usize)], p, nd)? { return Ok(false); } }
        Ok(true)
    }
    fn is_def_eq_core(&mut self, t_in: KExprId, s_in: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let pair = if t_in <= s_in { (t_in, s_in) } else { (s_in, t_in) };
        if self.eval_mode.uses_memos_and_fastpaths() && self.decl_def_eq_true_cache.contains(&pair) { return Ok(true); }
        let eq = self.is_def_eq_core_uncached(t_in, s_in, depth)?;
        if eq && self.eval_mode.uses_memos_and_fastpaths() && self.decl_def_eq_true_cache.len() < 65_536 && self.exprs.loose_bvar_range(t_in) == 0 && self.exprs.loose_bvar_range(s_in) == 0 { self.decl_def_eq_true_cache.insert(pair); }
        Ok(eq)
    }
    fn is_def_eq_core_uncached(&mut self, t_in: KExprId, s_in: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let nd = depth.saturating_add(1);
        if let DefEqStepAction::ReturnBool(b) = self.step_def_eq(depth, DefEqStepInput::FastCheck { lhs_id: t_in.0, rhs_id: s_in.0, lhs_is_sort_or_pi: false, rhs_is_sort_or_pi: false, has_inferred_sort: false, sort_level: 0, level_fuel: 256 })? { return Ok(b); }
        let (mut t, mut s, mut reduced) = (t_in, s_in, false);
        loop {
            if reduced && self.check_def_eq_fuel(t, s, 0, 0, false)? { return Ok(true); }
            if let Some(irrel) = self.try_proof_irrel(t, s, nd)? { return Ok(irrel); }
            if !reduced { (t, s, reduced) = (self.whnf_core(t, nd)?, self.whnf_core(s, nd)?, true); continue; }
            match (self.exprs.get(t).clone(), self.exprs.get(s).clone()) {
                (KExpr::Sort(u1), KExpr::Sort(u2)) => return self.levels.is_eq(u1, u2),
                (KExpr::Lit(l1), KExpr::Lit(l2)) => return Ok(l1 == l2),
                (KExpr::Lit(KLiteral::Nat(_)), _) | (_, KExpr::Lit(KLiteral::Nat(_))) => {
                    let left = matches!(self.exprs.get(t), KExpr::Lit(KLiteral::Nat(_)));
                    if let Some(exp) = self.expand_nat_lit_step(if left { t } else { s })? { if left { t = exp; } else { s = exp; } continue; }
                }
                (KExpr::Lam { name: _, ty: ty1, body: b1 }, KExpr::Lam { name: _, ty: ty2, body: b2 }) | (KExpr::ForallE { name: _, ty: ty1, body: b1 }, KExpr::ForallE { name: _, ty: ty2, body: b2 }) => {
                    if !self.is_def_eq_core(ty1, ty2, nd)? { return Ok(false); }
                    return self.with_saved_lctx(|c| { let (_, fv) = c.push_local(ty1, None)?; let (ob1, ob2) = (c.instantiate1(b1, fv)?, c.instantiate1(b2, fv)?); c.is_def_eq_core(ob1, ob2, nd) });
                }
                (KExpr::Lam { name: _, ty, body }, _) | (_, KExpr::Lam { name: _, ty, body }) => {
                    let ll = matches!(self.exprs.get(t), KExpr::Lam { name: _, ty: _, body: _ }); let other = if ll { s } else { t };
                    let oty = self.infer_type_core(other, false, nd)?; let oty_w = self.whnf(oty, nd)?;
                    let KExpr::ForallE { name: _, ty: odom, body: _ } = *self.exprs.get(oty_w) else { return Ok(false); };
                    if !(if ll { self.is_def_eq_core(ty, odom, nd)? } else { self.is_def_eq_core(odom, ty, nd)? }) { return Ok(false); }
                    return self.with_saved_lctx(|c| { let (_, fv) = c.push_local(ty, None)?; let (ob, oapp) = (c.instantiate1(body, fv)?, c.exprs.alloc(KExpr::App(other, fv))?); if ll { c.is_def_eq_core(ob, oapp, nd) } else { c.is_def_eq_core(oapp, ob, nd) } });
                }
                _ => {}
            }
            let ((left_hint, right_hint), (th, targs), (sh, sargs)) = ((self.def_unfold_hint(t), self.def_unfold_hint(s)), self.exprs.decompose_app(t), self.exprs.decompose_app(s));
            let (mut same_head, mut eq_args) = (false, false);
            if (self.eval_mode.uses_memos_and_fastpaths() || left_hint.is_none()) && targs.len() == sargs.len() {
                if let (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) = (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
                    if n1 == n2 { same_head = true; eq_args = self.level_list_eq(&u1, &u2)? && self.is_def_eq_args(&targs, &sargs, nd)?; }
                }
            }
            match self.step_def_eq(depth, DefEqStepInput::LazyDelta { same_const_head_and_arity: same_head, levels_and_args_eq: eq_args, left_hint, right_hint })? {
                DefEqStepAction::ReturnBool(b) => return Ok(b),
                act @ (DefEqStepAction::UnfoldLeftDelta | DefEqStepAction::UnfoldRightDelta) => {
                    let is_l = matches!(act, DefEqStepAction::UnfoldLeftDelta);
                    if let Some(u) = self.try_unfold_whnf(if is_l { t } else { s }, if is_l { DeltaUnfoldContext::DefEqLeft } else { DeltaUnfoldContext::DefEqRight }, nd)? { if is_l { t = u; } else { s = u; } continue; }
                }
                DefEqStepAction::FallbackNeutralOrStructEta | DefEqStepAction::ApplyProofIrrelCheckTypes | DefEqStepAction::ContinueStructural | DefEqStepAction::ExpandLeftNatLit | DefEqStepAction::ExpandRightNatLit | DefEqStepAction::CompareBinderPair | DefEqStepAction::ApplyFunEtaLeft | DefEqStepAction::ApplyFunEtaRight | DefEqStepAction::RetryAfterFullWhnf => {}
            }
            break;
        }
        let (tw, sw) = (self.whnf(t, nd)?, self.whnf(s, nd)?);
        if matches!(self.step_def_eq(depth, DefEqStepInput::FullWhnfRetry { lhs_changed: tw != t, rhs_changed: sw != s })?, DefEqStepAction::RetryAfterFullWhnf) { return self.is_def_eq_core(tw, sw, nd); }
        let ((th, targs), (sh, sargs)) = (self.exprs.decompose_app(t), self.exprs.decompose_app(s));
        let heads_eq = targs.len() == sargs.len() && match (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
            (KExpr::FVar(a), KExpr::FVar(b)) | (KExpr::BVar(a), KExpr::BVar(b)) => a == b,
            (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => n1 == n2 && self.level_list_eq(&u1, &u2)?,
            (KExpr::Proj { type_name: tn1, idx: i1, struct_expr: e1 }, KExpr::Proj { type_name: tn2, idx: i2, struct_expr: e2 }) => tn1 == tn2 && i1 == i2 && self.is_def_eq_core(e1, e2, nd)?,
            _ => false,
        };
        if self.check_def_eq_fuel(t, s, targs.len(), sargs.len(), heads_eq)? && self.is_def_eq_args(&targs, &sargs, nd)? { return Ok(true); }
        Ok(self.try_eta_struct(t, s, nd)? || self.try_eta_struct(s, t, nd)?)
    }

    fn with_saved_lctx<T, F: FnOnce(&mut Self) -> Result<T, NoStdKernelError>>(&mut self, f: F) -> Result<T, NoStdKernelError> { let saved = self.lctx.len(); let res = f(self); self.lctx.truncate(saved); res }
    fn expr_alpha_eq(&mut self, a: KExprId, b: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?; self.consume_step()?; if a == b { return Ok(true); }
        let nd = depth.saturating_add(1);
        match (self.exprs.get(a).clone(), self.exprs.get(b).clone()) {
            (KExpr::BVar(i1), KExpr::BVar(i2)) | (KExpr::FVar(i1), KExpr::FVar(i2)) => Ok(i1 == i2),
            (KExpr::Sort(u1), KExpr::Sort(u2)) => self.levels.is_eq(u1, u2),
            (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => Ok(n1 == n2 && self.level_list_eq(&u1, &u2)?),
            (KExpr::App(a1, b1), KExpr::App(a2, b2)) | (KExpr::Lam { name: _, ty: a1, body: b1 }, KExpr::Lam { name: _, ty: a2, body: b2 }) | (KExpr::ForallE { name: _, ty: a1, body: b1 }, KExpr::ForallE { name: _, ty: a2, body: b2 }) => Ok(self.expr_alpha_eq(a1, a2, nd)? && self.expr_alpha_eq(b1, b2, nd)?),
            (KExpr::LetE { name: _, ty: t1, val: v1, body: b1 }, KExpr::LetE { name: _, ty: t2, val: v2, body: b2 }) => [(t1, t2), (v1, v2), (b1, b2)].into_iter().try_fold(true, |acc, (x, y)| Ok(acc && self.expr_alpha_eq(x, y, nd)?)),
            (KExpr::Lit(l1), KExpr::Lit(l2)) => Ok(l1 == l2),
            (KExpr::Proj { type_name: tn1, idx: i1, struct_expr: s1 }, KExpr::Proj { type_name: tn2, idx: i2, struct_expr: s2 }) => Ok(tn1 == tn2 && i1 == i2 && self.expr_alpha_eq(s1, s2, nd)?),
            _ => Ok(false),
        }
    }
    fn require_alpha_eq(&mut self, a: KExprId, b: KExprId, code: &'static str, msg: impl FnOnce(KernelNameView<'a>) -> String) -> Result<(), NoStdKernelError> { if self.expr_alpha_eq(a, b, 0)? { Ok(()) } else { kfail(code, msg(self.dag.names())) } }
    fn expr_mentions_inner(&mut self, root: KExprId, targets: &BTreeSet<u32>, ind_all: Option<&[u32]>, depth: usize) -> Result<bool, NoStdKernelError> {
        let (mut visited, mut worklist) = (BTreeSet::new(), vec![(root, depth)]);
        while let Some((e, d)) = worklist.pop() {
            self.check_depth(d)?; if !visited.insert(e) { continue; } self.consume_step()?;
            let expr = self.exprs.get(e);
            match expr {
                KExpr::Const { name, us: _ } => {
                    if targets.contains(name) { return Ok(true); }
                    if let Some(ball) = ind_all {
                        if let Some(ExportDecl { detail: ExportDeclDetail::Rec { all: rall, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = self.dag.get_decl(*name) {
                            if rall.iter().any(|r| ball.contains(r)) { return Ok(true); }
                        }
                    }
                }
                KExpr::Proj { type_name, idx: _, struct_expr: _ } if targets.contains(type_name) => return Ok(true),
                _ => {}
            }
            push_kexpr_children(expr, d.saturating_add(1), &mut worklist);
        }
        Ok(false)
    }
    fn expr_mentions_any(&mut self, root: KExprId, targets: &BTreeSet<u32>, depth: usize) -> Result<bool, NoStdKernelError> { self.expr_mentions_inner(root, targets, None, depth) }
    fn reject_block_mentions(&mut self, ty_k: KExprId, forbidden: &BTreeSet<u32>, ind_all: &[u32], code: &'static str, msg: impl FnOnce(KernelNameView<'a>) -> String) -> Result<(), NoStdKernelError> { if self.expr_mentions_inner(ty_k, forbidden, Some(ind_all), 0)? { kfail(code, msg(self.dag.names())) } else { Ok(()) } }
    fn mk_binders(&mut self, binders: &[(u32, KExprId, KExprId)], mut body: KExprId, is_lam: bool) -> Result<KExprId, NoStdKernelError> {
        for &(fv_id, _, dom_ty) in binders.iter().rev() { let abs = self.abstract_fvar(body, fv_id, 0, 0)?; body = self.exprs.alloc_binder(is_lam, 0, dom_ty, abs)?; } Ok(body)
    }
    fn mk_forall(&mut self, ty: KExprId, body: KExprId) -> Result<KExprId, NoStdKernelError> { self.exprs.alloc(KExpr::ForallE { name: 0, ty, body }) }
    fn mk_foralls(&mut self, tys: &[KExprId], mut body: KExprId) -> Result<KExprId, NoStdKernelError> { for &ty in tys.iter().rev() { body = self.mk_forall(ty, body)?; } Ok(body) }
    fn run_decl_driver(&mut self, decl: &ExportDecl, payload: DeclCheckPayload<'_>) -> Result<VerifiedDeclSummary, DriverCoreError> {
        let (nb, s) = check_decl_driver(self.budget_state(), self.levels.base_slice(), &self.levels.nodes, DeclCheckInput { decl_name: decl.name, level_params_unique: true, level_params_len: decl.level_params.len(), expr_level_params_valid: true, payload })?;
        self.steps = nb.steps; Ok(s)
    }
    fn check_levels_match_params(&mut self, us: &[KLevelId], lps: &[u32]) -> Result<bool, NoStdKernelError> {
        if us.len() != lps.len() { return Ok(false); }
        for (&u, &lp) in us.iter().zip(lps.iter()) { let exp = self.levels.alloc(KLevel::Param(lp))?; if !self.levels.is_eq(u, exp)? { return Ok(false); } } Ok(true)
    }
    fn check_param_telescope_match(&mut self, mut cur: KExprId, params: &[IndParamBinder], check_sort: bool, err_code: &'static str, short_msg: &str, mismatch_msg: &str) -> Result<KExprId, NoStdKernelError> {
        for &(_, p_fv, p_dom) in params {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return kfail(err_code, short_msg); };
            if check_sort { let _ = self.ensure_sort(dom, 0)?; }
            req_k!(self.is_def_eq_core(dom, p_dom, 0)?, err_code, mismatch_msg);
            cur = self.instantiate1(body, p_fv)?;
        }
        Ok(cur)
    }

    fn check_quot_decl(&mut self, decl: &ExportDecl, quot_kind: QuotKind, ty_k: KExprId) -> Result<(), NoStdKernelError> {
        let (inv, expected_name) = (|msg: String| NoStdKernelError::new(E_KERNEL_INVALID_QUOT, msg), quot_kind.expected_name());
        check_quot_decl_header_and_arity(quot_kind.tag(), self.dag.names().matches_dotted_str(decl.name, expected_name), decl.level_params.len(), decl.value_expr.is_some())
            .map_err(|_| inv(format!("forged quot `{}` (expected `{expected_name}`)", self.dag.names().display(decl.name))))?;
        let _ = self.ensure_sort(ty_k, 0)?;
        let (prop, u_lvl) = (self.exprs.alloc(KExpr::Sort(self.levels.zero()))?, self.levels.alloc(KLevel::Param(decl.level_params[0]))?);
        let sort_u = self.exprs.alloc(KExpr::Sort(u_lvl))?;
        let [b0, b1, b2, b3, b4] = [self.exprs.alloc(KExpr::BVar(0))?, self.exprs.alloc(KExpr::BVar(1))?, self.exprs.alloc(KExpr::BVar(2))?, self.exprs.alloc(KExpr::BVar(3))?, self.exprs.alloc(KExpr::BVar(4))?];
        let r_ty = self.mk_foralls(&[b0, b1], prop)?;
        let req_q = |c: &Self, name: &str, exp_qk: QuotKind| -> Result<u32, NoStdKernelError> {
            let qnm = c.dag.names().lookup_dotted(name).ok_or_else(|| inv(format!("missing `{name}`")))?;
            let qd = c.dag.get_decl(qnm).ok_or_else(|| inv(format!("missing `{name}`")))?;
            req_k!(matches!(qd.detail, ExportDeclDetail::Quot { quot_kind: qk } if qk == exp_qk), E_KERNEL_INVALID_QUOT, format!("`{name}` bad quot kind"));
            Ok(qnm)
        };
        let expected_ty = match quot_kind {
            QuotKind::Type => self.mk_foralls(&[sort_u, r_ty], sort_u)?,
            QuotKind::Ctor => { let qc = self.exprs.alloc(KExpr::Const { name: req_q(self, "Quot", QuotKind::Type)?, us: vec![u_lvl] })?; let ret = self.exprs.mk_apps(qc, &[b2, b1])?; self.mk_foralls(&[sort_u, r_ty, b1], ret)? }
            QuotKind::Lift => {
                let quot_nm = req_q(self, "Quot", QuotKind::Type)?;
                let eq_nm = self.dag.names().lookup_dotted("Eq").ok_or_else(|| inv("missing `Eq`".into()))?;
                let eq = self.require_ind(eq_nm, E_KERNEL_INVALID_QUOT, || "`Eq` not Ind".into())?;
                let eq_refl_nm = validate_quot_eq_single_ctor(eq.ctors).map_err(|_| inv("`Eq` needs 1 ctor".into()))?;
                let eq_refl = self.require_ctor(eq_refl_nm, E_KERNEL_INVALID_QUOT, || "missing `Eq.refl`".into())?;
                let refl_ok = self.dag.names().matches_dotted_str(eq_refl_nm, "Eq.refl") && eq_refl.decl.value_expr.is_none() && eq_refl.decl.level_params.len() == 1 && eq_refl.induct == eq_nm && eq_refl.cidx == 0 && eq_refl.num_params == 2 && eq_refl.num_fields == 0;
                req_k!(eq.decl.value_expr.is_none() && eq.decl.level_params.len() == 1 && eq.num_params == 2 && eq.num_indices == 1 && eq.all == [eq_nm] && !eq.is_rec && !eq.is_reflexive && eq.num_nested == 0 && refl_ok, E_KERNEL_INVALID_QUOT, "non-canonical `Eq` in `Quot.lift`");
                let (eq_ty_k, u_eq) = (self.import_expr(eq.decl.type_expr, 0)?, self.levels.alloc(KLevel::Param(eq.decl.level_params[0]))?);
                let su_eq = self.exprs.alloc(KExpr::Sort(u_eq))?; let exp_eq = self.mk_foralls(&[su_eq, b0, b1], prop)?;
                self.require_alpha_eq(eq_ty_k, exp_eq, E_KERNEL_INVALID_QUOT, |_| "`Eq` type mismatch".into())?;
                let (refl_ty_k, u_refl) = (self.import_expr(eq_refl.decl.type_expr, 0)?, self.levels.alloc(KLevel::Param(eq_refl.decl.level_params[0]))?);
                let (su_refl, erh) = (self.exprs.alloc(KExpr::Sort(u_refl))?, self.exprs.alloc(KExpr::Const { name: eq_nm, us: vec![u_refl] })?);
                let era = self.exprs.mk_apps(erh, &[b1, b0, b0])?; let exp_refl = self.mk_foralls(&[su_refl, b0], era)?;
                self.require_alpha_eq(refl_ty_k, exp_refl, E_KERNEL_INVALID_QUOT, |_| "`Eq.refl` type mismatch".into())?;
                let v_lvl = self.levels.alloc(KLevel::Param(decl.level_params[1]))?; let sort_v = self.exprs.alloc(KExpr::Sort(v_lvl))?;
                let (quot_c, eq_c) = (self.exprs.alloc(KExpr::Const { name: quot_nm, us: vec![u_lvl] })?, self.exprs.alloc(KExpr::Const { name: eq_nm, us: vec![v_lvl] })?);
                let (f_ty, r_ab, fa, fb) = (self.mk_forall(b2, b1)?, self.exprs.mk_apps(b4, &[b1, b0])?, self.exprs.alloc(KExpr::App(b3, b2))?, self.exprs.alloc(KExpr::App(b3, b1))?);
                let eq_fafb = self.exprs.mk_apps(eq_c, &[b4, fa, fb])?;
                let (h_ty, q_ty) = (self.mk_foralls(&[b3, b4, r_ab], eq_fafb)?, self.exprs.mk_apps(quot_c, &[b4, b3])?);
                self.mk_foralls(&[sort_u, r_ty, sort_v, f_ty, h_ty, q_ty], b3)?
            }
            QuotKind::Ind => {
                let (qc, qmc) = (self.exprs.alloc(KExpr::Const { name: req_q(self, "Quot", QuotKind::Type)?, us: vec![u_lvl] })?, self.exprs.alloc(KExpr::Const { name: req_q(self, "Quot.mk", QuotKind::Ctor)?, us: vec![u_lvl] })?);
                let q10 = self.exprs.mk_apps(qc, &[b1, b0])?; let beta_ty = self.mk_forall(q10, prop)?;
                let qmk_app = self.exprs.mk_apps(qmc, &[b3, b2, b0])?; let bqmk = self.exprs.alloc(KExpr::App(b1, qmk_app))?;
                let (mk_ty, q32, bq) = (self.mk_forall(b2, bqmk)?, self.exprs.mk_apps(qc, &[b3, b2])?, self.exprs.alloc(KExpr::App(b2, b0))?);
                self.mk_foralls(&[sort_u, r_ty, beta_ty, mk_ty, q32], bq)?
            }
        };
        self.require_alpha_eq(ty_k, expected_ty, E_KERNEL_INVALID_QUOT, |n| format!("quot `{}` type mismatch", n.display(decl.name)))
    }
    fn open_n_forall_binders_inner(&mut self, mut cur: KExprId, count: usize, ensure_sorts: bool, err_code: &'static str, err_msg: &str) -> Result<(Vec<IndParamBinder>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let (mut binders, mut fvs) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for _ in 0..count {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return kfail(err_code, err_msg); };
            if ensure_sorts { let _ = self.ensure_sort(dom, 0)?; }
            let (fv_id, fv) = self.push_local(dom, None)?; binders.push((fv_id, fv, dom)); fvs.push(fv); cur = self.instantiate1(body, fv)?;
        }
        Ok((binders, fvs, cur))
    }
    fn open_n_forall_binders(&mut self, cur: KExprId, count: usize, err_msg: &'static str) -> Result<(Vec<IndParamBinder>, Vec<KExprId>, KExprId), NoStdKernelError> { self.open_n_forall_binders_inner(cur, count, false, E_KERNEL_INVALID_REC, err_msg) }
    fn open_all_forall_binders(&mut self, mut cur: KExprId) -> Result<(Vec<IndParamBinder>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let (mut binders, mut fvs) = (Vec::new(), Vec::new());
        loop {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return Ok((binders, fvs, cur)); };
            let (fv_id, fv) = self.push_local(dom, None)?; binders.push((fv_id, fv, dom)); fvs.push(fv); cur = self.instantiate1(body, fv)?;
        }
    }
    fn peel_param_binders(&mut self, mut cur: KExprId, param_fvs: &[KExprId], err_msg: &'static str) -> Result<KExprId, NoStdKernelError> {
        for &p_fv in param_fvs { cur = self.whnf(cur, 0)?; let KExpr::ForallE { name: _, ty: _, body } = *self.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_REC, err_msg); }; cur = self.instantiate1(body, p_fv)?; } Ok(cur)
    }
    fn open_ind_params_and_level(&mut self, ind_decl: &ExportDecl, err_code: &'static str) -> Result<(Vec<IndParamBinder>, KLevelId), NoStdKernelError> {
        let ExportDeclDetail::Ind { num_params, num_indices, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } = ind_decl.detail else { return kfail(err_code, "not Ind"); };
        let (np, ni) = (usize::try_from(num_params).map_err(|_| NoStdKernelError::new(err_code, "num_params overflow"))?, usize::try_from(num_indices).map_err(|_| NoStdKernelError::new(err_code, "num_indices overflow"))?);
        req_k!(np.saturating_add(ni) <= self.limits.max_depth, err_code, "ind arity > depth");
        let (disp, root) = (self.dag.names().display(ind_decl.name), self.import_expr(ind_decl.type_expr, 0)?);
        let (params, _, cur) = self.open_n_forall_binders_inner(root, np, true, err_code, &format!("ind `{disp}` < {np} params"))?;
        let lvl = self.with_saved_lctx(|c| {
            let (_, _, mut tail) = c.open_n_forall_binders_inner(cur, ni, true, err_code, &format!("ind `{disp}` < {ni} indices"))?;
            tail = c.whnf(tail, 0)?;
            match *c.exprs.get(tail) { KExpr::Sort(u) => Ok(u), _ => kfail(err_code, format!("ind `{disp}` not Sort")) }
        })?;
        Ok((params, lvl))
    }
    fn map_ind_core_err(&self, err: IndCoreError, code: &'static str, nested_msg: impl FnOnce() -> String, other_msg: impl FnOnce(IndCoreError) -> String) -> NoStdKernelError {
        NoStdKernelError::new(code, if matches!(err, IndCoreError::UnpinnedNestedInductive) { nested_msg() } else { other_msg(err) })
    }
    fn check_ind_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let ExportDeclDetail::Ind { num_params, num_indices: _, ref all, ref ctors, is_rec, is_reflexive: _, num_nested } = decl.detail else { return kfail(E_KERNEL_INVALID_IND, "expected Ind"); };
        let (is_delta, is_pinned_nested) = (self.is_delta_decl_id(decl.name), num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(decl.name));
        validate_ind_all_mutual_scc(decl.name, all, decl.value_expr.is_some(), num_nested, is_rec, is_delta, is_pinned_nested)
            .map_err(|err| self.map_ind_core_err(err, E_KERNEL_INVALID_IND, || format!("nested ind `{}`", self.dag.names().display(decl.name)), |e| format!("ind SCC failed ({e:?})")))?;
        let (mut block_names, mut sib_match) = (BTreeSet::new(), true);
        for &sib in all {
            block_names.insert(sib);
            let s = self.require_ind(sib, E_KERNEL_INVALID_IND, || "missing sibling Ind".into())?;
            let sp = s.num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(sib);
            sib_match &= s.is_rec == is_rec;
            req_k!(s.decl.level_params == decl.level_params && s.num_params == num_params && s.all == all.as_slice() && s.num_nested == num_nested && verify_nested_inductive_admission(s.num_nested, s.is_rec, self.is_delta_decl_id(sib), sp, sp).is_ok(), E_KERNEL_INVALID_IND, "mutual sibling mismatch");
            block_names.extend(s.ctors.iter().copied());
            if let Some(sm) = self.dag.inductive_siblings(sib) { block_names.extend(sm.iter().copied()); }
        }
        self.reject_block_mentions(ty_k, &block_names, all, E_KERNEL_INVALID_IND, |n| format!("ind `{}` mentions own block", n.display(decl.name)))?;
        let _ = self.ensure_sort(ty_k, 0)?;
        self.with_saved_lctx(|checker| {
            let (params, ind_level) = checker.open_ind_params_and_level(decl, E_KERNEL_INVALID_IND)?;
            for &sib in all.iter().filter(|&&s| s != decl.name) {
                let s = checker.require_ind(sib, E_KERNEL_INVALID_IND, || "missing sibling Ind".into())?;
                let ni = usize::try_from(s.num_indices).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_IND, "sibling num_indices overflow"))?;
                checker.with_saved_lctx(|c2| {
                    let sroot = c2.import_expr(s.decl.type_expr, 0)?;
                    let scur = c2.check_param_telescope_match(sroot, &params, false, E_KERNEL_INVALID_IND, "sibling param short", "sibling param mismatch")?;
                    let (_, _, mut tail) = c2.open_n_forall_binders_inner(scur, ni, false, E_KERNEL_INVALID_IND, "sibling index malformed")?;
                    tail = c2.whnf(tail, 0)?;
                    match *c2.exprs.get(tail) { KExpr::Sort(su) if c2.levels.is_eq(su, ind_level)? => Ok(()), _ => kfail(E_KERNEL_INVALID_IND, "mutual sibling sort mismatch") }
                })?;
            }
            Ok(())
        })?;
        let mut seen_ctors = BTreeSet::new();
        for (i, &cn) in ctors.iter().enumerate() {
            req_k!(seen_ctors.insert(cn), E_KERNEL_INVALID_IND, "duplicate ctor");
            let c = self.require_ctor(cn, E_KERNEL_INVALID_IND, || "missing ctor".into())?;
            req_k!(c.induct == decl.name && c.cidx == i as u64 && c.num_params == num_params && c.decl.level_params == decl.level_params, E_KERNEL_INVALID_IND, "ctor metadata mismatch");
        }
        let mut has_rec_field = false;
        if sib_match && is_rec && num_nested == 0 {
            let ind_all_set: BTreeSet<u32> = all.iter().copied().collect();
            'scan: for &sib in all {
                let Some(s) = self.get_ind_opt(sib) else { continue };
                for &cn in s.ctors {
                    let Some(c) = self.get_ctor_opt(cn) else { continue };
                    let found = self.with_saved_lctx(|ch| {
                        let cur = ch.import_expr(c.decl.type_expr, 0)?;
                        let Ok((_, _, cur)) = ch.open_n_forall_binders(cur, usize::try_from(c.num_params).unwrap_or(0).min(ch.limits.max_depth), "ctor params") else { return Ok(false); };
                        let Ok((fields, _, _)) = ch.open_n_forall_binders(cur, usize::try_from(c.num_fields).unwrap_or(0).min(ch.limits.max_depth), "ctor fields") else { return Ok(false); };
                        for &(_, _, fty) in &fields { let wf = ch.whnf(fty, 0)?; if ch.expr_mentions_any(wf, &ind_all_set, 0)? { return Ok(true); } }
                        Ok(false)
                    })?;
                    if found { has_rec_field = true; break 'scan; }
                }
            }
        }
        let v_rec = VerifiedIndRecMetadata::verify(is_rec, sib_match, num_nested != 0, has_rec_field).map_err(|e| NoStdKernelError::new(E_KERNEL_INVALID_IND, format!("isRec check failed ({e:?})")))?;
        self.run_decl_driver(decl, DeclCheckPayload::Ind { self_name: decl.name, all, has_value_expr: decl.value_expr.is_some(), num_nested, is_rec: v_rec.is_rec(), is_delta_decl: is_delta, is_pinned_nested, ty_is_sort: true }).map_err(|err| self.map_driver_step_err(err))
    }
    fn check_strictly_positive(&mut self, field_ty: KExprId, ind_block: &BTreeSet<u32>, param_fvs: &[KExprId], ind_lps: &[u32], depth: usize) -> Result<bool, NoStdKernelError> {
        self.check_budget(depth)?; let nd = depth.saturating_add(1);
        let Some(w) = (if self.expr_mentions_any(field_ty, ind_block, 0)? { let w = self.whnf(field_ty, nd)?; self.expr_mentions_any(w, ind_block, 0)?.then_some(w) } else { None }) else { return Ok(check_strictly_positive_step(StrictPosOccurrence::NoIndMention).unwrap_or(false)); };
        if let KExpr::ForallE { name: _, ty: dom, body } = self.exprs.get(w).clone() {
            let dom_mentions_ind = self.expr_mentions_any(dom, ind_block, 0)?;
            let _ = check_strictly_positive_step(StrictPosOccurrence::ForallArrow { dom_mentions_ind }).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, "non-strictly-positive arrow"))?;
            return self.with_saved_lctx(|c| { let (_, fv) = c.push_local(dom, None)?; let op = c.instantiate1(body, fv)?; c.check_strictly_positive(op, ind_block, param_fvs, ind_lps, nd) });
        }
        let (head, args) = self.exprs.decompose_app(w);
        let KExpr::Const { name: ind_nm, us } = self.exprs.get(head).clone() else {
            let _ = check_strictly_positive_step(StrictPosOccurrence::AppliedHead { head_is_const: false, head_in_ind_all: false, us_len: 0, ind_lps_len: ind_lps.len(), all_us_eq_params: false, args_len: args.len(), target_num_params: 0, target_num_indices: 0, param_fvs_len: param_fvs.len(), all_params_def_eq: false, any_index_mentions_ind: false });
            return kfail(E_KERNEL_INVALID_CTOR, "non-strictly-positive head");
        };
        req_k!(ind_block.contains(&ind_nm), E_KERNEL_INVALID_CTOR, "nested or non-positive inductive");
        let target = self.require_ind(ind_nm, E_KERNEL_INVALID_CTOR, || "missing recursive Ind".into())?;
        let all_us_eq_params = self.check_levels_match_params(&us, ind_lps)?;
        let mut all_params_def_eq = args.len() >= param_fvs.len() && (param_fvs.len() as u64) == target.num_params;
        if all_params_def_eq { for (i, &pfv) in param_fvs.iter().enumerate() { if !self.is_def_eq_core(args[i], pfv, nd)? { all_params_def_eq = false; break; } } }
        let mut any_idx = false;
        if let Some(ia) = args.get(param_fvs.len()..) { for &a in ia { if self.expr_mentions_any(a, ind_block, 0)? { any_idx = true; break; } } }
        check_strictly_positive_step(StrictPosOccurrence::AppliedHead { head_is_const: true, head_in_ind_all: true, us_len: us.len(), ind_lps_len: ind_lps.len(), all_us_eq_params, args_len: args.len(), target_num_params: target.num_params, target_num_indices: target.num_indices, param_fvs_len: param_fvs.len(), all_params_def_eq, any_index_mentions_ind: any_idx }).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, "strict positivity failed"))
    }
    fn check_ctor_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } = decl.detail else { return kfail(E_KERNEL_INVALID_CTOR, "expected Ctor"); };
        let ind = self.require_ind(induct, E_KERNEL_INVALID_CTOR, || "ctor parent not Ind".into())?;
        let (ctor_pin, ind_pin, is_delta) = (ind.num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(decl.name), ind.num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(induct), self.is_delta_decl_id(decl.name));
        let (nf, is_pinned_nested) = validate_ctor_telescope_and_metadata(decl.value_expr.is_some(), decl.name, cidx, num_params, num_fields, &decl.level_params, ind.num_params, ind.ctors, &ind.decl.level_params, ind.is_rec, self.limits.max_depth, ind.num_nested, is_delta, ctor_pin, ind_pin)
            .map_err(|err| self.map_ind_core_err(err, E_KERNEL_INVALID_CTOR, || "nested ctor forbidden".into(), |e| format!("ctor metadata failed ({e:?})")))?;
        let (ind_block, mut forbidden): (BTreeSet<u32>, BTreeSet<u32>) = (ind.all.iter().copied().collect(), BTreeSet::from([decl.name]));
        for &sib in ind.all {
            if let Some(s) = self.get_ind_opt(sib) { forbidden.extend(s.ctors.iter().copied()); }
            if let Some(ms) = self.dag.inductive_siblings(sib) { forbidden.extend(ms.iter().copied().filter(|m| !ind_block.contains(m))); }
        }
        self.reject_block_mentions(ty_k, &forbidden, ind.all, E_KERNEL_INVALID_CTOR, |n| format!("ctor `{}` references own block", n.display(decl.name)))?;
        let _ = self.ensure_sort(ty_k, 0)?;
        self.with_saved_lctx(|ch| {
            let (ind_params, ind_level) = ch.open_ind_params_and_level(ind.decl, E_KERNEL_INVALID_CTOR)?;
            let (ind_is_prop, param_fvs): (bool, Vec<KExprId>) = (ch.levels.is_zero(ind_level)?, ind_params.iter().map(|&(_, fv, _)| fv).collect());
            let mut cur = ch.check_param_telescope_match(ty_k, &ind_params, true, E_KERNEL_INVALID_CTOR, "ctor param short", "ctor param mismatch")?;
            for _ in 0..nf {
                cur = ch.whnf(cur, 0)?;
                let KExpr::ForallE { name: _, ty: fty, body } = *ch.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_CTOR, "ctor field short"); };
                let fsort = ch.ensure_sort(fty, 0)?;
                req_k!(ind_is_prop || ch.levels.is_leq(fsort, ind_level, 0, 0)?, E_KERNEL_INVALID_CTOR, "ctor field universe > ind level");
                let frec = is_pinned_nested || ch.check_strictly_positive(fty, &ind_block, &param_fvs, &ind.decl.level_params, 0)?;
                req_k!(!frec || ind.is_rec, E_KERNEL_INVALID_CTOR, "recursive ctor field on non-rec Ind");
                let (_, fv) = ch.push_local(fty, None)?; cur = ch.instantiate1(body, fv)?;
            }
            let ret = ch.whnf(cur, 0)?; let (rh, rargs) = ch.exprs.decompose_app(ret);
            let KExpr::Const { name: rnm, us: rus } = ch.exprs.get(rh).clone() else { return kfail(E_KERNEL_INVALID_CTOR, "ctor return not Ind"); };
            req_k!(rnm == induct && ch.check_levels_match_params(&rus, &ind.decl.level_params)? && rargs.len() == param_fvs.len().saturating_add(ind.num_indices as usize), E_KERNEL_INVALID_CTOR, "ctor return mismatch");
            for (i, &pfv) in param_fvs.iter().enumerate() { req_k!(ch.is_def_eq_core(rargs[i], pfv, 0)?, E_KERNEL_INVALID_CTOR, "ctor return param mismatch"); }
            for &ia in &rargs[param_fvs.len()..] { req_k!(!ch.expr_mentions_any(ia, &ind_block, 0)?, E_KERNEL_INVALID_CTOR, "ctor return index mentions Ind"); }
            Ok(())
        })?;
        self.run_decl_driver(decl, DeclCheckPayload::Ctor { has_value_expr: decl.value_expr.is_some(), ctor_name: decl.name, cidx, ctor_num_params: num_params, ctor_num_fields: num_fields, ctor_lps: &decl.level_params, ind_num_params: ind.num_params, ind_ctors: ind.ctors, ind_lps: &ind.decl.level_params, ind_is_rec: ind.is_rec, max_depth: self.limits.max_depth, num_nested: ind.num_nested, is_delta_decl: is_delta, ctor_pinned_nested: ctor_pin, ind_pinned_nested: ind_pin, ty_is_sort: true, strict_positivity_ok: true }).map_err(|err| self.map_driver_step_err(err))
    }
    fn ind_supports_subsingleton_elim(&mut self, ind: &IndDetailRef<'a>) -> Result<bool, NoStdKernelError> {
        if ind.all.len() != 1 || ind.num_nested != 0 { return Ok(false); }
        if ind.ctors.is_empty() { return Ok(true); }
        if ind.ctors.len() > 1 { return Ok(false); }
        let Some(ctor) = self.get_ctor_opt(ind.ctors[0]) else { return Ok(false); };
        if ctor.num_fields == 0 { return Ok(true); }
        self.with_saved_lctx(|ch| {
            let (ind_params, _) = ch.open_ind_params_and_level(ind.decl, E_KERNEL_INVALID_REC)?;
            let param_fvs: Vec<KExprId> = ind_params.iter().map(|&(_, fv, _)| fv).collect();
            let croot = ch.import_expr(ctor.decl.type_expr, 0)?;
            let Ok(cur) = ch.peel_param_binders(croot, &param_fvs, "subsingleton param") else { return Ok(false); };
            let Ok((fields, _, cur)) = ch.open_n_forall_binders(cur, usize::try_from(ctor.num_fields).unwrap_or(usize::MAX), "subsingleton fields") else { return Ok(false); };
            let ret = ch.whnf(cur, 0)?; let (_, rargs) = ch.exprs.decompose_app(ret);
            let ridx = rargs.get(ind_params.len()..).unwrap_or(&[]);
            for &(fid, _, fty) in &fields { if !ch.is_prop_type(fty, 0)? && !ridx.iter().any(|&a| matches!(*ch.exprs.get(a), KExpr::FVar(id) if id == fid)) { return Ok(false); } }
            Ok(true)
        })
    }
    fn get_rec_ctor_fields(&self, ctor_nm: u32, missing_msg: &'static str) -> Result<(&'a ExportDecl, usize), NoStdKernelError> {
        let c = self.require_ctor(ctor_nm, E_KERNEL_INVALID_REC, || missing_msg.into())?;
        Ok((c.decl, usize::try_from(c.num_fields).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, "ctor num_fields overflow"))?))
    }
    fn open_rec_ctor_fields(&mut self, ctor_nm: u32, param_fvs: &[KExprId], ctx: &'static str) -> Result<(Vec<IndParamBinder>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let (cdecl, nf) = self.get_rec_ctor_fields(ctor_nm, ctx)?;
        let ccur = self.import_expr(cdecl.type_expr, 0)?;
        let ccur = self.peel_param_binders(ccur, param_fvs, ctx)?;
        self.open_n_forall_binders(ccur, nf, ctx)
    }
    fn with_rec_field_ih<F: FnOnce(&mut Self, &[IndParamBinder], u32, &[KExprId], KExprId) -> Result<KExprId, NoStdKernelError>>(&mut self, f_ty: KExprId, fv_expr: KExprId, param_len: usize, build: F) -> Result<KExprId, NoStdKernelError> {
        self.with_saved_lctx(|c3| {
            let (extra, efvs, fcur) = c3.open_all_forall_binders(f_ty)?;
            let (fhead, fargs) = c3.exprs.decompose_app(fcur);
            let KExpr::Const { name: rec_ind_nm, us: _ } = *c3.exprs.get(fhead) else { return kfail(E_KERNEL_INVALID_REC, "non-inductive recursive field"); };
            let rec_indices = fargs.get(param_len..).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "recursive field missing params"))?;
            let applied_f = c3.exprs.mk_apps(fv_expr, &efvs)?;
            build(c3, &extra, rec_ind_nm, rec_indices, applied_f)
        })
    }
    fn build_ind_major_forall(&mut self, ind_decl: &ExportDecl, ind_nm: u32, num_indices: u64, ind_lps_k: &[KLevelId], param_fvs: &[KExprId], ret_fn: impl FnOnce(&mut Self, &[KExprId], KExprId) -> Result<KExprId, NoStdKernelError>) -> Result<KExprId, NoStdKernelError> {
        self.with_saved_lctx(|c2| {
            let cur = c2.import_expr(ind_decl.type_expr, 0)?;
            let cur = c2.peel_param_binders(cur, param_fvs, "inductive param telescope malformed")?;
            let ni = usize::try_from(num_indices).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, "num_indices overflow"))?;
            let (mut tail, idx_fvs, _) = c2.open_n_forall_binders(cur, ni, "inductive index telescope malformed")?;
            let ic = c2.exprs.alloc(KExpr::Const { name: ind_nm, us: ind_lps_k.to_vec() })?;
            let ip = c2.exprs.mk_apps(ic, param_fvs)?; let mty = c2.exprs.mk_apps(ip, &idx_fvs)?;
            let (mid, mfv) = c2.push_local(mty, None)?; let ret = ret_fn(c2, &idx_fvs, mfv)?;
            tail.push((mid, mfv, mty)); c2.mk_binders(&tail, ret, false)
        })
    }
    fn check_rec_decl(&mut self, decl: &ExportDecl, ty_k: KExprId, allowed_lps: &BTreeSet<u32>) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        req_k!(decl.value_expr.is_none(), E_KERNEL_INVALID_REC, "rec has value_expr");
        let ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } = decl.detail else { return kfail(E_KERNEL_INVALID_REC, "expected Rec"); };
        req_k!(!all.is_empty(), E_KERNEL_INVALID_REC, "rec empty `all`");
        let (rec_pin, parent_pin) = (self.dag.is_pinned_lean435_nested_decl(decl.name), self.dag.is_pinned_lean435_nested_decl(all[0]));
        if rec_pin && parent_pin && verify_nested_inductive_admission(1, true, self.is_delta_decl_id(decl.name), rec_pin, parent_pin).is_ok() {
            let _ = self.ensure_sort(ty_k, 0)?;
            for rule in rules { self.validate_expr_level_params(rule.rhs, allowed_lps)?; let rk = self.import_expr(rule.rhs, 0)?; let _ = self.infer_type_core(rk, true, 0)?; }
            self.check_budget(0)?;
            return Ok(VerifiedDeclSummary { name: decl.name, kind: DriverDeclKind::Rec, permitted_axiom_bit: 0, is_monomorphic: decl.level_params.is_empty(), type_is_strict_prop: false, value_matches_type: false, kind_obligations_verified: true });
        }
        let rec_name_str = self.dag.names().display(decl.name);
        let target_idx = all.iter().position(|&nm| rec_name_str == format!("{}.rec", self.dag.names().display(nm))).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, format!("rec `{rec_name_str}` unmatched")))?;
        let target_ind_nm = all[target_idx];
        let target = self.require_ind(target_ind_nm, E_KERNEL_INVALID_REC, || "rec target not Ind".into())?;
        req_k!(target.num_nested == 0 && target.all == all.as_slice(), E_KERNEL_INVALID_REC, "rec `all`/nested mismatch");
        let mut total_minors: u64 = 0;
        for &sib_nm in all {
            let s = self.require_ind(sib_nm, E_KERNEL_INVALID_REC, || "rec sibling not Ind".into())?;
            req_k!(s.num_params == target.num_params && s.num_nested == 0, E_KERNEL_INVALID_REC, "rec sibling metadata mismatch");
            total_minors = total_minors.saturating_add(s.ctors.len() as u64);
        }
        let ind_level = self.with_saved_lctx(|c| Ok(c.open_ind_params_and_level(target.decl, E_KERNEL_INVALID_REC)?.1))?;
        let (ind_is_prop, ind_def_nz, subsingleton_ok) = (self.levels.is_zero(ind_level)?, self.levels.is_definitely_nonzero(ind_level, 0), self.ind_supports_subsingleton_elim(&target)?);
        let k_single = target.ctors.len() == 1 && self.get_ctor_opt(target.ctors[0]).is_some_and(|c| c.num_fields == 0);
        let verified_k = VerifiedRecKFlag::verify(ind_is_prop, all.len(), target.ctors.len(), k_single, k).map_err(|e| NoStdKernelError::new(E_KERNEL_INVALID_REC, format!("k flag failed ({e:?})")))?;
        let rec_inp = RecTelescopeInput { has_value_expr: decl.value_expr.is_some(), all_len: all.len(), num_params, ind_num_params: target.num_params, num_indices, ind_num_indices: target.num_indices, num_motives, num_minors, total_minors, rules_len: rules.len(), target_ctors_len: target.ctors.len(), ind_is_prop, can_large_elim: ind_def_nz || subsingleton_ok, k_flag: verified_k.k_flag(), k_single_ctor_zero_fields: k_single };
        let elim_mode = validate_rec_telescope_and_elim(rec_inp, &decl.level_params, &target.decl.level_params).map_err(|err| match err { IndCoreError::IllegalPropElim => NoStdKernelError::new(E_KERNEL_ILLEGAL_PROP_ELIM, "illegal Prop elim"), _ => NoStdKernelError::new(E_KERNEL_INVALID_REC, format!("rec telescope failed ({err:?})")) })?;
        let v_le = VerifiedLargeElimProof::verify(!ind_def_nz, matches!(elim_mode, RecElimMode::PropOnly), all.len(), target.ctors.len(), subsingleton_ok).map_err(|_| NoStdKernelError::new(E_KERNEL_ILLEGAL_PROP_ELIM, "large elim check failed"))?;
        let elim_level = if v_le.elim_into_prop() { self.levels.zero() } else { self.levels.alloc(KLevel::Param(decl.level_params[0]))? };
        for (&exp_c, rule) in target.ctors.iter().zip(rules.iter()) {
            let ExportRecRule { ctor, nfields, rhs: _ } = *rule;
            req_k!(ctor == exp_c && nfields == self.get_rec_ctor_fields(ctor, "rec rule ctor")?.1 as u64, E_KERNEL_INVALID_REC, "rec rule ctor/nfields mismatch");
        }
        let _ = self.ensure_sort(ty_k, 0)?;
        let ind_lps_k: Vec<KLevelId> = target.decl.level_params.iter().map(|&lp| self.levels.alloc(KLevel::Param(lp))).collect::<Result<_, _>>()?;
        let rec_lps_k: Vec<KLevelId> = decl.level_params.iter().map(|&lp| self.levels.alloc(KLevel::Param(lp))).collect::<Result<_, _>>()?;
        let ind_block: BTreeSet<u32> = all.iter().copied().collect();
        let (expected_rec_ty, expected_rule_rhss) = self.with_saved_lctx(|ch| {
            let (param_binders, _) = ch.open_ind_params_and_level(target.decl, E_KERNEL_INVALID_REC)?;
            let param_fvs: Vec<KExprId> = param_binders.iter().map(|&(_, fv, _)| fv).collect();
            let (mut motive_binders, mut motive_fvs, elim_sort) = (Vec::with_capacity(all.len()), Vec::with_capacity(all.len()), ch.exprs.alloc(KExpr::Sort(elim_level))?);
            for &sib_nm in all {
                let s = ch.require_ind(sib_nm, E_KERNEL_INVALID_REC, || "missing sibling Ind".into())?;
                let mty = ch.build_ind_major_forall(s.decl, sib_nm, s.num_indices, &ind_lps_k, &param_fvs, |_, _, _| Ok(elim_sort))?;
                let (fid, fv) = ch.push_local(mty, None)?; motive_binders.push((fid, fv, mty)); motive_fvs.push(fv);
            }
            let (mut minor_binders, mut minor_fvs, mut target_specs) = (Vec::new(), Vec::new(), Vec::with_capacity(target.ctors.len()));
            for (sib_idx, &sib_nm) in all.iter().enumerate() {
                let s = ch.require_ind(sib_nm, E_KERNEL_INVALID_REC, || "missing sibling Ind".into())?;
                for &ctor_nm in s.ctors {
                    let minor_ty = ch.with_saved_lctx(|c2| {
                        let (fb, ffvs, ccur) = c2.open_rec_ctor_fields(ctor_nm, &param_fvs, "minor synth")?;
                        let mut ih_binders = Vec::new();
                        for &(_, fv, fty) in &fb {
                            if c2.expr_mentions_any(fty, &ind_block, 0)? {
                                let ih_ty = c2.with_rec_field_ih(fty, fv, param_fvs.len(), |c3, extra, rin, ridx, af| {
                                    let mi = all.iter().position(|&a| a == rin).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "rec field outside block"))?;
                                    let b = c3.exprs.mk_apps(motive_fvs[mi], ridx)?; let b = c3.exprs.alloc(KExpr::App(b, af))?; c3.mk_binders(extra, b, false)
                                })?;
                                let (iid, ifv) = c2.push_local(ih_ty, None)?; ih_binders.push((iid, ifv, ih_ty));
                            }
                        }
                        let ret = c2.whnf(ccur, 0)?; let (_, rargs) = c2.exprs.decompose_app(ret);
                        let ridx = rargs.get(param_fvs.len()..).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "ctor ret missing params"))?;
                        let cc = c2.exprs.alloc(KExpr::Const { name: ctor_nm, us: ind_lps_k.clone() })?;
                        let cp = c2.exprs.mk_apps(cc, &param_fvs)?; let ca = c2.exprs.mk_apps(cp, &ffvs)?;
                        let mr = c2.exprs.mk_apps(motive_fvs[sib_idx], ridx)?; let mr = c2.exprs.alloc(KExpr::App(mr, ca))?;
                        let wih = c2.mk_binders(&ih_binders, mr, false)?; c2.mk_binders(&fb, wih, false)
                    })?;
                    let (fid, fv) = ch.push_local(minor_ty, None)?; minor_binders.push((fid, fv, minor_ty)); minor_fvs.push(fv);
                    if sib_idx == target_idx { target_specs.push((fv, ctor_nm)); }
                }
            }
            let suffix = ch.build_ind_major_forall(target.decl, target_ind_nm, target.num_indices, &ind_lps_k, &param_fvs, |c2, idxs, mfv| { let r = c2.exprs.mk_apps(motive_fvs[target_idx], idxs)?; c2.exprs.alloc(KExpr::App(r, mfv)) })?;
            let prefix: Vec<IndParamBinder> = param_binders.iter().chain(&motive_binders).chain(&minor_binders).copied().collect();
            let exp_ty = ch.mk_binders(&prefix, suffix, false)?;
            let mut exp_rhss = Vec::with_capacity(target_specs.len());
            for &(minor_fv, ctor_nm) in &target_specs {
                let inner = ch.with_saved_lctx(|c2| {
                    let (fb, ffvs, _) = c2.open_rec_ctor_fields(ctor_nm, &param_fvs, "rhs synth")?;
                    let mut ih_terms = Vec::new();
                    for &(_, fv, fty) in &fb {
                        if c2.expr_mentions_any(fty, &ind_block, 0)? {
                            ih_terms.push(c2.with_rec_field_ih(fty, fv, param_fvs.len(), |c3, extra, rin, ridx, af| {
                                let rcn = if rin == target_ind_nm { decl.name } else { let s = format!("{}.rec", c3.dag.names().display(rin)); c3.dag.names().lookup_dotted(&s).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, format!("missing `{s}`")))? };
                                let mut rc = c3.exprs.alloc(KExpr::Const { name: rcn, us: rec_lps_k.clone() })?;
                                for sl in [&param_fvs[..], &motive_fvs[..], &minor_fvs[..], ridx] { rc = c3.exprs.mk_apps(rc, sl)?; }
                                let rc = c3.exprs.alloc(KExpr::App(rc, af))?; c3.mk_binders(extra, rc, true)
                            })?);
                        }
                    }
                    let ba = c2.exprs.mk_apps(minor_fv, &ffvs)?; let ba = c2.exprs.mk_apps(ba, &ih_terms)?; c2.mk_binders(&fb, ba, true)
                })?;
                exp_rhss.push(ch.mk_binders(&prefix, inner, true)?);
            }
            Ok((exp_ty, exp_rhss))
        })?;
        req_k!(self.is_def_eq_core(ty_k, expected_rec_ty, 0)?, E_KERNEL_INVALID_REC, "rec type mismatch");
        let pm_count = num_params.saturating_add(num_motives).saturating_add(num_minors) as usize;
        for (rule, &expected_rhs) in rules.iter().zip(expected_rule_rhss.iter()) {
            self.validate_expr_level_params(rule.rhs, allowed_lps)?;
            let rhs_k = self.import_expr(rule.rhs, 0)?; let _ = self.infer_type_core(rhs_k, true, 0)?;
            req_k!(self.is_def_eq_core(rhs_k, expected_rhs, 0)?, E_KERNEL_INVALID_REC, "rec rule rhs defeq mismatch");
            let total_lams = pm_count.saturating_add(rule.nfields as usize);
            let body_eq = self.with_saved_lctx(|ch| {
                let (mut ca, mut ce) = (rhs_k, expected_rhs);
                for _ in 0..total_lams {
                    let (&KExpr::Lam { name: _, ty: t1, body: b1 }, &KExpr::Lam { name: _, ty: t2, body: b2 }) = (ch.exprs.get(ca), ch.exprs.get(ce)) else { return Ok(false); };
                    if !ch.is_def_eq_core(t1, t2, 0)? { return Ok(false); }
                    let (_, fv) = ch.push_local(t1, None)?; (ca, ce) = (ch.instantiate1(b1, fv)?, ch.instantiate1(b2, fv)?);
                }
                ch.expr_alpha_eq(ca, ce, 0)
            })?;
            req_k!(body_eq, E_KERNEL_INVALID_REC, "rec rule rhs alpha mismatch");
        }
        self.run_decl_driver(decl, DeclCheckPayload::Rec { inp: rec_inp, rec_lps: &decl.level_params, ind_lps: &target.decl.level_params, ty_is_sort: true, rules_verified: true }).map_err(|err| self.map_driver_step_err(err))
    }
    fn check_decl(&mut self, decl: &ExportDecl) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        self.decl_checked_type_cache.clear(); self.decl_inferred_type_cache.clear(); self.decl_whnf_cache.clear(); self.decl_def_eq_true_cache.clear();
        let lp_count = check_export_dag_level_param_count_and_unique(&decl.level_params, self.limits.max_depth.max(MAX_NOSTD_EXPR_DEPTH)).map_err(|_| NoStdKernelError::new(E_KERNEL_UNBOUND_LEVEL_PARAM, "bad levelParams"))?;
        let allowed_lps: BTreeSet<u32> = decl.level_params[..lp_count].iter().copied().collect();
        self.validate_expr_level_params(decl.type_expr, &allowed_lps)?;
        if let Some(val_id) = decl.value_expr { self.validate_expr_level_params(val_id, &allowed_lps)?; }
        let ty_k = self.import_expr(decl.type_expr, 0)?;
        match &decl.detail {
            ExportDeclDetail::Axiom => {
                let (denial, ax_name) = (self.axiom_denial_code(), self.dag.names().display(decl.name));
                let actual_digest = self.dag.compute_transitive_decl_digest_by_id(decl.name).map_err(|e| NoStdKernelError::new(denial, e.message))?;
                let _ = self.ensure_sort(ty_k, 0)?;
                let pinned_opt = NOSTD_PINNED_PERMITTED_AXIOM_PINS.iter().find(|&&(a, _)| a == ax_name);
                let digest_ok = pinned_opt.is_some_and(|&(_, h)| decode_hex32_strict(h).is_ok_and(|p| p == actual_digest));
                let vax = VerifiedPinnedAxiom::verify(ax_name, actual_digest, pinned_opt.is_some(), digest_ok).map_err(|err| match err { ExportDagParseCoreError::InvalidRecordEnvelope => NoStdKernelError::new(denial, "forbidden axiom"), _ => NoStdKernelError::new(denial, "forged axiom digest") })?;
                self.run_decl_driver(decl, DeclCheckPayload::Axiom { ax_name_bytes: vax.name().as_bytes(), actual_digest: vax.digest(), ty_is_sort: true }).map_err(|err| match err { DriverCoreError::ForgedAxiomDigest | DriverCoreError::ForbiddenAxiom => NoStdKernelError::new(denial, "forbidden or forged axiom"), other => self.map_driver_step_err(other) })
            }
            ExportDeclDetail::Thm | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Opaque => {
                let ty_level = self.ensure_sort(ty_k, 0)?;
                if matches!(decl.detail, ExportDeclDetail::Thm) { req_k!(self.levels.is_zero(ty_level)?, E_KERNEL_THEOREM_NOT_PROP, "theorem not Prop"); }
                let val_id = decl.value_expr.ok_or_else(|| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, "missing value/proof term"))?;
                let val_k = self.import_expr(val_id, 0)?; let val_ty = self.infer_type_core(val_k, true, 0)?; let eq = self.is_def_eq_core(val_ty, ty_k, 0)?;
                let payload = match decl.detail {
                    ExportDeclDetail::Thm => DeclCheckPayload::Thm { ty_is_sort: true, ty_sort_level: ty_level.0, level_fuel: 256, has_value_expr: true, val_ty_def_eq_ty: eq },
                    ExportDeclDetail::Opaque => DeclCheckPayload::Opaque { ty_is_sort: true, has_value_expr: true, val_ty_def_eq_ty: eq },
                    _ => DeclCheckPayload::Def { ty_is_sort: true, has_value_expr: true, val_ty_def_eq_ty: eq },
                };
                self.run_decl_driver(decl, payload).map_err(|err| match err { DriverCoreError::TheoremNotProp => NoStdKernelError::new(E_KERNEL_THEOREM_NOT_PROP, "theorem not Prop"), DriverCoreError::TypeMismatch => NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, "value/proof type mismatch"), other => self.map_driver_step_err(other) })
            }
            ExportDeclDetail::Quot { quot_kind } => {
                self.check_quot_decl(decl, *quot_kind, ty_k)?;
                let dqk = match *quot_kind { QuotKind::Type => DriverQuotKind::Type, QuotKind::Ctor => DriverQuotKind::Ctor, QuotKind::Lift => DriverQuotKind::Lift, QuotKind::Ind => DriverQuotKind::Ind };
                self.run_decl_driver(decl, DeclCheckPayload::Quot { quot_kind: dqk, has_value_expr: decl.value_expr.is_some(), quot_eq_single_ctor_valid: true, ty_is_sort: true, quot_shape_valid: true }).map_err(|err| self.map_driver_step_err(err))
            }
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => self.check_ind_decl(decl, ty_k),
            ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: _ } => self.check_ctor_decl(decl, ty_k),
            ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => self.check_rec_decl(decl, ty_k, &allowed_lps),
        }
    }
    fn check_decl_with_ctx(&mut self, decl: &ExportDecl, scope: &str) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        self.check_decl(decl).map_err(|mut err| { err.message = format!("in {scope} `{}` ({}): {}", self.dag.names().display(decl.name), decl.kind.as_str(), err.message); err })
    }
}

// ---- 4. Reachable Closure Acyclicity & Topological Ordering ----
#[derive(Clone, Copy, PartialEq, Eq)] enum VisitState { Unvisited, Visiting, Visited }
pub(super) fn collect_decl_detail_deps<E: AstEnvView + ?Sized>(env: &E, decl: &ExportDecl, raw_deps: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> {
    let me = |e: OptionBNoStdError| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, e.message);
    collect_expr_deps_in_env(env, decl.type_expr, true, raw_deps).map_err(me)?;
    if let Some(v) = decl.value_expr { collect_expr_deps_in_env(env, v, true, raw_deps).map_err(me)?; }
    match &decl.detail {
        ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: _ } => raw_deps.extend(all.iter().chain(ctors.iter()).copied()),
        ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => { raw_deps.insert(*induct); }
        ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => { raw_deps.extend(all.iter().copied()); for r in rules { raw_deps.insert(r.ctor); collect_expr_deps_in_env(env, r.rhs, true, raw_deps).map_err(me)?; } }
        ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => {}
    }
    Ok(())
}
pub(super) fn run_topo_dfs<F: FnMut(u32) -> Result<Vec<u32>, NoStdKernelError>, D: Fn(u32) -> String>(roots: &[u32], rep_of: &BTreeMap<u32, u32>, block_members: &BTreeMap<u32, Vec<u32>>, max_decls: usize, mut collect_deps: F, display_name: D) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    struct Frame { rep: u32, deps: Vec<u32>, next_idx: usize }
    let (mut state, mut topo_blocks, mut total_decls) = (BTreeMap::new(), Vec::new(), 0usize);
    for &root_name in roots {
        let root_rep = *rep_of.get(&root_name).unwrap_or(&root_name);
        if state.get(&root_rep).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited { continue; }
        let root_deps = collect_deps(root_rep)?; state.insert(root_rep, VisitState::Visiting);
        let mut stack = vec![Frame { rep: root_rep, deps: root_deps, next_idx: 0 }];
        while let Some(frame) = stack.last_mut() {
            if frame.next_idx < frame.deps.len() {
                let next_rep = frame.deps[frame.next_idx]; frame.next_idx = frame.next_idx.saturating_add(1);
                match state.get(&next_rep).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue,
                    VisitState::Visiting => return kfail(E_KERNEL_CYCLIC_DECL, format!("cyclic decl `{}`", display_name(next_rep))),
                    VisitState::Unvisited => { let nd = collect_deps(next_rep)?; state.insert(next_rep, VisitState::Visiting); stack.push(Frame { rep: next_rep, deps: nd, next_idx: 0 }); }
                }
            } else {
                let done_rep = frame.rep; stack.pop(); state.insert(done_rep, VisitState::Visited);
                let members = block_members.get(&done_rep).cloned().unwrap_or_else(|| vec![done_rep]);
                total_decls = total_decls.saturating_add(members.len());
                req_k!(total_decls <= max_decls, E_KERNEL_DECL_LIMIT_EXCEEDED, format!("decls ({total_decls}) > limit ({max_decls})"));
                topo_blocks.push(members);
            }
        }
    }
    Ok(topo_blocks)
}
fn push_unique(v: &mut Vec<u32>, x: u32) { if !v.contains(&x) { v.push(x); } }
fn scc_kind_rank(kind: Option<ExportDeclKind>) -> u8 { match kind { Some(ExportDeclKind::Ind) => 0, Some(ExportDeclKind::Ctor) => 1, Some(ExportDeclKind::Rec) => 2, _ => 3 } }
fn build_reachable_topo_order_multi(dag: &ExportDag, root_names: &[u32], limits: &KernelCheckLimits) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    req_k!(!root_names.is_empty(), E_KERNEL_UNKNOWN_CONST, "at least one root required");
    for &rn in root_names { let _ = dag.get_decl(rn).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("root `{}` absent", dag.names().display(rn))))?; }
    let (mut rep_of, mut block_members, mut ind_block_by_primary): (BTreeMap<u32, u32>, BTreeMap<u32, Vec<u32>>, BTreeMap<u32, (Vec<u32>, Vec<u32>)>) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for &nm in dag.decl_order() {
        let Some(ExportDecl { detail: ExportDeclDetail::Ind { num_params: _, num_indices: _, ref all, ref ctors, is_rec: _, is_reflexive: _, num_nested: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = dag.get_decl(nm) else { continue };
        let Some(&primary) = all.first() else { continue };
        if !all.contains(&nm) || !all.iter().all(|&sib| dag.get_decl(sib).is_some_and(|sd| matches!(&sd.detail, ExportDeclDetail::Ind { num_params: _, num_indices: _, all: sa, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } if sa == all))) { continue; }
        let (ball, members) = ind_block_by_primary.entry(primary).or_insert_with(|| (all.clone(), Vec::new()));
        req_k!(ball == all, E_KERNEL_INVALID_IND, "inconsistent `all` for SCC");
        for &a in all { push_unique(members, a); }
        for &c in ctors { if dag.get_decl(c).is_some_and(|cd| matches!(cd.detail, ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } if induct == nm)) { push_unique(members, c); } }
    }
    for &nm in dag.decl_order() {
        if let Some(ExportDecl { detail: ExportDeclDetail::Rec { ref all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = dag.get_decl(nm) {
            if let Some((ball, members)) = all.first().and_then(|p| ind_block_by_primary.get_mut(p)) { if ball == all { push_unique(members, nm); } }
        }
    }
    for (primary, (ball, mut members)) in ind_block_by_primary {
        members.sort_by_key(|&m| scc_kind_rank(dag.get_decl(m).map(|d| d.kind)));
        for &m in &members {
            let md = dag.get_decl(m).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_IND, "SCC member missing"))?;
            let ok = match &md.detail {
                ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } | ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => all == &ball,
                ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => ball.contains(induct),
                ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => false,
            };
            req_k!(ok && rep_of.insert(m, primary).is_none(), E_KERNEL_INVALID_IND, "SCC member invariant violated");
        }
        block_members.insert(primary, members);
    }
    for &nm in dag.decl_order() { if !rep_of.contains_key(&nm) { rep_of.insert(nm, nm); block_members.insert(nm, vec![nm]); } }
    let collect_block_deps = |rep: u32| -> Result<Vec<u32>, NoStdKernelError> {
        let members = block_members.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind = members.iter().any(|&m| dag.get_decl(m).is_some_and(|d| matches!(d.kind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec)));
        let mut raw_deps = BTreeSet::new();
        for &m in &members { collect_decl_detail_deps(dag, dag.get_decl(m).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "decl missing"))?, &mut raw_deps)?; }
        let (mut dep_reps, mut seen) = (Vec::with_capacity(raw_deps.len()), BTreeSet::new());
        for dep in raw_deps {
            let _ = dag.get_decl(dep).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("undeclared `{}`", dag.names().display(dep))))?;
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep { if is_ind { continue; } return kfail(E_KERNEL_CYCLIC_DECL, format!("self-cyclic `{}`", dag.names().display(rep))); }
            if seen.insert(drep) { dep_reps.push(drep); }
        }
        Ok(dep_reps)
    };
    run_topo_dfs(root_names, &rep_of, &block_members, limits.max_decls, collect_block_deps, |id| dag.names().display(id))
}
fn tally_decl_kind(kind: ExportDeclKind, disp: impl FnOnce() -> String, theorems: &mut usize, defs: &mut usize, axioms: &mut BTreeSet<String>) {
    match kind { ExportDeclKind::Thm => *theorems = theorems.saturating_add(1), ExportDeclKind::Def | ExportDeclKind::Opaque => *defs = defs.saturating_add(1), ExportDeclKind::Axiom => { axioms.insert(disp()); } ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec | ExportDeclKind::Quot => {} }
}
fn ordered_permitted_axioms(axioms_set: &BTreeSet<String>) -> Vec<String> { NOSTD_PERMITTED_AXIOMS.iter().filter(|&&a| axioms_set.contains(a)).map(|&a| a.to_string()).collect() }

pub fn check_export_dag_kernel(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits) -> Result<NoStdKernelReport, NoStdKernelError> { check_export_dag_kernel_with_mode(dag, target_root, limits, KernelEvalMode::Standard) }
pub fn check_export_dag_kernel_with_mode(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<NoStdKernelReport, NoStdKernelError> { check_export_dag_kernel_with_observer(dag, target_root, limits, eval_mode, &mut NoOpUnfoldObserver) }
pub fn check_export_dag_kernel_with_observer<O: UnfoldObserver>(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits, eval_mode: KernelEvalMode, observer: &mut O) -> Result<NoStdKernelReport, NoStdKernelError> {
    validate_limits(limits)?;
    let root_name = dag.names().lookup_dotted(target_root).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("root `{target_root}` absent")))?;
    let topo_blocks = build_reachable_topo_order_multi(dag, &[root_name], limits)?;
    let (mut checker, mut checked_decls, mut checked_theorems, mut checked_defs, mut axioms_set) = (KernelChecker::new_with_mode_and_observer(dag, *limits, eval_mode, observer), 0usize, 0usize, 0usize, BTreeSet::new());
    for &nm in topo_blocks.iter().flatten() {
        let decl = dag.get_decl(nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "decl missing"))?;
        checker.check_decl_with_ctx(decl, "decl")?;
        checked_decls = checked_decls.saturating_add(1);
        tally_decl_kind(decl.kind, || dag.names().display(nm), &mut checked_theorems, &mut checked_defs, &mut axioms_set);
    }
    Ok(NoStdKernelReport { target_root: target_root.to_string(), checked_decls, checked_theorems, checked_defs, axioms_used: ordered_permitted_axioms(&axioms_set), steps_used: checker.steps, expr_nodes_allocated: checker.exprs.len() })
}

// ---- 5. Pre-Verified Base Checkpoint & Binary Merkle-Delta Replay (`NLD1`) ----
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum BaseCheckpointRoots<'a> { AllDeclsInDag, ReachableFrom(&'a [&'a str]) }
/// Sealed, immutable, pre-verified base kernel environment checkpoint (private fields/ctor).
pub struct BaseEnvCheckpoint {
    closure_blake3: [u8; 32], base_decl_names: BTreeSet<String>, verified_base_decl_ids: BTreeSet<u32>, sorted_base_decl_ids: Vec<u32>,
    base_permitted_axiom_mask: u8, base_axiom_masks: BTreeMap<u32, u8>, extra_base_names: BTreeMap<String, u32>, base_dag: ExportDag,
    levels: FrozenLevelArena, exprs: FrozenExprArena, export_level_map: BTreeMap<u64, KLevelId>, export_expr_map: BTreeMap<u64, KExprId>,
    checked_type_cache: BTreeMap<KExprId, KExprId>, inferred_type_cache: BTreeMap<KExprId, KExprId>, closed_whnf_cache: BTreeMap<KExprId, KExprId>,
    nat_pin_ok: bool, string_pin_ok: bool, nat_op_pin_ok: [bool; 8], axioms_used: Vec<String>, checked_theorems: usize, checked_defs: usize, steps_used: u64,
}
k_getters!(BaseEnvCheckpoint { copy closure_blake3: [u8; 32]; copy checked_theorems: usize; copy checked_defs: usize; copy steps_used: u64; ref base_decl_names: BTreeSet<String>; ref axioms_used: [String]; });
impl BaseEnvCheckpoint {
    pub fn base_decl_count(&self) -> usize { self.base_decl_names.len() }
    pub fn expr_nodes_allocated(&self) -> usize { self.exprs.nodes.len() }
    fn lookup_name_by_display(&self, display: &str) -> Option<u32> { if display.is_empty() { Some(0) } else { self.base_dag.names().lookup_dotted(display).or_else(|| self.extra_base_names.get(display).copied()) } }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaVerifyPolicy { pub target_root: Option<String>, pub expected_statement: Option<OptionBNoStdExprAst>, pub max_wire_bytes: usize, pub limits: KernelCheckLimits }
impl DeltaVerifyPolicy {
    pub const fn default_nostd() -> Self { Self { target_root: None, expected_statement: None, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: KernelCheckLimits::default_nostd() } }
    pub fn for_target_root(target_root: impl Into<String>) -> Self { Self { target_root: Some(target_root.into()), expected_statement: None, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: KernelCheckLimits::default_nostd() } }
}
/// Sealed `#![no_std]` CIC binary Merkle-delta verification report (private fields/ctor).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaKernelReport {
    base_closure_blake3: [u8; 32], delta_payload_blake3: [u8; 32], target_root: Option<String>, base_decl_count: usize,
    delta_checked_decls: usize, delta_checked_theorems: usize, delta_checked_defs: usize, axioms_used: Vec<String>,
    target_axioms_used: Option<Vec<String>>, meaning_closure_blake3: Option<[u8; 32]>, steps_used: u64,
    delta_expr_nodes_allocated: usize, total_expr_nodes_in_env: usize, delta_wire_bytes: usize,
}
k_getters!(BinaryDeltaKernelReport {
    copy meaning_closure_blake3: Option<[u8; 32]>; copy base_closure_blake3: [u8; 32]; copy delta_payload_blake3: [u8; 32];
    copy base_decl_count: usize; copy delta_checked_decls: usize; copy delta_checked_theorems: usize; copy delta_checked_defs: usize;
    copy steps_used: u64; copy delta_expr_nodes_allocated: usize; copy total_expr_nodes_in_env: usize; copy delta_wire_bytes: usize;
    ref axioms_used: [String]; deref target_axioms_used: [String]; deref target_root: str;
});

fn validate_limits(limits: &KernelCheckLimits) -> Result<(), NoStdKernelError> {
    let KernelCheckLimits { max_steps, max_depth, max_expr_nodes, max_decls } = *limits;
    validate_driver_limits(DriverLimits { max_steps, max_depth, max_expr_nodes, max_decls }).map_err(|_| NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, "KernelCheckLimits must be positive"))
}
fn check_no_delta_bit(val: u64, bit: u64, what: &str) -> Result<(), NoStdKernelError> { req_k!((val & bit) == 0, E_KERNEL_ALLOC_EXCEEDED, format!("{what} collided with delta tag bit")); Ok(()) }

pub fn checkpoint_base_env(base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_export_bytes: usize, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_env_with_mode(base_ndjson, roots, max_export_bytes, limits, KernelEvalMode::Standard) }
pub fn checkpoint_base_env_with_mode(base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_export_bytes: usize, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_dag_with_mode(ExportDag::parse_ndjson(base_ndjson, max_export_bytes).map_err(|e| NoStdKernelError::new(e.code, e.message))?, roots, limits, eval_mode)
}
pub fn checkpoint_base_dag(base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_dag_with_mode(base_dag, roots, limits, KernelEvalMode::Standard) }
pub fn checkpoint_base_dag_with_mode(base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    validate_limits(limits)?;
    let root_ids: Vec<u32> = match roots {
        BaseCheckpointRoots::AllDeclsInDag => { req_k!(!base_dag.decl_order().is_empty(), E_KERNEL_UNKNOWN_CONST, "base DAG empty"); base_dag.decl_order().to_vec() }
        BaseCheckpointRoots::ReachableFrom(rs) => { req_k!(!rs.is_empty(), E_KERNEL_UNKNOWN_CONST, "ReachableFrom requires >= 1 root"); rs.iter().map(|&r| base_dag.names().lookup_dotted(r).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("root `{r}` absent")))).collect::<Result<_, _>>()? }
    };
    let topo_blocks = build_reachable_topo_order_multi(&base_dag, &root_ids, limits)?;
    let (mut verified_base_decl_ids, mut base_decl_names, mut extra_base_names, mut axioms_set, mut checked_theorems, mut checked_defs) = (BTreeSet::new(), BTreeSet::new(), BTreeMap::new(), BTreeSet::new(), 0usize, 0usize);
    let (levels, exprs, export_level_map, export_expr_map, checked_type_cache, inferred_type_cache, closed_whnf_cache, nat_pin_ok, string_pin_ok, nat_op_pin_ok, steps_used) = {
        let mut checker = KernelChecker::new_with_mode_and_observer(&base_dag, *limits, eval_mode, NoOpUnfoldObserver);
        for &nm in topo_blocks.iter().flatten() {
            check_no_delta_bit(nm as u64, DELTA_NAME_BIT as u64, "base decl name")?;
            let decl = base_dag.get_decl(nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "base decl missing"))?;
            check_no_delta_bit(decl.type_expr, DELTA_ID_BIT, "base expr ID")?;
            if let Some(v) = decl.value_expr { check_no_delta_bit(v, DELTA_ID_BIT, "base expr ID")?; }
            checker.check_decl_with_ctx(decl, "base decl")?;
            verified_base_decl_ids.insert(nm);
            let disp = base_dag.names().display(nm);
            if base_dag.names().lookup_dotted(&disp).is_none() { extra_base_names.insert(disp.clone(), nm); }
            for &lp in &decl.level_params {
                check_no_delta_bit(lp as u64, DELTA_NAME_BIT as u64, "base levelParam")?;
                let lpd = base_dag.names().display(lp); if base_dag.names().lookup_dotted(&lpd).is_none() { extra_base_names.insert(lpd, lp); }
            }
            tally_decl_kind(decl.kind, || disp.clone(), &mut checked_theorems, &mut checked_defs, &mut axioms_set);
            base_decl_names.insert(disp);
        }
        for &eid in checker.export_level_map.keys().chain(checker.export_expr_map.keys()) { check_no_delta_bit(eid, DELTA_ID_BIT, "base export ID")?; }
        let nat_pin = checker.nm_nat.is_some_and(|n| verified_base_decl_ids.contains(&n)) && checker.is_pinned_lean435_nat();
        let str_pin = checker.nm_string.is_some_and(|s| verified_base_decl_ids.contains(&s)) && checker.is_pinned_lean435_string();
        let mut op_pins = [false; 8];
        if nat_pin { for op in NatBuiltinOp::ALL { op_pins[op as usize] = base_dag.names().lookup_dotted(op.meta().0).is_some_and(|id| verified_base_decl_ids.contains(&id)) && checker.is_pinned_lean435_nat_op(op); } }
        (checker.levels.freeze(), checker.exprs.freeze(), checker.export_level_map, checker.export_expr_map, checker.checked_type_cache, checker.inferred_type_cache, checker.closed_whnf_cache, nat_pin, str_pin, op_pins, checker.steps)
    };
    let closure_blake3 = compute_base_closure_blake3(&base_dag, &base_decl_names).map_err(|e| NoStdKernelError::new(e.code, e.message))?;
    let axioms_used = ordered_permitted_axioms(&axioms_set);
    let base_permitted_axiom_mask = axioms_used.iter().fold(0u8, |m, a| m | permitted_axiom_bit(a).unwrap_or(0));
    let sorted_base_decl_ids: Vec<u32> = verified_base_decl_ids.iter().copied().collect();
    let base_axiom_masks = compute_base_axiom_masks(&base_dag, &topo_blocks, &verified_base_decl_ids)?;
    Ok(BaseEnvCheckpoint { closure_blake3, base_decl_names, verified_base_decl_ids, sorted_base_decl_ids, base_permitted_axiom_mask, base_axiom_masks, extra_base_names, base_dag, levels, exprs, export_level_map, export_expr_map, checked_type_cache, inferred_type_cache, closed_whnf_cache, nat_pin_ok, string_pin_ok, nat_op_pin_ok, axioms_used, checked_theorems, checked_defs, steps_used })
}
fn permitted_axiom_bit(name: &str) -> Option<u8> { match name { "propext" => Some(AXIOM_BIT_PROPEXT), "Classical.choice" => Some(AXIOM_BIT_CLASSICAL_CHOICE), "Quot.sound" => Some(AXIOM_BIT_QUOT_SOUND), _ => None } }
fn base_decl_direct_deps(dag: &ExportDag, decl: &ExportDecl) -> Result<BTreeSet<u32>, NoStdKernelError> {
    let (mut deps, mut seen, mut stack) = (BTreeSet::new(), BTreeSet::new(), vec![decl.type_expr]);
    if let Some(v) = decl.value_expr { stack.push(v); }
    while let Some(id) = stack.pop() {
        if !seen.insert(id) { continue; }
        let expr = dag.get_expr(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling base expr 0x{id:x}")))?;
        if let ExportExpr::Const { name, us: _ } = expr { deps.insert(*name); }
        push_export_expr_children(expr, &mut stack);
    }
    Ok(deps)
}
fn compute_base_axiom_masks(dag: &ExportDag, topo_blocks: &[Vec<u32>], verified: &BTreeSet<u32>) -> Result<BTreeMap<u32, u8>, NoStdKernelError> {
    let (mut masks, mut deps_cache): (BTreeMap<u32, u8>, BTreeMap<u32, Vec<u32>>) = (BTreeMap::new(), BTreeMap::new());
    for block in topo_blocks {
        for &d in block {
            let decl = dag.get_decl(d).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "verified base decl missing"))?;
            let deps: Vec<u32> = base_decl_direct_deps(dag, decl)?.into_iter().filter(|dep| *dep != d && verified.contains(dep)).collect();
            let self_mask = if decl.kind == ExportDeclKind::Axiom { let nm = dag.names().display(d); permitted_axiom_bit(&nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_FORBIDDEN_AXIOM, format!("non-permitted axiom `{nm}`")))? } else { 0u8 };
            let mask = deps.iter().fold(self_mask, |m, dep| m | masks.get(dep).copied().unwrap_or(0));
            masks.insert(d, mask); deps_cache.insert(d, deps);
        }
        if block.len() > 1 {
            loop {
                let mut changed = false;
                for &d in block {
                    let m = deps_cache.get(&d).map(Vec::as_slice).unwrap_or(&[]).iter().fold(masks.get(&d).copied().unwrap_or(0), |acc, dep| acc | masks.get(dep).copied().unwrap_or(0));
                    if masks.get(&d) != Some(&m) { masks.insert(d, m); changed = true; }
                }
                if !changed { break; }
            }
        }
    }
    Ok(masks)
}

mod code_binding;
mod delta_verify;
pub use code_binding::{DeltaCodeBinding, DELTA_MEANING_CLOSURE_DOMAIN, E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH};
pub use delta_verify::{derive_delta_meaning_closure_blake3, verify_binary_delta_export, verify_binary_delta_export_with_code_binding, verify_binary_delta_export_with_mode, verify_binary_delta_export_with_observer, verify_delta_against_base_checkpoint};

impl crate::ports::NoStdLeanKernel {
    pub fn checkpoint_base_env(&self, base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_export_bytes: usize, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_env_with_mode(base_ndjson, roots, max_export_bytes, limits, self.eval_mode()) }
    pub fn checkpoint_base_dag(&self, base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_dag_with_mode(base_dag, roots, limits, self.eval_mode()) }
    pub fn verify_binary_delta_export(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { verify_binary_delta_export_with_mode(base_checkpoint, delta_bytes, policy, self.eval_mode()) }
    pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, observer: &mut O) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { verify_binary_delta_export_with_observer(base_checkpoint, delta_bytes, policy, self.eval_mode(), observer) }
    pub fn verify_binary_delta_export_with_code_binding(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, binding: &DeltaCodeBinding, exact_code: &[u8]) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { verify_binary_delta_export_with_code_binding(base_checkpoint, delta_bytes, policy, self.eval_mode(), binding, exact_code) }
    pub fn verify_delta_against_base_checkpoint(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { self.verify_binary_delta_export(base_checkpoint, delta_bytes, policy) }
}
