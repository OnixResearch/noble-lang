#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).

use alloc::{collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec, vec::Vec};
use noble_pcc_elf_core::{
    dag_scc_core::{is_valid_struct_proj_target, validate_quot_eq_single_ctor},
    lean_kernel_arena_core::{
        can_skip_abstract_fvar, can_skip_instantiate, check_arena_alloc_capacity, check_bvar_within_depth, check_checkpoint_and_expr_bounds,
        check_checkpoint_base_le_total, checked_next_binder_offset, classify_instantiate_rev_bvar, compute_expr_meta, is_expr_closed_for_memo,
        open_addr_advance_slot, open_addr_initial_slot, open_addr_should_grow, resolve_layered_expr_slot, shift_bvar_up_for_abstract,
        ArenaCoreError, ArenaSlotLocation, ClosedTermCacheKey, ExprMeta, ExprNodeKind, MemoCacheKind, SubstBVarAction, HASHCONS_EMPTY_SLOT,
        HASHCONS_MAX_PROBES, HASHCONS_MIN_TABLE_CAP,
    },
    lean_kernel_ind_core::{
        check_app_typing, check_const_universe_arity, check_ind_is_rec_and_siblings_exact, check_inductive_recursor_major_bounds, check_let_typing,
        check_nat_literal_typing, check_pi_typing, check_proj_header_typing, check_proj_prop_field_guard, check_prop_large_elim_sound,
        check_quot_decl_header_and_arity, check_rec_k_flag_exact, check_strictly_positive_step, check_string_literal_typing,
        is_canonical_decimal_nat_bytes, validate_ctor_telescope_and_metadata, validate_ind_all_mutual_scc, validate_rec_telescope_and_elim,
        verify_nested_inductive_admission, verify_pinned_nat_digest, verify_pinned_nat_op_digest, verify_pinned_string_digest, IndCoreError,
        ProjTypingInput, RecElimMode, RecTelescopeInput, StrictPosOccurrence,
        driver::{
            check_decl_driver, check_driver_depth_and_step, decide_memo_insert, decide_memo_lookup, infer_type_driver_step, is_def_eq_driver_step,
            validate_driver_limits, whnf_driver_step, DeclCheckInput, DeclCheckPayload, DefEqStepAction, DefEqStepInput, DriverBudgetState,
            DriverCoreError, DriverDeclKind, DriverLimits, DriverMemoInsertDecision, DriverMemoVerdict, DriverQuotKind, InferStepAction,
            InferStepInput, VerifiedDeclSummary, WhnfStepAction, WhnfStepInput, AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND,
        },
    },
    lean_kernel_level_core::{
        check_depth_bound, check_pi_sort_predicativity_sound, check_sort_no_girard_self_typing, check_sort_typing_level_bound, classify_imax_rule,
        classify_max_rule, consume_fuel, is_definitely_nonzero as verus_level_is_definitely_nonzero, is_strict_prop_sort,
        level_leq as verus_level_leq, level_node_imax, level_node_max, level_node_param, level_node_succ, level_node_zero, IMaxReduction,
        LeanKernelLevelError, LevelNode, LevelNodeKind, MaxReduction,
    },
    lean_kernel_whnf_core::{
        check_def_eq_fuel_and_structural_match, check_whnf_step_budget_and_depth, compute_rec_reduction_layout, eval_pinned_nat_builtin,
        guard_delta_unfold, guard_k_like_reduction, guard_nat_lit_expand, guard_proj_reduction, guard_quot_reduction, guard_struct_eta_def_eq,
        guard_struct_eta_expand, validate_iota_ctor_args, CoreNatBuiltinOp, CoreQuotKind, CoreReducibilityHint, NatBuiltinOutcome,
        QuotReductionLayout, RecReductionLayout, WhnfCoreError,
    },
    tcb_parsers::export_dag_parse_core::{check_export_dag_level_param_count_and_unique, ExportDagParseCoreError},
};
use crate::{
    binary_delta_export::{compute_base_closure_blake3, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL, E_DELTA_FORBIDDEN_AXIOM, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE, MAX_DELTA_WIRE_BYTES},
    option_b_dag::{collect_expr_deps_in_env, decode_hex32_strict, hash_tagged_digests, push_export_expr_children, AstEnvView, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel, ExportLit, ExportRecRule, OptionBNoStdError, OptionBNoStdExprAst, QuotKind, ReducibilityHint, VerifiedPinnedAxiom, E_NOSTD_OPTB_STMT_MISMATCH, MAX_NOSTD_EXPR_DEPTH, NOSTD_PERMITTED_AXIOMS, NOSTD_PINNED_PERMITTED_AXIOM_PINS, OPTB_BASE_DECL_DIGEST_DOMAIN},
    recipe::{define_coded_error, impl_getters, pub_err_codes},
};

macro_rules! req_k { ($cond:expr, $code:expr, $msg:expr) => { if !$cond { return kfail($code, $msg); } }; }
pub_err_codes!(
    E_KERNEL_UNKNOWN_CONST, E_KERNEL_CYCLIC_DECL, E_KERNEL_FORBIDDEN_AXIOM, E_KERNEL_UNBOUND_LEVEL_PARAM, E_KERNEL_LEVEL_ARITY_MISMATCH,
    E_KERNEL_UNIVERSE_ARITY_MISMATCH, E_KERNEL_TYPE_MISMATCH, E_KERNEL_THEOREM_NOT_PROP, E_KERNEL_NOT_A_TYPE, E_KERNEL_NOT_A_FUNCTION,
    E_KERNEL_INVALID_PROJ, E_KERNEL_ILLEGAL_PROP_ELIM, E_KERNEL_INVALID_NAT_LIT, E_KERNEL_INVALID_QUOT, E_KERNEL_INVALID_IND,
    E_KERNEL_INVALID_CTOR, E_KERNEL_INVALID_REC, E_KERNEL_UNBOUND_BVAR, E_KERNEL_FUEL_EXHAUSTED, E_KERNEL_DEPTH_EXCEEDED,
    E_KERNEL_ALLOC_EXCEEDED, E_KERNEL_DECL_LIMIT_EXCEEDED,
);
#[derive(Clone, Copy, Debug, PartialEq, Eq)] enum NatBuiltinOp { Add = 0, Sub = 1, Mul = 2, Div = 3, Mod = 4, Pow = 5, Beq = 6, Ble = 7 }
impl NatBuiltinOp {
    const ALL: [Self; 8] = [Self::Add, Self::Sub, Self::Mul, Self::Div, Self::Mod, Self::Pow, Self::Beq, Self::Ble];
    const fn meta(self) -> (&'static str, CoreNatBuiltinOp) {
        match self { Self::Add => ("Nat.add", CoreNatBuiltinOp::Add), Self::Sub => ("Nat.sub", CoreNatBuiltinOp::Sub), Self::Mul => ("Nat.mul", CoreNatBuiltinOp::Mul), Self::Div => ("Nat.div", CoreNatBuiltinOp::Div), Self::Mod => ("Nat.mod", CoreNatBuiltinOp::Mod), Self::Pow => ("Nat.pow", CoreNatBuiltinOp::Pow), Self::Beq => ("Nat.beq", CoreNatBuiltinOp::Beq), Self::Ble => ("Nat.ble", CoreNatBuiltinOp::Ble) }
    }
}
type IndParamBinder = (u32, KExprId, KExprId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct KernelCheckLimits { pub max_steps: u64, pub max_depth: usize, pub max_expr_nodes: usize, pub max_decls: usize }
impl KernelCheckLimits { pub const fn default_nostd() -> Self { Self { max_steps: 4_000_000, max_depth: 256, max_expr_nodes: 500_000, max_decls: 50_000 } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum KernelEvalMode { Standard, PlainWayNoMemo }
impl KernelEvalMode { pub const fn uses_memos_and_fastpaths(self) -> bool { matches!(self, Self::Standard) } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum DeltaUnfoldContext { Whnf, DefEqLeft, DefEqRight }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct DeltaUnfoldEvent { pub decl_name: String, pub context: DeltaUnfoldContext }

pub trait UnfoldObserver { const IS_NOOP: bool = false; fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext); }
impl<O: UnfoldObserver> UnfoldObserver for &mut O { const IS_NOOP: bool = O::IS_NOOP; #[inline] fn on_delta_unfold(&mut self, d: &str, c: DeltaUnfoldContext) { (**self).on_delta_unfold(d, c); } }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] pub struct NoOpUnfoldObserver;
impl UnfoldObserver for NoOpUnfoldObserver { const IS_NOOP: bool = true; #[inline(always)] fn on_delta_unfold(&mut self, _: &str, _: DeltaUnfoldContext) {} }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct RecordingUnfoldObserver { events: Vec<DeltaUnfoldEvent>, max_events: usize, total_unfolds: u64, dropped_events: u64 }
impl_getters!(RecordingUnfoldObserver { copy max_events: usize, copy total_unfolds: u64, copy dropped_events: u64, ref events: [DeltaUnfoldEvent] });
impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: usize) -> Self { Self { events: Vec::new(), max_events, total_unfolds: 0, dropped_events: 0 } }
    pub fn unfolded_decl_names(&self) -> BTreeSet<String> { self.events.iter().map(|ev| ev.decl_name.clone()).collect() }
}
impl UnfoldObserver for RecordingUnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext) {
        self.total_unfolds = self.total_unfolds.saturating_add(1);
        if self.events.len() < self.max_events { self.events.push(DeltaUnfoldEvent { decl_name: decl_name.to_string(), context }); } else { self.dropped_events = self.dropped_events.saturating_add(1); }
    }
}
#[inline] pub fn guard_delta_unfold_observed<O: UnfoldObserver>(observer: &mut O, decl_name: &str, context: DeltaUnfoldContext, is_def_kind: bool, has_value: bool, expected_lps: usize, actual_us: usize) -> Result<bool, WhnfCoreError> {
    let should = guard_delta_unfold(is_def_kind, has_value, expected_lps, actual_us)?;
    if should && !O::IS_NOOP { observer.on_delta_unfold(decl_name, context); } Ok(should)
}

define_coded_error!(NoStdKernelError);
#[inline] fn kerr(code: &'static str, msg: impl Into<String>) -> NoStdKernelError { NoStdKernelError::new(code, msg) }
#[inline] fn kfail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, NoStdKernelError> { Err(kerr(code, msg)) }
#[inline] fn alloc_err(msg: impl Into<String>) -> NoStdKernelError { kerr(E_KERNEL_ALLOC_EXCEEDED, msg) }
#[inline] fn check_univ_arity(exp: usize, got: usize, what: &str) -> Result<(), NoStdKernelError> { req_k!(exp == got, E_KERNEL_UNIVERSE_ARITY_MISMATCH, format!("{what} arity: {exp} != {got}")); Ok(()) }

#[derive(Clone, Debug, PartialEq, Eq)] pub struct NoStdKernelReport { target_root: String, checked_decls: usize, checked_theorems: usize, checked_defs: usize, axioms_used: Vec<String>, steps_used: u64, expr_nodes_allocated: usize }
impl_getters!(NoStdKernelReport { copy checked_decls: usize, copy checked_theorems: usize, copy checked_defs: usize, copy steps_used: u64, copy expr_nodes_allocated: usize, ref target_root: str, ref axioms_used: [String] });

// ---- 1. Arena-Allocated Universe Levels & Expressions ----
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] struct KLevelId(u32);
mod cic_witnesses {
    use super::{check_ind_is_rec_and_siblings_exact, check_pi_sort_predicativity_sound, check_prop_large_elim_sound, check_rec_k_flag_exact, check_sort_no_girard_self_typing, IndCoreError, KLevelId, LeanKernelLevelError};
    macro_rules! cic_witness {
        ($name:ident, $field:ident : $fty:ty, $err:ty, ($($arg:ident : $aty:ty),*), $check:expr, $val:expr) => {
            #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub(super) struct $name { $field: $fty }
            impl $name { pub(super) const fn verify($($arg: $aty),*) -> Result<Self, $err> { match $check { Ok(()) => Ok(Self { $field: $val }), Err(e) => Err(e) } } pub(super) const fn $field(self) -> $fty { self.$field } }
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
    use LeanKernelLevelError as E;
    match err { E::FuelExhausted | E::DepthExceeded | E::InvalidLevelId | E::LevelDagCycle | E::OffsetOverflow => kerr(E_KERNEL_DEPTH_EXCEEDED, format!("universe level error: {err:?}")), E::DeltaBaseHashMismatch | E::DeltaBaseCountMismatch | E::DeltaBaseNotSorted | E::DeltaShadowsBaseDecl | E::DeltaDuplicateDecl | E::DeltaDagCycle | E::DeltaInvalidRank => kerr(E_KERNEL_CYCLIC_DECL, "delta level overlay invariant violated") }
}
fn layered_slot<'a, T>(base: Option<&'a [T]>, delta: &'a [T], id: u32) -> &'a T {
    let bl = base.map_or(0, <[T]>::len);
    match check_checkpoint_and_expr_bounds(bl, delta.len(), id).and_then(|t| resolve_layered_expr_slot(id, bl, t.saturating_sub(bl))) { Ok(ArenaSlotLocation::Base(i)) => base.map_or_else(|| &delta[i], |b| &b[i]), Ok(ArenaSlotLocation::Delta(i)) => &delta[i], Err(_) => &delta[id as usize] }
}
fn check_arena_cap(bl: usize, dl: usize, max: usize, cap_msg: impl FnOnce() -> String, ovf: &str) -> Result<u32, NoStdKernelError> {
    check_arena_alloc_capacity(bl, dl, max).map_err(|e| match e { ArenaCoreError::ArenaCapacityExceeded => alloc_err(cap_msg()), ArenaCoreError::ArenaIdOverflow | ArenaCoreError::ExprIdOutOfBounds | ArenaCoreError::BVarIndexOverflow | ArenaCoreError::SubstLenOverflow | ArenaCoreError::BinderOffsetOverflow => alloc_err(ovf) })
}

struct FrozenLevelArena { nodes: Vec<LevelNode>, intern: BTreeMap<LevelNode, KLevelId> }
struct KLevelArena<'base> { base: Option<&'base FrozenLevelArena>, nodes: Vec<LevelNode>, intern: BTreeMap<LevelNode, KLevelId>, max_nodes: usize }
impl<'base> KLevelArena<'base> {
    fn new(max_nodes: usize) -> Self { let z = level_node_zero(); Self { base: None, nodes: vec![z], intern: BTreeMap::from([(z, KLevelId(0))]), max_nodes } }
    fn with_base(base: &'base FrozenLevelArena, max_nodes: usize) -> Self { Self { base: Some(base), nodes: Vec::with_capacity(32), intern: BTreeMap::new(), max_nodes } }
    fn freeze(self) -> FrozenLevelArena { FrozenLevelArena { nodes: self.nodes, intern: self.intern } }
    fn base_slice(&self) -> &[LevelNode] { self.base.map_or(&[], |b| b.nodes.as_slice()) }
    fn zero(&self) -> KLevelId { KLevelId(0) }
    fn get(&self, id: KLevelId) -> KLevel { node_to_klevel(*layered_slot(self.base.map(|b| b.nodes.as_slice()), &self.nodes, id.0)) }
    fn alloc(&mut self, lvl: KLevel) -> Result<KLevelId, NoStdKernelError> {
        let node = klevel_to_node(lvl);
        if let Some(&id) = self.base.and_then(|b| b.intern.get(&node)).or_else(|| self.intern.get(&node)) { return Ok(id); }
        let kid = KLevelId(check_arena_cap(self.base_slice().len(), self.nodes.len(), self.max_nodes, || "level arena capacity exceeded".into(), "level id overflow")?);
        self.nodes.push(node); self.intern.insert(node, kid); Ok(kid)
    }
    fn succ(&mut self, a: KLevelId) -> Result<KLevelId, NoStdKernelError> { self.alloc(KLevel::Succ(a)) }
    fn add_offset(&mut self, mut b: KLevelId, off: u32) -> Result<KLevelId, NoStdKernelError> { for _ in 0..off { b = self.succ(b)?; } Ok(b) }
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
    fn find_imax_param(&self, id: KLevelId, depth: usize) -> Option<u32> {
        if depth > 64 { return None; }
        let nd = depth.saturating_add(1);
        match self.get(id) { KLevel::Zero | KLevel::Param(_) => None, KLevel::Succ(a) => self.find_imax_param(a, nd), KLevel::Max(a, b) => self.find_imax_param(a, nd).or_else(|| self.find_imax_param(b, nd)), KLevel::IMax(a, b) => match self.get(b) { KLevel::Param(p) => Some(p), _ => self.find_imax_param(b, nd).or_else(|| self.find_imax_param(a, nd)) } }
    }
    fn is_leq(&mut self, a: KLevelId, b: KLevelId, bal: i64, depth: usize) -> Result<bool, NoStdKernelError> {
        req_k!(depth <= 96, E_KERNEL_DEPTH_EXCEEDED, "level cmp depth exceeded");
        if a == b && bal >= 0 { return Ok(true); }
        if let Some(p) = self.find_imax_param(a, 0).or_else(|| self.find_imax_param(b, 0)) {
            let (nd, z) = (depth.saturating_add(1), self.zero());
            let (a0, b0) = (self.inst_levels(a, &[p], &[z], 0)?, self.inst_levels(b, &[p], &[z], 0)?);
            if !self.is_leq(a0, b0, bal, nd)? { return Ok(false); }
            let pn = self.alloc(KLevel::Param(p))?; let sp = self.succ(pn)?;
            let (a1, b1) = (self.inst_levels(a, &[p], &[sp], 0)?, self.inst_levels(b, &[p], &[sp], 0)?);
            return self.is_leq(a1, b1, bal, nd);
        }
        verus_level_leq(self.base_slice(), &self.nodes, a.0, b.0, bal, 97usize.saturating_sub(depth) as u32).map_err(map_level_core_err)
    }
    fn is_eq(&mut self, a: KLevelId, b: KLevelId) -> Result<bool, NoStdKernelError> { Ok(a == b || (self.is_leq(a, b, 0, 0)? && self.is_leq(b, a, 0, 0)?)) }
    fn is_zero(&mut self, a: KLevelId) -> Result<bool, NoStdKernelError> { if self.find_imax_param(a, 0).is_none() { is_strict_prop_sort(self.base_slice(), &self.nodes, a.0, 97).map_err(map_level_core_err) } else { let z = self.zero(); self.is_eq(a, z) } }
    fn inst_levels(&mut self, id: KLevelId, params: &[u32], args: &[KLevelId], depth: usize) -> Result<KLevelId, NoStdKernelError> {
        check_univ_arity(params.len(), args.len(), "level inst")?;
        if params.is_empty() { return Ok(id); }
        req_k!(depth <= 128, E_KERNEL_DEPTH_EXCEEDED, "level inst depth exceeded");
        let nd = depth.saturating_add(1);
        match self.get(id) {
            KLevel::Zero => Ok(id),
            KLevel::Param(p) => Ok(params.iter().position(|&lp| lp == p).map_or(id, |i| args[i])),
            KLevel::Succ(a) => { let na = self.inst_levels(a, params, args, nd)?; self.succ(na) }
            lvl @ (KLevel::Max(a, b) | KLevel::IMax(a, b)) => { let (na, nb) = (self.inst_levels(a, params, args, nd)?, self.inst_levels(b, params, args, nd)?); if matches!(lvl, KLevel::Max(_, _)) { self.mk_max(na, nb) } else { self.mk_imax(na, nb) } }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] struct KExprId(u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] enum KLiteral { Nat(String), Str(String) }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KExpr { BVar(u32), FVar(u32), Sort(KLevelId), Const { name: u32, us: Vec<KLevelId> }, App(KExprId, KExprId), Lam { name: u32, ty: KExprId, body: KExprId }, ForallE { name: u32, ty: KExprId, body: KExprId }, LetE { name: u32, ty: KExprId, val: KExprId, body: KExprId }, Lit(KLiteral), Proj { type_name: u32, idx: u64, struct_expr: KExprId } }

#[inline] const fn splitmix64(mut x: u64) -> u64 { x = x.wrapping_add(0x9e37_79b9_7f4a_7c15); x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9); x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb); x ^ (x >> 31) }
#[inline] const fn mix_u64(s: u64, v: u64) -> u64 { splitmix64(s ^ splitmix64(v)) }
fn hash_str_lit(seed: u64, s: &str) -> u64 { splitmix64(s.as_bytes().iter().fold(mix_u64(seed, s.len() as u64), |h, &b| h.wrapping_mul(0x1000_0000_01b3) ^ u64::from(b))) }
fn hash_kexpr(e: &KExpr) -> u64 {
    match e {
        KExpr::BVar(i) => mix_u64(0x101, u64::from(*i)), KExpr::FVar(i) => mix_u64(0x202, u64::from(*i)), KExpr::Sort(l) => mix_u64(0x303, u64::from(l.0)),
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
    fn new(cap: usize) -> Self { Self { slots: vec![HASHCONS_EMPTY_SLOT; if cap == 0 { 0 } else { cap.max(HASHCONS_MIN_TABLE_CAP).checked_next_power_of_two().unwrap_or(HASHCONS_MIN_TABLE_CAP) }], max_probes: HASHCONS_MAX_PROBES } }
    fn find_empty_slot(slots: &[u32], max_probes: usize, hash: u64) -> Result<usize, NoStdKernelError> {
        let (len, mut slot) = (slots.len(), open_addr_initial_slot(hash, slots.len()).ok_or_else(|| alloc_err("empty hash table"))?);
        for _ in 0..max_probes.min(len) { if slots[slot] == HASHCONS_EMPTY_SLOT { return Ok(slot); } slot = open_addr_advance_slot(slot, len).ok_or_else(|| alloc_err("slot advance overflow"))?; }
        Err(alloc_err(format!("hash-cons probe cap exceeded ({max_probes})")))
    }
    fn lookup_with_hash(&self, nodes: &[KExprNode], base_len: usize, expr: &KExpr, hash: u64) -> Result<Option<KExprId>, NoStdKernelError> {
        let len = self.slots.len(); let Some(mut slot) = open_addr_initial_slot(hash, len) else { return Ok(None); };
        for _ in 0..self.max_probes.min(len) {
            let entry = self.slots[slot]; if entry == HASHCONS_EMPTY_SLOT { return Ok(None); }
            let li = entry as usize; req_k!(li < nodes.len(), E_KERNEL_ALLOC_EXCEEDED, "hash index OOB");
            if nodes[li].expr == *expr { let gid = base_len.checked_add(li).ok_or_else(|| alloc_err("global ID overflow"))?; req_k!(gid < (HASHCONS_EMPTY_SLOT as usize), E_KERNEL_ALLOC_EXCEEDED, "sentinel collision"); return Ok(Some(KExprId(gid as u32))); }
            slot = open_addr_advance_slot(slot, len).ok_or_else(|| alloc_err("slot advance overflow"))?;
        }
        Err(alloc_err(format!("hash-cons probe cap exceeded ({})", self.max_probes)))
    }
    fn reserve_slot(&mut self, nodes: &[KExprNode], hash: u64, max_nodes: usize) -> Result<usize, NoStdKernelError> {
        if open_addr_should_grow(nodes.len(), self.slots.len()) {
            let max_cap = max_nodes.saturating_mul(2).max(HASHCONS_MIN_TABLE_CAP).checked_next_power_of_two().ok_or_else(|| alloc_err("hash cap overflow"))?;
            let next_cap = if self.slots.is_empty() { HASHCONS_MIN_TABLE_CAP.min(max_cap) } else { self.slots.len().checked_mul(2).ok_or_else(|| alloc_err("hash growth overflow"))?.min(max_cap) };
            req_k!(next_cap > self.slots.len() && nodes.len() < next_cap, E_KERNEL_ALLOC_EXCEEDED, "hash table capacity reached");
            let mut ns = vec![HASHCONS_EMPTY_SLOT; next_cap];
            for (idx, n) in nodes.iter().enumerate() { req_k!(idx < (HASHCONS_EMPTY_SLOT as usize), E_KERNEL_ALLOC_EXCEEDED, "local index sentinel"); let s = Self::find_empty_slot(&ns, self.max_probes, hash_kexpr(&n.expr))?; ns[s] = idx as u32; }
            self.slots = ns;
        }
        Self::find_empty_slot(&self.slots, self.max_probes, hash)
    }
}

struct KExprNode { expr: KExpr, loose_bvar_range: u32, has_fvar: bool }
struct FrozenExprArena { nodes: Vec<KExprNode>, intern: KExprHashIndex }
struct KExprArena<'base> { base: Option<&'base FrozenExprArena>, nodes: Vec<KExprNode>, intern: KExprHashIndex, max_nodes: usize }
impl<'base> KExprArena<'base> {
    fn new(max_nodes: usize) -> Self { Self { base: None, nodes: Vec::with_capacity(256), intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP), max_nodes } }
    fn with_base(base: &'base FrozenExprArena, max_nodes: usize) -> Self { Self { base: Some(base), nodes: Vec::with_capacity(128), intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP), max_nodes } }
    fn freeze(self) -> FrozenExprArena { FrozenExprArena { nodes: self.nodes, intern: self.intern } }
    fn base_len(&self) -> usize { self.base.map_or(0, |b| b.nodes.len()) }
    fn delta_len(&self) -> usize { self.nodes.len() }
    fn len(&self) -> usize { let bl = self.base_len(); check_checkpoint_base_le_total(bl, self.nodes.len()).unwrap_or_else(|_| bl.saturating_add(self.nodes.len())) }
    fn node(&self, id: KExprId) -> &KExprNode { layered_slot(self.base.map(|b| b.nodes.as_slice()), &self.nodes, id.0) }
    fn meta(&self, id: KExprId) -> ExprMeta { let n = self.node(id); ExprMeta { loose_bvar_range: n.loose_bvar_range, has_fvar: n.has_fvar } }
    fn get(&self, id: KExprId) -> &KExpr { &self.node(id).expr }
    fn alloc(&mut self, expr: KExpr) -> Result<KExprId, NoStdKernelError> {
        let hash = hash_kexpr(&expr);
        if let Some(b) = self.base { if let Some(ex) = b.intern.lookup_with_hash(&b.nodes, 0, &expr, hash)? { return Ok(ex); } }
        let (bl, max) = (self.base_len(), self.max_nodes);
        if let Some(ex) = self.intern.lookup_with_hash(&self.nodes, bl, &expr, hash)? { return Ok(ex); }
        let id = check_arena_cap(bl, self.nodes.len(), max, || format!("expr arena exceeded {max}"), "expr id overflow")?;
        req_k!(id != HASHCONS_EMPTY_SLOT && self.nodes.len() < (HASHCONS_EMPTY_SLOT as usize), E_KERNEL_ALLOC_EXCEEDED, "expr sentinel collision");
        let z = ExprMeta { loose_bvar_range: 0, has_fvar: false };
        let (k, bv, c1, c2, c3) = match &expr {
            KExpr::BVar(i) => (ExprNodeKind::BVar, *i, z, z, z), KExpr::FVar(_) => (ExprNodeKind::FVar, 0, z, z, z),
            KExpr::Sort(_) => (ExprNodeKind::Sort, 0, z, z, z), KExpr::Const { name: _, us: _ } => (ExprNodeKind::Const, 0, z, z, z),
            KExpr::Lit(KLiteral::Nat(_)) => (ExprNodeKind::LitNat, 0, z, z, z), KExpr::Lit(KLiteral::Str(_)) => (ExprNodeKind::LitStr, 0, z, z, z),
            KExpr::App(f, a) => (ExprNodeKind::App, 0, self.meta(*f), self.meta(*a), z),
            KExpr::Lam { name: _, ty, body } => (ExprNodeKind::Lam, 0, self.meta(*ty), self.meta(*body), z),
            KExpr::ForallE { name: _, ty, body } => (ExprNodeKind::ForallE, 0, self.meta(*ty), self.meta(*body), z),
            KExpr::LetE { name: _, ty, val, body } => (ExprNodeKind::LetE, 0, self.meta(*ty), self.meta(*val), self.meta(*body)),
            KExpr::Proj { type_name: _, idx: _, struct_expr } => (ExprNodeKind::Proj, 0, self.meta(*struct_expr), z, z),
        };
        let ExprMeta { loose_bvar_range, has_fvar } = compute_expr_meta(k, bv, c1, c2, c3).map_err(|_| alloc_err("BVar meta overflow"))?;
        let slot = self.intern.reserve_slot(&self.nodes, hash, max)?;
        let li = self.nodes.len() as u32; self.nodes.push(KExprNode { expr, loose_bvar_range, has_fvar }); self.intern.slots[slot] = li; Ok(KExprId(id))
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
    let mut d: Vec<u8> = s.bytes().collect();
    for b in d.iter_mut().rev() { if *b > b'0' { *b -= 1; break; } *b = b'9'; }
    Some(match d.iter().position(|&b| b != b'0') { Some(i) => core::str::from_utf8(&d[i..]).ok()?.into(), None => "0".into() })
}
const DELTA_NAME_BIT: u32 = 1u32 << 31;
const DELTA_ID_BIT: u64 = 1u64 << 63;
fn split_delta_segs(s: &str) -> Vec<(u8, &str, u64)> { if s.is_empty() { Vec::new() } else { s.split('.').map(|seg| seg.strip_prefix('#').filter(|n| is_canonical_decimal_nat(n)).and_then(|n| n.parse::<u64>().ok()).map_or((1, seg, 0), |v| (2, "", v))).collect() } }

#[derive(Clone, Copy)] enum KernelNameView<'a> { FullDag(&'a ExportDag), DeltaOverlay { checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay } }
impl<'a> KernelNameView<'a> {
    fn display(&self, n: u32) -> String { match *self { Self::FullDag(d) => d.names().display(n), Self::DeltaOverlay { checkpoint: _, overlay } if (n & DELTA_NAME_BIT) != 0 => overlay.display_delta_name(n), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.names().display(n) } }
    fn matches_dotted_str(&self, n: u32, exp: &str) -> bool { match *self { Self::FullDag(d) => d.names().matches_dotted_str(n, exp), Self::DeltaOverlay { checkpoint: _, overlay } if (n & DELTA_NAME_BIT) != 0 => overlay.matches_delta_name(n, exp), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.names().matches_dotted_str(n, exp) } }
    fn lookup_dotted(&self, dotted: &str) -> Option<u32> { match *self { Self::FullDag(d) => d.names().lookup_dotted(dotted), Self::DeltaOverlay { checkpoint, overlay } => checkpoint.lookup_name_by_display(dotted).or_else(|| overlay.delta_name_by_display.get(dotted).copied()) } }
}

#[derive(Clone, Copy)] enum KernelEnvSource<'a> { FullDag(&'a ExportDag), DeltaOverlay { checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay } }
impl<'a> KernelEnvSource<'a> {
    fn names(&self) -> KernelNameView<'a> { match *self { Self::FullDag(d) => KernelNameView::FullDag(d), Self::DeltaOverlay { checkpoint, overlay } => KernelNameView::DeltaOverlay { checkpoint, overlay } } }
    fn get_level(&self, id: u64) -> Option<ExportLevel> { match *self { Self::FullDag(d) => d.get_level(id), Self::DeltaOverlay { checkpoint: _, overlay } if (id & DELTA_ID_BIT) != 0 => overlay.levels.get(usize::try_from(id & !DELTA_ID_BIT).ok()?).copied(), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.get_level(id) } }
    fn get_expr(&self, id: u64) -> Option<&'a ExportExpr> { match *self { Self::FullDag(d) => d.get_expr(id), Self::DeltaOverlay { checkpoint: _, overlay } if (id & DELTA_ID_BIT) != 0 => overlay.exprs.get(usize::try_from(id & !DELTA_ID_BIT).ok()?), Self::DeltaOverlay { checkpoint, overlay: _ } => checkpoint.base_dag.get_expr(id) } }
    fn get_decl(&self, n: u32) -> Option<&'a ExportDecl> { match *self { Self::FullDag(d) => d.get_decl(n), Self::DeltaOverlay { checkpoint, overlay } => overlay.decls.get(&n).or_else(|| checkpoint.verified_base_decl_ids.contains(&n).then(|| checkpoint.base_dag.get_decl(n)).flatten()) } }
    fn is_pinned_lean435_nested_decl(&self, n: u32) -> bool { match *self { Self::FullDag(d) => d.is_pinned_lean435_nested_decl(n), Self::DeltaOverlay { checkpoint, overlay } => !overlay.decls.contains_key(&n) && checkpoint.verified_base_decl_ids.contains(&n) && checkpoint.base_dag.is_pinned_lean435_nested_decl(n) } }
    fn inductive_siblings(&self, n: u32) -> Option<&'a [u32]> { match *self { Self::FullDag(d) => d.inductive_siblings(n), Self::DeltaOverlay { checkpoint, overlay } => overlay.inductive_siblings.get(&n).map(Vec::as_slice).or_else(|| checkpoint.verified_base_decl_ids.contains(&n).then(|| checkpoint.base_dag.inductive_siblings(n)).flatten()) } }
    fn hash_name_into(&self, n: u32, h: &mut blake3::Hasher) {
        match *self {
            Self::FullDag(d) => d.names().hash_into(n, h),
            Self::DeltaOverlay { checkpoint, overlay: _ } if (n & DELTA_NAME_BIT) == 0 => checkpoint.base_dag.names().hash_into(n, h),
            Self::DeltaOverlay { checkpoint: _, overlay } => { let disp = overlay.display_delta_name(n); let segs = split_delta_segs(&disp); h.update(&(segs.len() as u64).to_le_bytes()); for (k, s, v) in segs { if k == 2 { h.update(&[2]); h.update(&v.to_le_bytes()); } else { h.update(&[1]); h.update(&(s.len() as u64).to_le_bytes()); h.update(s.as_bytes()); } } }
        }
    }
    fn cmp_names(&self, a: u32, b: u32) -> core::cmp::Ordering {
        if a == b { return core::cmp::Ordering::Equal; }
        match *self {
            Self::FullDag(d) => d.names().cmp_names(a, b),
            Self::DeltaOverlay { checkpoint, overlay: _ } if ((a | b) & DELTA_NAME_BIT) == 0 => checkpoint.base_dag.names().cmp_names(a, b),
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => {
                let (da, db) = (self.names().display(a), self.names().display(b));
                let (sa, sb) = (split_delta_segs(&da), split_delta_segs(&db));
                for (xa, xb) in sa.iter().zip(sb.iter()) { let o = match (xa.0, xb.0) { (1, 1) => xa.1.cmp(xb.1), (2, 2) => xa.2.cmp(&xb.2), (1, 2) => core::cmp::Ordering::Less, (2, 1) => core::cmp::Ordering::Greater, _ => core::cmp::Ordering::Equal }; if o != core::cmp::Ordering::Equal { return o; } }
                sa.len().cmp(&sb.len())
            }
        }
    }
    fn compute_level_merkle_digest(&self, id: u64, memo: &mut BTreeMap<u64, [u8; 32]>, depth: usize) -> Result<[u8; 32], NoStdKernelError> {
        req_k!(depth <= MAX_NOSTD_EXPR_DEPTH, E_KERNEL_DEPTH_EXCEEDED, "level digest depth");
        if let Some(&d) = memo.get(&id) { return Ok(d); }
        let (lvl, nd) = (self.get_level(id).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("dangling level 0x{id:x}")))?, depth + 1);
        let d = match lvl {
            ExportLevel::Zero => hash_tagged_digests(b"noble-pcc-optb-level/v1\0zero", &[]),
            ExportLevel::Succ(a) => hash_tagged_digests(b"noble-pcc-optb-level/v1\0succ:", &[&self.compute_level_merkle_digest(a, memo, nd)?]),
            ExportLevel::Max(a, b) => hash_tagged_digests(b"noble-pcc-optb-level/v1\0max:", &[&self.compute_level_merkle_digest(a, memo, nd)?, &self.compute_level_merkle_digest(b, memo, nd)?]),
            ExportLevel::IMax(a, b) => hash_tagged_digests(b"noble-pcc-optb-level/v1\0imax:", &[&self.compute_level_merkle_digest(a, memo, nd)?, &self.compute_level_merkle_digest(b, memo, nd)?]),
            ExportLevel::Param(nm) => { let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-level/v1\0param:"); self.hash_name_into(nm, &mut h); *h.finalize().as_bytes() }
        };
        memo.insert(id, d); Ok(d)
    }
    fn compute_expr_merkle_digest(&self, id: u64, lm: &mut BTreeMap<u64, [u8; 32]>, em: &mut BTreeMap<u64, [u8; 32]>, depth: usize) -> Result<[u8; 32], NoStdKernelError> {
        req_k!(depth <= MAX_NOSTD_EXPR_DEPTH, E_KERNEL_DEPTH_EXCEEDED, "expr digest depth");
        match *self {
            Self::FullDag(d) => return d.expr_merkle_digest(id).map_err(|e| kerr(e.code, e.message)),
            Self::DeltaOverlay { checkpoint, overlay: _ } if (id & DELTA_ID_BIT) == 0 => return checkpoint.base_dag.expr_merkle_digest(id).map_err(|e| kerr(e.code, e.message)),
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => {}
        }
        if let Some(&d) = em.get(&id) { return Ok(d); }
        let (expr, nd) = (self.get_expr(id).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("dangling expr 0x{id:x}")))?, depth + 1);
        let d = match expr {
            ExportExpr::MData { inner } => self.compute_expr_merkle_digest(*inner, lm, em, nd)?,
            ExportExpr::BVar(v) => hash_tagged_digests(b"noble-pcc-optb-expr/v2\0bvar:", &[&v.to_le_bytes()]),
            ExportExpr::Sort(lid) => hash_tagged_digests(b"noble-pcc-optb-expr/v2\0sort:", &[&self.compute_level_merkle_digest(*lid, lm, 0)?]),
            ExportExpr::Const { name, us } => { let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-expr/v2\0const:"); self.hash_name_into(*name, &mut h); h.update(&(us.len() as u64).to_le_bytes()); for &u in us { h.update(&self.compute_level_merkle_digest(u, lm, 0)?); } *h.finalize().as_bytes() }
            ExportExpr::App { fn_expr: a, arg_expr: b } | ExportExpr::Lam { binder_name: _, binder_info: _, ty: a, body: b } | ExportExpr::ForallE { binder_name: _, binder_info: _, ty: a, body: b } => hash_tagged_digests(match expr { ExportExpr::App { fn_expr: _, arg_expr: _ } => b"noble-pcc-optb-expr/v2\0app:", ExportExpr::Lam { binder_name: _, binder_info: _, ty: _, body: _ } => b"noble-pcc-optb-expr/v2\0lam:", _ => b"noble-pcc-optb-expr/v2\0forall:" }, &[&self.compute_expr_merkle_digest(*a, lm, em, nd)?, &self.compute_expr_merkle_digest(*b, lm, em, nd)?]),
            ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => hash_tagged_digests(b"noble-pcc-optb-expr/v2\0let:", &[&self.compute_expr_merkle_digest(*ty, lm, em, nd)?, &self.compute_expr_merkle_digest(*val, lm, em, nd)?, &self.compute_expr_merkle_digest(*body, lm, em, nd)?]),
            ExportExpr::Proj { type_name, idx, struct_expr } => { let sh = self.compute_expr_merkle_digest(*struct_expr, lm, em, nd)?; let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-expr/v2\0proj:"); self.hash_name_into(*type_name, &mut h); h.update(&idx.to_le_bytes()); h.update(&sh); *h.finalize().as_bytes() }
            ExportExpr::Lit(ExportLit::NatVal(s)) | ExportExpr::Lit(ExportLit::StrVal(s)) => hash_tagged_digests(if matches!(expr, ExportExpr::Lit(ExportLit::NatVal(_))) { b"noble-pcc-optb-expr/v2\0nat:" } else { b"noble-pcc-optb-expr/v2\0str:" }, &[&(s.len() as u64).to_le_bytes(), s.as_bytes()]),
        };
        em.insert(id, d); Ok(d)
    }
    fn collect_expr_const_deps(&self, root_id: u64, deps: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> { collect_expr_deps_in_env(self, root_id, false, deps).map_err(|e| kerr(E_KERNEL_UNKNOWN_CONST, e.message)) }
    fn compute_transitive_decl_digest_inner(&self, name: u32, vis: &mut BTreeSet<u32>, dm: &mut BTreeMap<u32, [u8; 32]>, lm: &mut BTreeMap<u64, [u8; 32]>, em: &mut BTreeMap<u64, [u8; 32]>, depth: usize) -> Result<([u8; 32], bool), NoStdKernelError> {
        req_k!(depth <= MAX_NOSTD_EXPR_DEPTH, E_KERNEL_DEPTH_EXCEEDED, "decl digest depth");
        if vis.contains(&name) { let mut c = blake3::Hasher::new(); c.update(b"noble-pcc-optb-cycle/v1\0"); self.hash_name_into(name, &mut c); return Ok((*c.finalize().as_bytes(), true)); }
        if let Some(&c) = dm.get(&name) { return Ok((c, false)); }
        let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *self.get_decl(name).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("decl `{}` absent", self.names().display(name))))?;
        vis.insert(name);
        let (mut h, mut deps) = (blake3::Hasher::new(), BTreeSet::new());
        let dep_err = |e: OptionBNoStdError| kerr(E_KERNEL_UNKNOWN_CONST, e.message);
        h.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes()); h.update(&[0]); h.update(kind.as_str().as_bytes()); h.update(&[0]);
        self.hash_name_into(name, &mut h); h.update(&(level_params.len() as u64).to_le_bytes()); for &lp in level_params { self.hash_name_into(lp, &mut h); }
        h.update(&self.compute_expr_merkle_digest(type_expr, lm, em, 0)?); collect_expr_deps_in_env(self, type_expr, false, &mut deps).map_err(dep_err)?;
        match value_expr { Some(v) => { h.update(&[1]); h.update(&self.compute_expr_merkle_digest(v, lm, em, 0)?); collect_expr_deps_in_env(self, v, false, &mut deps).map_err(dep_err)?; } None => { h.update(&[0]); } }
        if let Some(sibs) = self.inductive_siblings(name) {
            for &sib in sibs.iter().filter(|&&s| s != name) {
                if let Some(ExportDecl { name: _, kind: sk, level_params: ref slps, type_expr: sty, value_expr: _, detail: _ }) = self.get_decl(sib) {
                    h.update(b"ind-sib:"); h.update(sk.as_str().as_bytes()); h.update(&[0]); self.hash_name_into(sib, &mut h); h.update(&(slps.len() as u64).to_le_bytes());
                    for &lp in slps { self.hash_name_into(lp, &mut h); } h.update(&self.compute_expr_merkle_digest(*sty, lm, em, 0)?); collect_expr_deps_in_env(self, *sty, false, &mut deps).map_err(dep_err)?;
                }
            }
            for &sib in sibs { deps.remove(&sib); }
        }
        let mut ord: Vec<u32> = deps.into_iter().collect(); ord.sort_by(|&a, &b| self.cmp_names(a, b));
        let mut cyc = false; h.update(&(ord.len() as u64).to_le_bytes());
        for dep in ord {
            if self.get_decl(dep).is_some() { let (dd, dc) = self.compute_transitive_decl_digest_inner(dep, vis, dm, lm, em, depth + 1)?; cyc |= dc; h.update(b"dep:"); self.hash_name_into(dep, &mut h); h.update(&dd); }
            else { h.update(b"ext:"); self.hash_name_into(dep, &mut h); }
        }
        vis.remove(&name); let d = *h.finalize().as_bytes(); if !cyc { dm.insert(name, d); } Ok((d, cyc))
    }
    fn compute_transitive_decl_digest_by_id(&self, id: u32) -> Result<[u8; 32], NoStdKernelError> {
        match *self {
            Self::FullDag(d) => d.compute_transitive_decl_digest(&d.names().display(id)).map_err(|e| kerr(e.code, e.message)),
            Self::DeltaOverlay { checkpoint, overlay } if !overlay.decls.contains_key(&id) && checkpoint.verified_base_decl_ids.contains(&id) => checkpoint.base_dag.compute_transitive_decl_digest(&checkpoint.base_dag.names().display(id)).map_err(|e| kerr(e.code, e.message)),
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => Ok(self.compute_transitive_decl_digest_inner(id, &mut BTreeSet::new(), &mut BTreeMap::new(), &mut BTreeMap::new(), &mut BTreeMap::new(), 0)?.0),
        }
    }
    fn compute_transitive_decl_digest(&self, name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let id = self.names().lookup_dotted(name).ok_or_else(|| OptionBNoStdError::new(crate::option_b_dag::E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("decl `{name}` absent")))?;
        self.compute_transitive_decl_digest_by_id(id).map_err(|e| OptionBNoStdError::new(e.code, e.message))
    }
}
impl AstEnvView for KernelEnvSource<'_> {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> { self.get_level(id) }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> { self.get_expr(id) }
    fn name_matches_dotted(&self, n: u32, e: &str) -> bool { self.names().matches_dotted_str(n, e) }
    fn lookup_dotted_view(&self, d: &str) -> Option<u32> { self.names().lookup_dotted(d) }
}
struct DeltaEnvOverlay { delta_names: Vec<String>, delta_name_by_display: BTreeMap<String, u32>, levels: Vec<ExportLevel>, exprs: Vec<ExportExpr>, decls: BTreeMap<u32, ExportDecl>, decl_order: Vec<u32>, inductive_siblings: BTreeMap<u32, Vec<u32>> }
impl DeltaEnvOverlay {
    fn display_delta_name(&self, id: u32) -> String { self.delta_names.get((id & !DELTA_NAME_BIT) as usize).cloned().unwrap_or_default() }
    fn matches_delta_name(&self, id: u32, exp: &str) -> bool { self.delta_names.get((id & !DELTA_NAME_BIT) as usize).is_some_and(|s| s == exp) }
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
fn lookup_export_cache<V: Copy>(base: Option<&BTreeMap<u64, V>>, delta: &BTreeMap<u64, V>, id: u64) -> Option<V> { ((id & DELTA_ID_BIT) == 0).then(|| base.and_then(|m| m.get(&id).copied())).flatten().or_else(|| delta.get(&id).copied()) }

impl<'a, O: UnfoldObserver> KernelChecker<'a, O> {
    fn from_parts(env: KernelEnvSource<'a>, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O, cp: Option<&'a BaseEnvCheckpoint>, ov_len: usize) -> Self {
        let (names, ub, mut nat_op_pin_ok) = (env.names(), eval_mode.uses_memos_and_fastpaths(), [None; 8]);
        let (base_env_epoch, env_epoch) = match cp {
            Some(c) => { for (i, &v) in c.nat_op_pin_ok.iter().enumerate() { if v { nat_op_pin_ok[i] = Some(true); } } let b = c.closure_blake3; let be = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]); (be, be ^ (ov_len as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1) }
            None => (0, 1),
        };
        Self {
            dag: env, limits, eval_mode, observer, steps: 0,
            levels: cp.map_or_else(|| KLevelArena::new(limits.max_expr_nodes), |c| KLevelArena::with_base(&c.levels, limits.max_expr_nodes)),
            exprs: cp.map_or_else(|| KExprArena::new(limits.max_expr_nodes), |c| KExprArena::with_base(&c.exprs, limits.max_expr_nodes)),
            base_export_level_map: cp.map(|c| &c.export_level_map), base_export_expr_map: cp.map(|c| &c.export_expr_map),
            export_level_map: BTreeMap::new(), export_expr_map: BTreeMap::new(), lctx: Vec::with_capacity(64), next_fvar: 1,
            base_checked_type_cache: cp.filter(|_| ub).map(|c| &c.checked_type_cache), base_inferred_type_cache: cp.filter(|_| ub).map(|c| &c.inferred_type_cache), base_closed_whnf_cache: cp.filter(|_| ub).map(|c| &c.closed_whnf_cache),
            checked_type_cache: BTreeMap::new(), inferred_type_cache: BTreeMap::new(), closed_whnf_cache: BTreeMap::new(),
            decl_checked_type_cache: BTreeMap::new(), decl_inferred_type_cache: BTreeMap::new(), decl_whnf_cache: BTreeMap::new(), decl_def_eq_true_cache: BTreeSet::new(),
            nm_nat: names.lookup_dotted("Nat"), nm_nat_zero: names.lookup_dotted("Nat.zero"), nm_nat_succ: names.lookup_dotted("Nat.succ"),
            nm_string: names.lookup_dotted("String"), nm_bool_true: names.lookup_dotted("Bool.true"), nm_bool_false: names.lookup_dotted("Bool.false"),
            nat_pin_ok: cp.and_then(|c| c.nat_pin_ok.then_some(true)), string_pin_ok: cp.and_then(|c| c.string_pin_ok.then_some(true)), nat_op_pin_ok, env_epoch, base_env_epoch,
        }
    }
    fn new_with_delta_mode_and_observer(cp: &'a BaseEnvCheckpoint, ov: &'a DeltaEnvOverlay, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O) -> Self { Self::from_parts(KernelEnvSource::DeltaOverlay { checkpoint: cp, overlay: ov }, limits, eval_mode, observer, Some(cp), ov.decls.len()) }
    fn get_ind_opt(&self, n: u32) -> Option<IndDetailRef<'a>> { let d = self.dag.get_decl(n)?; match d.detail { ExportDeclDetail::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested } => Some(IndDetailRef { decl: d, num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested }), _ => None } }
    fn get_ctor_opt(&self, n: u32) -> Option<CtorDetailRef<'a>> { let d = self.dag.get_decl(n)?; match d.detail { ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => Some(CtorDetailRef { decl: d, induct, cidx, num_params, num_fields }), _ => None } }
    fn require_ind(&self, n: u32, code: &'static str, msg: &str) -> Result<IndDetailRef<'a>, NoStdKernelError> { self.get_ind_opt(n).ok_or_else(|| kerr(code, msg)) }
    fn require_ctor(&self, n: u32, code: &'static str, msg: &str) -> Result<CtorDetailRef<'a>, NoStdKernelError> { self.get_ctor_opt(n).ok_or_else(|| kerr(code, msg)) }

    #[inline] fn lookup_closed_memo(&self, e: KExprId, kind: MemoCacheKind) -> Option<KExprId> {
        if !self.eval_mode.uses_memos_and_fastpaths() { return None; }
        let ExprMeta { loose_bvar_range: lbr, has_fvar: fv } = self.exprs.meta(e);
        if !is_expr_closed_for_memo(lbr, fv) { return None; }
        let q = ClosedTermCacheKey { env_epoch: self.env_epoch, univ_context_hash: 0, expr_id: e.0, kind };
        let (loc, base) = match kind { MemoCacheKind::ClosedWhnf => (&self.closed_whnf_cache, self.base_closed_whnf_cache), MemoCacheKind::CheckedType => (&self.checked_type_cache, self.base_checked_type_cache), MemoCacheKind::InferredType => (&self.inferred_type_cache, self.base_inferred_type_cache) };
        for (m, ep, ab) in [(Some(loc), self.env_epoch, false), (base, self.base_env_epoch, true)] {
            if let Some(&c) = m.and_then(|map| map.get(&e)) { if decide_memo_lookup(ClosedTermCacheKey { env_epoch: ep, univ_context_hash: 0, expr_id: e.0, kind }, q, lbr, fv, ab, self.base_env_epoch) { return Some(c); } }
        }
        None
    }
    #[inline] fn budget_state(&self) -> DriverBudgetState { DriverBudgetState { steps: self.steps, max_steps: self.limits.max_steps, max_depth: self.limits.max_depth } }
    #[inline] fn axiom_denial_code(&self) -> &'static str { match self.dag { KernelEnvSource::FullDag(_) => E_KERNEL_FORBIDDEN_AXIOM, KernelEnvSource::DeltaOverlay { checkpoint: _, overlay: _ } => E_DELTA_FORBIDDEN_AXIOM } }
    #[inline] fn is_delta_decl_id(&self, n: u32) -> bool { match self.dag { KernelEnvSource::FullDag(_) => false, KernelEnvSource::DeltaOverlay { checkpoint: _, overlay } => overlay.decls.contains_key(&n) } }
    #[inline] fn map_driver_step_err(&self, err: DriverCoreError) -> NoStdKernelError { map_driver_core_err(err, &self.limits, self.axiom_denial_code(), false) }
    #[inline] fn consume_step(&mut self) -> Result<(), NoStdKernelError> { self.steps = consume_fuel(self.steps, self.limits.max_steps).map_err(|_| kerr(E_KERNEL_FUEL_EXHAUSTED, format!("fuel exhausted ({})", self.limits.max_steps)))?; Ok(()) }
    #[inline] fn check_depth(&self, depth: usize) -> Result<(), NoStdKernelError> { check_depth_bound(depth, self.limits.max_depth).map_err(|_| kerr(E_KERNEL_DEPTH_EXCEEDED, format!("depth exceeded ({})", self.limits.max_depth))) }
    #[inline] fn check_budget(&mut self, depth: usize) -> Result<(), NoStdKernelError> { self.steps = check_driver_depth_and_step(self.budget_state(), depth).map_err(|e| self.map_driver_step_err(e))?.steps; Ok(()) }

    fn is_pinned_builtin(&mut self, is_str: bool) -> bool {
        if let Some(c) = if is_str { self.string_pin_ok } else { self.nat_pin_ok } { return c; }
        let (nm, ctors, rec, dot, vf): (Option<u32>, usize, bool, &str, fn(bool, &[u8; 32]) -> bool) = if is_str { (self.nm_string, 1, false, "String", verify_pinned_string_digest) } else { (self.nm_nat, 2, true, "Nat", verify_pinned_nat_digest) };
        let sok = nm.and_then(|id| self.get_ind_opt(id)).is_some_and(|i| i.decl.level_params.is_empty() && i.num_params == 0 && i.num_indices == 0 && !i.is_reflexive && i.num_nested == 0 && i.ctors.len() == ctors && i.is_rec == rec);
        let ok = self.dag.compute_transitive_decl_digest(dot).is_ok_and(|d| vf(sok, &d));
        if is_str { self.string_pin_ok = Some(ok); } else { self.nat_pin_ok = Some(ok); } ok
    }
    fn is_pinned_lean435_nat_op(&mut self, op: NatBuiltinOp) -> bool {
        if !self.is_pinned_builtin(false) { return false; }
        let slot = op as usize; if let Some(c) = self.nat_op_pin_ok[slot] { return c; }
        let ok = self.dag.compute_transitive_decl_digest(op.meta().0).is_ok_and(|d| verify_pinned_nat_op_digest(op as u8, true, &d));
        self.nat_op_pin_ok[slot] = Some(ok); ok
    }

    fn import_level(&mut self, eid: u64, allowed: Option<&BTreeSet<u32>>, depth: usize) -> Result<KLevelId, NoStdKernelError> {
        self.check_depth(depth)?; self.consume_step()?;
        if allowed.is_none() { if let Some(k) = lookup_export_cache(self.base_export_level_map, &self.export_level_map, eid) { return Ok(k); } }
        let (raw, nd) = (self.dag.get_level(eid).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("dangling level {eid}")))?, depth + 1);
        let kid = match raw {
            ExportLevel::Zero => self.levels.zero(),
            ExportLevel::Succ(a) => { let ka = self.import_level(a, allowed, nd)?; self.levels.succ(ka)? }
            ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => { let (ka, kb) = (self.import_level(a, allowed, nd)?, self.import_level(b, allowed, nd)?); if matches!(raw, ExportLevel::Max(_, _)) { self.levels.mk_max(ka, kb)? } else { self.levels.mk_imax(ka, kb)? } }
            ExportLevel::Param(nm) => { req_k!(!allowed.is_some_and(|a| !a.contains(&nm)), E_KERNEL_UNBOUND_LEVEL_PARAM, format!("unbound level param `{}`", self.dag.names().display(nm))); self.levels.alloc(KLevel::Param(nm))? }
        };
        if allowed.is_none() { self.export_level_map.insert(eid, kid); } Ok(kid)
    }
    fn validate_expr_level_params(&mut self, root_id: u64, allowed: &BTreeSet<u32>) -> Result<(), NoStdKernelError> {
        let (mut stack, mut vis) = (vec![root_id], BTreeSet::new());
        while let Some(id) = stack.pop() {
            if !vis.insert(id) { continue; } self.consume_step()?;
            let expr = self.dag.get_expr(id).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("dangling expr {id}")))?;
            match expr { ExportExpr::Sort(l) => { let _ = self.import_level(*l, Some(allowed), 0)?; } ExportExpr::Const { name: _, us } => us.iter().try_for_each(|&u| self.import_level(u, Some(allowed), 0).map(|_| ()))?, ExportExpr::Lit(ExportLit::NatVal(s)) if !is_canonical_decimal_nat(s) => return kfail(E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")), _ => push_export_expr_children(expr, &mut stack) }
        } Ok(())
    }
    fn import_expr(&mut self, eid: u64, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?; self.consume_step()?;
        if let Some(k) = lookup_export_cache(self.base_export_expr_map, &self.export_expr_map, eid) { return Ok(k); }
        let (expr, nd) = (self.dag.get_expr(eid).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("dangling expr {eid}")))?, depth + 1);
        let kid = match expr {
            ExportExpr::MData { inner } => self.import_expr(*inner, nd)?,
            ExportExpr::BVar(i) => self.exprs.alloc(KExpr::BVar(u32::try_from(*i).map_err(|_| kerr(E_KERNEL_UNBOUND_BVAR, "BVar > u32"))?))?,
            ExportExpr::Sort(l) => { let kl = self.import_level(*l, None, nd)?; self.exprs.alloc(KExpr::Sort(kl))? }
            ExportExpr::Const { name, us } => { let kus = us.iter().map(|&u| self.import_level(u, None, nd)).collect::<Result<Vec<_>, _>>()?; self.exprs.alloc(KExpr::Const { name: *name, us: kus })? }
            ExportExpr::App { fn_expr, arg_expr } => { let (kf, ka) = (self.import_expr(*fn_expr, nd)?, self.import_expr(*arg_expr, nd)?); self.exprs.alloc(KExpr::App(kf, ka))? }
            ExportExpr::Lam { binder_name, binder_info: _, ty, body } | ExportExpr::ForallE { binder_name, binder_info: _, ty, body } => { let (kt, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*body, nd)?); self.exprs.alloc_binder(matches!(expr, ExportExpr::Lam { binder_name: _, binder_info: _, ty: _, body: _ }), *binder_name, kt, kb)? }
            ExportExpr::LetE { decl_name, ty, val, body, nondep: _ } => { let (kt, kv, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*val, nd)?, self.import_expr(*body, nd)?); self.exprs.alloc(KExpr::LetE { name: *decl_name, ty: kt, val: kv, body: kb })? }
            ExportExpr::Lit(ExportLit::NatVal(s)) => { req_k!(is_canonical_decimal_nat(s), E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")); self.exprs.alloc(KExpr::Lit(KLiteral::Nat(s.clone())))? }
            ExportExpr::Lit(ExportLit::StrVal(s)) => self.exprs.alloc(KExpr::Lit(KLiteral::Str(s.clone())))?,
            ExportExpr::Proj { type_name, idx, struct_expr } => { let ks = self.import_expr(*struct_expr, nd)?; self.exprs.alloc(KExpr::Proj { type_name: *type_name, idx: *idx, struct_expr: ks })? }
        };
        self.export_expr_map.insert(eid, kid); Ok(kid)
    }

    fn instantiate1(&mut self, e: KExprId, val: KExprId) -> Result<KExprId, NoStdKernelError> { self.rewrite_offset_memo(e, OffsetRewrite::Instantiate(&[val]), 0, 0, &mut BTreeMap::new()) }
    fn rebuild_children(&mut self, orig: KExprId, kexpr: KExpr, mut f: impl FnMut(&mut Self, KExprId, bool) -> Result<KExprId, NoStdKernelError>) -> Result<KExprId, NoStdKernelError> {
        match kexpr {
            KExpr::App(a, b) => { let (na, nb) = (f(self, a, false)?, f(self, b, false)?); if na == a && nb == b { Ok(orig) } else { self.exprs.alloc(KExpr::App(na, nb)) } }
            KExpr::Lam { name, ty, body } => { let (nt, nb) = (f(self, ty, false)?, f(self, body, true)?); if nt == ty && nb == body { Ok(orig) } else { self.exprs.alloc(KExpr::Lam { name, ty: nt, body: nb }) } }
            KExpr::ForallE { name, ty, body } => { let (nt, nb) = (f(self, ty, false)?, f(self, body, true)?); if nt == ty && nb == body { Ok(orig) } else { self.exprs.alloc(KExpr::ForallE { name, ty: nt, body: nb }) } }
            KExpr::LetE { name, ty, val, body } => { let (nt, nv, nb) = (f(self, ty, false)?, f(self, val, false)?, f(self, body, true)?); if (nt, nv, nb) == (ty, val, body) { Ok(orig) } else { self.exprs.alloc(KExpr::LetE { name, ty: nt, val: nv, body: nb }) } }
            KExpr::Proj { type_name, idx, struct_expr } => { let ns = f(self, struct_expr, false)?; if ns == struct_expr { Ok(orig) } else { self.exprs.alloc(KExpr::Proj { type_name, idx, struct_expr: ns }) } }
            KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => Ok(orig),
        }
    }
    fn rewrite_offset_memo(&mut self, e: KExprId, mode: OffsetRewrite<'_>, offset: u32, depth: usize, memo: &mut BTreeMap<(KExprId, u32), KExprId>) -> Result<KExprId, NoStdKernelError> {
        let ExprMeta { loose_bvar_range: lbr, has_fvar: fv } = self.exprs.meta(e);
        if self.eval_mode.uses_memos_and_fastpaths() {
            if match mode { OffsetRewrite::Instantiate(s) => can_skip_instantiate(lbr, offset, s.len()), OffsetRewrite::AbstractFVar(_) => can_skip_abstract_fvar(fv, lbr, offset) } { return Ok(e); }
            if let Some(&c) = memo.get(&(e, offset)) { return Ok(c); }
        } else if matches!(mode, OffsetRewrite::Instantiate(s) if s.is_empty()) { return Ok(e); }
        self.check_budget(depth)?; let nd = depth + 1;
        let res = match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => match mode {
                OffsetRewrite::Instantiate(s) => match classify_instantiate_rev_bvar(idx, offset, s.len()).map_err(|_| alloc_err("BVar subst overflow"))? {
                    SubstBVarAction::KeepBound => { check_bvar_within_depth(idx, offset).map_err(|_| kerr(E_KERNEL_UNBOUND_BVAR, format!("BVar({idx}) > {offset}")))?; e }
                    SubstBVarAction::ReplaceWithSubst { subst_pos } => s[subst_pos],
                    SubstBVarAction::ShiftDown { new_idx } => self.exprs.alloc(KExpr::BVar(new_idx))?,
                },
                OffsetRewrite::AbstractFVar(_) => { let sh = shift_bvar_up_for_abstract(idx, offset).map_err(|_| alloc_err("BVar shift overflow"))?; if sh == idx { e } else { self.exprs.alloc(KExpr::BVar(sh))? } }
            },
            KExpr::FVar(id) => match mode { OffsetRewrite::AbstractFVar(fid) if id == fid => self.exprs.alloc(KExpr::BVar(offset))?, _ => e },
            other => self.rebuild_children(e, other, |c, child, bump| {
                let off = if bump { checked_next_binder_offset(offset).map_err(|_| kerr(E_KERNEL_DEPTH_EXCEEDED, "binder offset overflow"))? } else { offset };
                c.rewrite_offset_memo(child, mode, off, nd, memo)
            })?,
        };
        if self.eval_mode.uses_memos_and_fastpaths() && memo.len() < 65_536 { memo.insert((e, offset), res); }
        Ok(res)
    }
    fn inst_expr_levels(&mut self, e: KExprId, params: &[u32], args: &[KLevelId], depth: usize) -> Result<KExprId, NoStdKernelError> {
        check_univ_arity(params.len(), args.len(), "expr univ inst")?;
        if params.is_empty() { return Ok(e); }
        self.check_depth(depth)?; self.consume_step()?; let nd = depth + 1;
        match self.exprs.get(e).clone() {
            KExpr::Sort(l) => { let nl = self.levels.inst_levels(l, params, args, 0)?; if nl == l { Ok(e) } else { self.exprs.alloc(KExpr::Sort(nl)) } }
            KExpr::Const { name, us } => { let (mut ch, mut nus) = (false, Vec::with_capacity(us.len())); for u in us { let nu = self.levels.inst_levels(u, params, args, 0)?; ch |= nu != u; nus.push(nu); } if !ch { Ok(e) } else { self.exprs.alloc(KExpr::Const { name, us: nus }) } }
            other => self.rebuild_children(e, other, |c, child, _| c.inst_expr_levels(child, params, args, nd)),
        }
    }
    fn alloc_const0(&mut self, name: u32) -> Result<KExprId, NoStdKernelError> { self.exprs.alloc(KExpr::Const { name, us: Vec::new() }) }
    fn push_local(&mut self, ty: KExprId, val: Option<KExprId>) -> Result<(u32, KExprId), NoStdKernelError> {
        let id = self.next_fvar; self.next_fvar = self.next_fvar.checked_add(1).ok_or_else(|| alloc_err("FVar overflow"))?;
        self.lctx.push(LocalDecl { id, ty, val }); Ok((id, self.exprs.alloc(KExpr::FVar(id))?))
    }

    fn eval_nat_u128(&mut self, e: KExprId, depth: usize) -> Result<Option<u128>, NoStdKernelError> {
        let w = self.whnf(e, depth + 1)?;
        match self.exprs.get(w).clone() {
            KExpr::Lit(KLiteral::Nat(s)) => Ok(is_canonical_decimal_nat(&s).then(|| s.parse::<u128>().ok()).flatten()),
            KExpr::Const { name, us } if us.is_empty() && Some(name) == self.nm_nat_zero => Ok(Some(0)),
            KExpr::App(f, a) if matches!(self.exprs.get(f), KExpr::Const { name, us } if us.is_empty() && Some(*name) == self.nm_nat_succ) => Ok(self.eval_nat_u128(a, depth + 1)?.and_then(|n| n.checked_add(1))),
            _ => Ok(None),
        }
    }
    fn try_reduce_nat_builtin(&mut self, name: u32, args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        if args.len() != 2 { return Ok(None); }
        let Some(op) = NatBuiltinOp::ALL.into_iter().find(|op| self.dag.names().matches_dotted_str(name, op.meta().0)) else { return Ok(None); };
        if !self.is_pinned_lean435_nat_op(op) { return Ok(None); }
        let (Some(a), Some(b)) = (self.eval_nat_u128(args[0], depth + 1)?, self.eval_nat_u128(args[1], depth + 1)?) else { return Ok(None); };
        match eval_pinned_nat_builtin(op.meta().1, true, a, b) {
            NatBuiltinOutcome::BoolVal(flag) => Ok(match if flag { self.nm_bool_true } else { self.nm_bool_false } { Some(bn) => Some(self.alloc_const0(bn)?), None => None }),
            NatBuiltinOutcome::NatVal(v) => Ok(Some(self.exprs.alloc(KExpr::Lit(KLiteral::Nat(v.to_string())))?)),
            NatBuiltinOutcome::FallbackToCic => Ok(None),
        }
    }
    fn expand_nat_lit_step(&mut self, e: KExprId) -> Result<Option<KExprId>, NoStdKernelError> {
        let KExpr::Lit(KLiteral::Nat(s)) = self.exprs.get(e).clone() else { return Ok(None); };
        let c = is_canonical_decimal_nat_bytes(s.as_bytes());
        match guard_nat_lit_expand(c, c && self.is_pinned_builtin(false)) { Err(_) => return kfail(E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")), Ok(false) => return Ok(None), Ok(true) => {} }
        if s == "0" { return Ok(match self.nm_nat_zero { Some(z) => Some(self.alloc_const0(z)?), None => None }); }
        let (Some(succ), Some(prev)) = (self.nm_nat_succ, dec_decimal_str(&s)) else { return Ok(None); };
        let (sc, pe) = (self.alloc_const0(succ)?, self.exprs.alloc(KExpr::Lit(KLiteral::Nat(prev)))?);
        Ok(Some(self.exprs.alloc(KExpr::App(sc, pe))?))
    }
    fn expand_structure_to_ctor(&mut self, ind_name: u32, major: KExprId, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let Some(ind) = self.get_ind_opt(ind_name) else { return Ok(None); };
        let is_st = is_valid_struct_proj_target(ind.is_rec, ind.num_indices, ind.ctors.len(), ind.all.len(), ind.num_nested);
        if !is_st { return Ok(None); }
        let Some(ctor) = self.get_ctor_opt(ind.ctors[0]) else { return Ok(None); };
        let nd = depth + 1; let mty = self.infer_type_core(major, false, nd)?; let mty_w = self.whnf(mty, nd)?;
        let major_prop = self.is_prop_type(mty_w, depth)?; let (th, targs) = self.exprs.decompose_app(mty_w);
        let KExpr::Const { name: tind, us: tus } = self.exprs.get(th).clone() else { return Ok(None); };
        if !guard_struct_eta_expand(is_st, major_prop, tind == ind_name, targs.len(), ind.num_params) { return Ok(None); }
        let cc = self.exprs.alloc(KExpr::Const { name: ind.ctors[0], us: tus })?;
        let mut res = self.exprs.mk_apps(cc, &targs)?;
        for idx in 0..ctor.num_fields { let p = self.exprs.alloc(KExpr::Proj { type_name: ind_name, idx, struct_expr: major })?; res = self.exprs.alloc(KExpr::App(res, p))?; }
        Ok(Some(res))
    }
    fn try_reduce_rec(&mut self, rd: &'a ExportDecl, rec_us: &[KLevelId], args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } = rd.detail else { return Ok(None); };
        let Some(RecReductionLayout { pm_end, major_idx, tail_start }) = compute_rec_reduction_layout(num_params, num_motives, num_minors, num_indices, args.len(), rd.level_params.len(), rec_us.len()).map_err(|_| kerr(E_KERNEL_UNIVERSE_ARITY_MISMATCH, "rec univ arity"))? else { return Ok(None); };
        let vm = check_inductive_recursor_major_bounds(num_params, num_motives, num_minors, num_indices, args.len()).map_err(|_| kerr(E_KERNEL_INVALID_REC, "rec major OOB"))?;
        req_k!(vm == major_idx, E_KERNEL_INVALID_REC, "rec major mismatch");
        let (major_raw, nd) = (args[vm], depth + 1);
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let mty = self.infer_type_core(major_raw, false, nd)?; let mty_w = self.whnf(mty, nd)?;
            if let KExpr::Const { name: iname, us: ius } = self.exprs.get(self.exprs.decompose_app(mty_w).0).clone() {
                let (iok, lok) = (iname == all[0], self.dag.get_decl(rules[0].ctor).is_some_and(|cd| cd.level_params.len() == ius.len()));
                if iok && lok {
                    let cc = self.exprs.alloc(KExpr::Const { name: rules[0].ctor, us: ius })?;
                    let capp = self.exprs.mk_apps(cc, &args[..num_params as usize])?;
                    let cty = self.infer_type_core(capp, false, nd)?;
                    if guard_k_like_reduction(k, rules.len(), rules[0].nfields, all.len(), iok, lok, self.is_def_eq_core(cty, mty_w, nd)?) {
                        let rr = self.import_expr(rules[0].rhs, nd)?; let rhs = self.inst_expr_levels(rr, &rd.level_params, rec_us, nd)?;
                        let out = self.exprs.mk_apps(rhs, &args[..pm_end])?; return Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?));
                    }
                }
            }
        }
        let mut major = self.whnf(major_raw, nd)?;
        if let Some(exp) = self.expand_nat_lit_step(major)? { major = exp; }
        let (mut mh, mut ma) = self.exprs.decompose_app(major);
        if !matches!(self.exprs.get(mh), KExpr::Const { name, us: _ } if rules.iter().any(|r| r.ctor == *name)) && all.len() == 1 {
            if let Some(eta) = self.expand_structure_to_ctor(all[0], major, nd)? { (mh, ma) = self.exprs.decompose_app(eta); }
        }
        let KExpr::Const { name: cn, us: _ } = *self.exprs.get(mh) else { return Ok(None); };
        let Some(rule) = rules.iter().find(|r| r.ctor == cn) else { return Ok(None); };
        let Some((fs, fe)) = validate_iota_ctor_args(num_params, rule.nfields, ma.len()) else { return Ok(None); };
        let rr = self.import_expr(rule.rhs, nd)?; let rhs = self.inst_expr_levels(rr, &rd.level_params, rec_us, nd)?;
        let out = self.exprs.mk_apps(rhs, &args[..pm_end])?; let out = self.exprs.mk_apps(out, &ma[fs..fe])?;
        Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?))
    }
    fn try_reduce_quot(&mut self, qk: QuotKind, args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let cqk = match qk { QuotKind::Type => CoreQuotKind::Type, QuotKind::Ctor => CoreQuotKind::Ctor, QuotKind::Lift => CoreQuotKind::Lift, QuotKind::Ind => CoreQuotKind::Ind };
        let Some(QuotReductionLayout { f_idx: _, major_idx, tail_start: _ }) = guard_quot_reduction(cqk, args.len(), true, 3) else { return Ok(None); };
        let major = self.whnf(args[major_idx], depth + 1)?; let (mh, ma) = self.exprs.decompose_app(major);
        let is_qc = matches!(*self.exprs.get(mh), KExpr::Const { name, us: _ } if self.dag.get_decl(name).is_some_and(|d| matches!(d.detail, ExportDeclDetail::Quot { quot_kind: QuotKind::Ctor })));
        let Some(QuotReductionLayout { f_idx, major_idx: _, tail_start }) = guard_quot_reduction(cqk, args.len(), is_qc, ma.len()) else { return Ok(None); };
        let out = self.exprs.alloc(KExpr::App(args[f_idx], ma[2]))?; Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?))
    }
    fn whnf_decompose(&mut self, e: KExprId, depth: usize) -> Result<(KExprId, Vec<KExprId>), NoStdKernelError> { let w = self.whnf(e, depth)?; Ok(self.exprs.decompose_app(w)) }
    fn infer_whnf(&mut self, e: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> { let t = self.infer_type_core(e, check, depth)?; self.whnf(t, depth) }
    fn try_reduce_proj(&mut self, tn: u32, idx: u64, se: KExprId, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let (h, args) = self.whnf_decompose(se, depth + 1)?;
        let KExpr::Const { name: cn, us: _ } = *self.exprs.get(h) else { return Ok(None); };
        let Some(c) = self.get_ctor_opt(cn) else { return Ok(None); };
        Ok(guard_proj_reduction(c.induct, tn, idx, c.num_params, c.num_fields, args.len()).map(|pos| args[pos]))
    }
    #[inline] fn step_whnf(&mut self, depth: usize, inp: WhnfStepInput) -> Result<WhnfStepAction, NoStdKernelError> { let (nb, act) = whnf_driver_step(self.budget_state(), depth, inp).map_err(|e| self.map_driver_step_err(e))?; self.steps = nb.steps; Ok(act) }
    fn whnf_core_app(&mut self, e: KExprId, depth: usize) -> Result<(KExprId, bool), NoStdKernelError> {
        let (nd, (head, args)) = (depth + 1, self.exprs.decompose_app(e));
        let hw = self.whnf_core(head, nd)?;
        let head_is_lam = matches!(self.exprs.get(hw), KExpr::Lam { name: _, ty: _, body: _ });
        let (mut lc, mut lb) = (0usize, hw);
        if head_is_lam { let mb = if self.eval_mode.uses_memos_and_fastpaths() { args.len() } else { args.len().min(1) }; while lc < mb { if let KExpr::Lam { name: _, ty: _, body } = *self.exprs.get(lb) { lb = body; lc += 1; } else { break; } } }
        let ch = match self.exprs.get(hw).clone() { KExpr::Const { name, us } => Some((name, us)), _ => None };
        let (hr, hq, hd) = match ch.as_ref().and_then(|(n, us)| self.dag.get_decl(*n).map(|d| (&d.detail, us.is_empty()))) {
            Some((ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, _)) => (true, false, false),
            Some((ExportDeclDetail::Quot { quot_kind: _ }, _)) => (false, true, false),
            Some((ExportDeclDetail::Def { hints: _ }, true)) => (false, false, true),
            _ => (false, false, false),
        };
        let red = match self.step_whnf(depth, WhnfStepInput::App { head_is_lam, lam_chain_len: lc, args_len: args.len(), head_is_rec: hr, head_is_quot: hq, head_is_def_no_us: hd, head_changed: hw != head })? {
            WhnfStepAction::ReduceBetaBatch { applied } => { let inst = self.rewrite_offset_memo(lb, OffsetRewrite::Instantiate(&args[..applied]), 0, nd, &mut BTreeMap::new())?; return Ok((self.exprs.mk_apps(inst, &args[applied..])?, true)); }
            WhnfStepAction::TryReduceRec => match ch { Some((n, us)) => match self.dag.get_decl(n) { Some(d) => self.try_reduce_rec(d, &us, &args, nd)?, None => None }, None => None },
            WhnfStepAction::TryReduceQuot => match ch.and_then(|(n, _)| self.dag.get_decl(n)) { Some(ExportDecl { detail: ExportDeclDetail::Quot { quot_kind }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) => self.try_reduce_quot(*quot_kind, &args, nd)?, _ => None },
            WhnfStepAction::TryReduceNatBuiltin if self.eval_mode.uses_memos_and_fastpaths() => match ch { Some((n, _)) => self.try_reduce_nat_builtin(n, &args, nd)?, None => None },
            WhnfStepAction::RebuildAppWithNewHead => return Ok((self.exprs.mk_apps(hw, &args)?, false)),
            WhnfStepAction::TryReduceNatBuiltin => None,
            WhnfStepAction::ReturnCurrent | WhnfStepAction::ReduceZetaFVar | WhnfStepAction::ReduceZetaLet | WhnfStepAction::ReduceProj | WhnfStepAction::UnfoldDef => return Ok((e, false)),
        };
        Ok(match red { Some(r) => (r, true), None => (if hw != head { self.exprs.mk_apps(hw, &args)? } else { e }, false) })
    }
    fn whnf_core(&mut self, mut e: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        loop {
            let (next, cont) = match self.exprs.get(e).clone() {
                KExpr::BVar(_) | KExpr::Sort(_) | KExpr::Lit(_) | KExpr::Const { name: _, us: _ } | KExpr::Lam { name: _, ty: _, body: _ } | KExpr::ForallE { name: _, ty: _, body: _ } => { let _ = self.step_whnf(depth, WhnfStepInput::WeakHeadValue)?; (e, false) }
                KExpr::FVar(id) => { let lv = self.lctx.iter().rev().find(|d| d.id == id).and_then(|d| d.val); if matches!(self.step_whnf(depth, WhnfStepInput::FVar { has_local_val: lv.is_some() })?, WhnfStepAction::ReduceZetaFVar) { lv.map_or((e, false), |v| (v, true)) } else { (e, false) } }
                KExpr::LetE { name: _, ty: _, val, body } => { let _ = self.step_whnf(depth, WhnfStepInput::LetE)?; (self.instantiate1(body, val)?, true) }
                KExpr::Proj { type_name, idx, struct_expr } => { let r = self.try_reduce_proj(type_name, idx, struct_expr, depth + 1)?; if matches!(self.step_whnf(depth, WhnfStepInput::Proj { reduced: r.is_some() })?, WhnfStepAction::ReduceProj) { r.map_or((e, false), |v| (v, true)) } else { (e, false) } }
                KExpr::App(_, _) => self.whnf_core_app(e, depth)?,
            };
            if !cont { return Ok(next); } e = next;
        }
    }
    fn try_unfold_def(&mut self, e: KExprId, ctx: DeltaUnfoldContext, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let (h, args) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us } = self.exprs.get(h).clone() else { return Ok(None); };
        let Some(d) = self.dag.get_decl(name) else { return Ok(None); };
        let (id, hv, el, au) = (d.kind == ExportDeclKind::Def, d.value_expr.is_some(), d.level_params.len(), us.len());
        let ok = if O::IS_NOOP { guard_delta_unfold(id, hv, el, au) } else { let dn = self.dag.names().display(name); guard_delta_unfold_observed(&mut self.observer, &dn, ctx, id, hv, el, au) }.map_err(|_| kerr(E_KERNEL_UNIVERSE_ARITY_MISMATCH, format!("def `{}` univ arity", self.dag.names().display(name))))?;
        let Some(vid) = ok.then_some(d.value_expr).flatten() else { return Ok(None); };
        let nd = depth + 1; let vk = self.import_expr(vid, nd)?; let vi = self.inst_expr_levels(vk, &d.level_params, &us, nd)?;
        Ok(Some(self.exprs.mk_apps(vi, &args)?))
    }
    fn record_memo_expr(&mut self, key: KExprId, meta: ExprMeta, val: KExprId, kind: MemoCacheKind) {
        if !self.eval_mode.uses_memos_and_fastpaths() { return; }
        let put = |m: &mut BTreeMap<KExprId, KExprId>, k, v| { if m.len() < 65_536 { m.insert(k, v); } };
        if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(meta.loose_bvar_range, meta.has_fvar, DriverMemoVerdict::VerifiedExpr(val.0)) {
            let cid = KExprId(id);
            match kind { MemoCacheKind::ClosedWhnf => { self.closed_whnf_cache.insert(key, cid); } MemoCacheKind::InferredType => { self.inferred_type_cache.insert(key, cid); } MemoCacheKind::CheckedType => { self.inferred_type_cache.insert(key, cid); self.checked_type_cache.insert(key, cid); } }
            return;
        }
        if meta.loose_bvar_range == 0 {
            match kind { MemoCacheKind::ClosedWhnf => put(&mut self.decl_whnf_cache, key, val), MemoCacheKind::InferredType => put(&mut self.decl_inferred_type_cache, key, val), MemoCacheKind::CheckedType => { put(&mut self.decl_inferred_type_cache, key, val); put(&mut self.decl_checked_type_cache, key, val); } }
        }
    }
    fn whnf(&mut self, orig: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let (ns, nd) = check_whnf_step_budget_and_depth(self.steps, self.limits.max_steps, depth, self.limits.max_depth).map_err(|e| match e { WhnfCoreError::DepthExceeded => kerr(E_KERNEL_DEPTH_EXCEEDED, "depth exceeded"), _ => kerr(E_KERNEL_FUEL_EXHAUSTED, "fuel exhausted") })?;
        self.steps = ns;
        if let Some(c) = self.lookup_closed_memo(orig, MemoCacheKind::ClosedWhnf) { return Ok(c); }
        let meta = self.exprs.meta(orig);
        if self.eval_mode.uses_memos_and_fastpaths() && meta.loose_bvar_range == 0 { if let Some(&c) = self.decl_whnf_cache.get(&orig) { return Ok(c); } }
        let mut e = self.whnf_core(orig, nd)?;
        while let Some(u) = self.try_unfold_def(e, DeltaUnfoldContext::Whnf, nd)? { e = self.whnf_core(u, nd)?; }
        self.record_memo_expr(orig, meta, e, MemoCacheKind::ClosedWhnf); Ok(e)
    }

    fn infer_whnf_sort(&mut self, ty: KExprId, check: bool, depth: usize) -> Result<Option<KLevelId>, NoStdKernelError> {
        let nd = depth + 1; let s = self.infer_type_core(ty, check, nd)?; let sw = self.whnf(s, nd)?;
        Ok(match *self.exprs.get(sw) { KExpr::Sort(u) => Some(u), _ => None })
    }
    fn ensure_sort(&mut self, ty: KExprId, depth: usize) -> Result<KLevelId, NoStdKernelError> { self.infer_whnf_sort(ty, true, depth)?.ok_or_else(|| kerr(E_KERNEL_NOT_A_TYPE, "expected Sort u")) }
    fn is_prop_type(&mut self, ty: KExprId, depth: usize) -> Result<bool, NoStdKernelError> { match self.infer_whnf_sort(ty, false, depth)? { Some(u) => self.levels.is_zero(u), None => Ok(false) } }
    fn check_prop_proj_field(&mut self, s_prop: bool, fty: KExprId, tn: u32, depth: usize) -> Result<(), NoStdKernelError> {
        let is_p = !s_prop || self.is_prop_type(fty, depth)?;
        check_proj_prop_field_guard(s_prop, is_p).map_err(|_| kerr(E_KERNEL_ILLEGAL_PROP_ELIM, format!("illegal Prop proj `{}`", self.dag.names().display(tn))))
    }
    fn infer_proj_type(&mut self, tn: u32, idx: u64, se: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let nd = depth + 1; let sty = self.infer_type_core(se, check, nd)?; let stw = self.whnf(sty, nd)?;
        let (head, targs) = self.exprs.decompose_app(stw);
        let KExpr::Const { name: iname, us: ius } = self.exprs.get(head).clone() else { return kfail(E_KERNEL_INVALID_PROJ, "Proj not Ind"); };
        let ind = self.require_ind(iname, E_KERNEL_INVALID_PROJ, "Proj typeName not Ind")?;
        req_k!(!ind.ctors.is_empty(), E_KERNEL_INVALID_PROJ, "Proj needs 1 ctor");
        let ctor = self.require_ctor(ind.ctors[0], E_KERNEL_INVALID_PROJ, "Proj ctor missing")?;
        check_proj_header_typing(ProjTypingInput { ind_matches_type_name: iname == tn, is_rec: ind.is_rec, num_indices: ind.num_indices, ctors_len: ind.ctors.len(), all_len: ind.all.len(), num_nested: ind.num_nested, ty_args_len: targs.len(), num_params: ind.num_params, proj_idx: idx, num_fields: ctor.num_fields, ind_us_len: ius.len(), ctor_lps_len: ctor.decl.level_params.len() })
            .map_err(|e| kerr(if matches!(e, IndCoreError::LevelArityMismatch) { E_KERNEL_UNIVERSE_ARITY_MISMATCH } else { E_KERNEL_INVALID_PROJ }, "invalid Proj"))?;
        let raw = self.import_expr(ctor.decl.type_expr, nd)?;
        let mut cur = self.inst_expr_levels(raw, &ctor.decl.level_params, &ius, nd)?;
        for &pa in &targs { cur = self.whnf(cur, nd)?; let KExpr::ForallE { name: _, ty: _, body } = *self.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_PROJ, "bad struct params"); }; cur = self.instantiate1(body, pa)?; }
        let s_prop = self.is_prop_type(stw, nd)?;
        for pi in 0..idx {
            cur = self.whnf(cur, nd)?; let KExpr::ForallE { name: _, ty: pt, body } = *self.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_PROJ, "bad struct fields"); };
            self.check_prop_proj_field(s_prop, pt, tn, nd)?;
            let pp = self.exprs.alloc(KExpr::Proj { type_name: tn, idx: pi, struct_expr: se })?; cur = self.instantiate1(body, pp)?;
        }
        cur = self.whnf(cur, nd)?; let KExpr::ForallE { name: _, ty: ft, body: _ } = *self.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_PROJ, "bad struct field"); };
        self.check_prop_proj_field(s_prop, ft, tn, nd)?; Ok(ft)
    }
    fn infer_type_core(&mut self, e: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let (mk, meta) = (if check { MemoCacheKind::CheckedType } else { MemoCacheKind::InferredType }, self.exprs.meta(e));
        let co = self.lookup_closed_memo(e, mk); let ck = ClosedTermCacheKey { env_epoch: self.env_epoch, univ_context_hash: 0, expr_id: e.0, kind: mk };
        let (nb, act) = infer_type_driver_step(self.budget_state(), depth, InferStepInput::Enter { has_cached_hit: co.is_some(), cached_expr_id: co.map_or(0, |c| c.0), entry_key: ck, query_key: ck, query_loose_bvar_range: meta.loose_bvar_range, query_has_fvar: meta.has_fvar, allow_base_overlay: true, base_env_epoch: self.base_env_epoch }).map_err(|err| self.map_driver_step_err(err))?;
        self.steps = nb.steps;
        if let InferStepAction::ReturnCached(id) = act { return Ok(KExprId(id)); }
        if self.eval_mode.uses_memos_and_fastpaths() && meta.loose_bvar_range == 0 { if let Some(&c) = if check { self.decl_checked_type_cache.get(&e) } else { self.decl_inferred_type_cache.get(&e).or_else(|| self.decl_checked_type_cache.get(&e)) } { return Ok(c); } }
        let nd = depth + 1;
        let res = match self.exprs.get(e).clone() {
            KExpr::BVar(i) => return kfail(E_KERNEL_UNBOUND_BVAR, format!("unbound BVar({i})")),
            KExpr::FVar(id) => self.lctx.iter().rev().find(|d| d.id == id).ok_or_else(|| kerr(E_KERNEL_UNBOUND_BVAR, format!("unknown FVar({id})")))?.ty,
            KExpr::Sort(u) => {
                let next_d = check_sort_typing_level_bound(u.0, self.levels.base_slice().len(), self.levels.nodes.len(), self.levels.max_nodes).map_err(map_level_core_err)?;
                let su = self.levels.succ(u)?; req_k!(self.levels.nodes.len() <= next_d, E_KERNEL_ALLOC_EXCEEDED, "Sort succ bound");
                self.exprs.alloc(KExpr::Sort(VerifiedSortTyping::verify(u, su).map_err(map_level_core_err)?.type_level()))?
            }
            KExpr::Lit(KLiteral::Nat(s)) => {
                let pres = self.nm_nat.is_some_and(|n| self.dag.get_decl(n).is_some()); let pin = pres && self.is_pinned_builtin(false);
                check_nat_literal_typing(s.as_bytes(), pres, pin).map_err(|err| match err { IndCoreError::InvalidNatLit => kerr(E_KERNEL_INVALID_NAT_LIT, format!("invalid natVal `{s}`")), _ => kerr(if !pres { E_KERNEL_UNKNOWN_CONST } else { E_KERNEL_INVALID_IND }, "missing/unpinned Nat") })?;
                self.alloc_const0(self.nm_nat.ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "missing Nat"))?)?
            }
            KExpr::Lit(KLiteral::Str(_)) => {
                let pres = self.nm_string.is_some_and(|n| self.dag.get_decl(n).is_some()); let pin = pres && self.is_pinned_builtin(true);
                check_string_literal_typing(pres, pin).map_err(|_| kerr(if !pres { E_KERNEL_UNKNOWN_CONST } else { E_KERNEL_INVALID_IND }, "missing/unpinned String"))?;
                self.alloc_const0(self.nm_string.ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "missing String"))?)?
            }
            KExpr::Const { name, us } => {
                let d = self.dag.get_decl(name).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("undeclared `{}`", self.dag.names().display(name))))?;
                check_const_universe_arity(d.level_params.len(), us.len()).map_err(|_| kerr(E_KERNEL_LEVEL_ARITY_MISMATCH, "const univ arity"))?;
                let tk = self.import_expr(d.type_expr, nd)?; self.inst_expr_levels(tk, &d.level_params, &us, nd)?
            }
            KExpr::App(f, a) => {
                let ftw = self.infer_whnf(f, check, nd)?;
                let KExpr::ForallE { name: _, ty: dom, body: cod } = *self.exprs.get(ftw) else { let _ = check_app_typing(false, check, false); return kfail(E_KERNEL_NOT_A_FUNCTION, "app head not ForallE"); };
                let aok = !check || { let at = self.infer_type_core(a, true, nd)?; self.is_def_eq_core(at, dom, nd)? };
                check_app_typing(true, check, aok).map_err(|_| kerr(E_KERNEL_TYPE_MISMATCH, "app arg mismatch"))?;
                self.instantiate1(cod, a)?
            }
            KExpr::Lam { name, ty, body } => {
                if check { let _ = self.ensure_sort(ty, nd)?; }
                let (fid, fv) = self.push_local(ty, None)?; let op = self.instantiate1(body, fv)?;
                let bt = self.infer_type_core(op, check, nd); self.lctx.pop();
                let abs = self.rewrite_offset_memo(bt?, OffsetRewrite::AbstractFVar(fid), 0, nd, &mut BTreeMap::new())?;
                self.exprs.alloc(KExpr::ForallE { name, ty, body: abs })?
            }
            KExpr::ForallE { name: _, ty, body } => {
                let uo = self.infer_whnf_sort(ty, check, depth)?; check_pi_typing(uo.is_some(), true).map_err(|_| kerr(E_KERNEL_NOT_A_TYPE, "ForallE dom not Sort"))?;
                let Some(u) = uo else { return kfail(E_KERNEL_NOT_A_TYPE, "ForallE dom not Sort"); };
                let (_, fv) = self.push_local(ty, None)?; let op = self.instantiate1(body, fv)?;
                let vr = self.infer_whnf_sort(op, check, depth); self.lctx.pop(); let vo = vr?;
                check_pi_typing(true, vo.is_some()).map_err(|_| kerr(E_KERNEL_NOT_A_TYPE, "ForallE cod not Sort"))?;
                let Some(v) = vo else { return kfail(E_KERNEL_NOT_A_TYPE, "ForallE cod not Sort"); };
                let im = self.levels.mk_imax(u, v)?;
                let (dp, cp, rp) = (self.levels.is_zero(u)?, self.levels.is_zero(v)?, self.levels.is_zero(im)?);
                let rm = self.levels.is_leq(v, im, 0, 0)? && (!self.levels.is_definitely_nonzero(v, 0) || self.levels.is_leq(u, im, 0, 0)?);
                self.exprs.alloc(KExpr::Sort(VerifiedPiSortTyping::verify(dp, cp, rp, rm, im).map_err(map_level_core_err)?.sort_level()))?
            }
            KExpr::LetE { name: _, ty, val, body } => {
                if check { let _ = self.ensure_sort(ty, nd)?; let vt = self.infer_type_core(val, true, nd)?; let eq = self.is_def_eq_core(vt, ty, nd)?; check_let_typing(true, true, eq).map_err(|_| kerr(E_KERNEL_TYPE_MISMATCH, "LetE mismatch"))?; }
                let (fid, fv) = self.push_local(ty, Some(val))?; let op = self.instantiate1(body, fv)?;
                let bt = self.infer_type_core(op, check, nd); self.lctx.pop();
                let abs = self.rewrite_offset_memo(bt?, OffsetRewrite::AbstractFVar(fid), 0, nd, &mut BTreeMap::new())?;
                self.instantiate1(abs, val)?
            }
            KExpr::Proj { type_name, idx, struct_expr } => self.infer_proj_type(type_name, idx, struct_expr, check, depth)?,
        };
        self.record_memo_expr(e, meta, res, mk); Ok(res)
    }

    fn level_list_eq(&mut self, a: &[KLevelId], b: &[KLevelId]) -> Result<bool, NoStdKernelError> { if a.len() != b.len() { return Ok(false); } for (&x, &y) in a.iter().zip(b) { if !self.levels.is_eq(x, y)? { return Ok(false); } } Ok(true) }
    fn def_unfold_hint(&self, e: KExprId) -> Option<CoreReducibilityHint> {
        let KExpr::Const { name, us: _ } = *self.exprs.get(self.exprs.decompose_app(e).0) else { return None; };
        match self.dag.get_decl(name)?.detail { ExportDeclDetail::Def { hints: ReducibilityHint::Abbrev } => Some(CoreReducibilityHint::Abbrev), ExportDeclDetail::Def { hints: ReducibilityHint::Regular(h) } => Some(CoreReducibilityHint::Regular(h)), ExportDeclDetail::Def { hints: ReducibilityHint::Opaque } => Some(CoreReducibilityHint::Opaque), _ => None }
    }
    fn is_def_eq_args(&mut self, a: &[KExprId], b: &[KExprId], d: usize) -> Result<bool, NoStdKernelError> { if a.len() != b.len() { return Ok(false); } for (&x, &y) in a.iter().zip(b) { if !self.is_def_eq_core(x, y, d + 1)? { return Ok(false); } } Ok(true) }
    #[inline] fn step_def_eq(&mut self, d: usize, inp: DefEqStepInput) -> Result<DefEqStepAction, NoStdKernelError> { let (nb, act) = is_def_eq_driver_step(self.budget_state(), d, self.levels.base_slice(), &self.levels.nodes, inp).map_err(|e| self.map_driver_step_err(e))?; self.steps = nb.steps; Ok(act) }
    #[inline] fn check_def_eq_fuel(&mut self, t: KExprId, s: KExprId, ta: usize, sa: usize, heq: bool) -> Result<bool, NoStdKernelError> { let (ns, m) = check_def_eq_fuel_and_structural_match(self.steps, self.limits.max_steps, t.0, s.0, ta, sa, heq).map_err(|_| kerr(E_KERNEL_FUEL_EXHAUSTED, "fuel exhausted"))?; self.steps = ns; Ok(m) }
    fn try_proof_irrel(&mut self, t: KExprId, s: KExprId, depth: usize) -> Result<Option<bool>, NoStdKernelError> {
        let sp = |e: &KExpr| matches!(e, KExpr::Sort(_) | KExpr::ForallE { name: _, ty: _, body: _ });
        let (ls, rs) = (sp(self.exprs.get(t)), sp(self.exprs.get(s))); if ls || rs { return Ok(None); }
        let nd = depth + 1; let tty = self.infer_type_core(t, false, nd)?;
        let Some(u) = self.infer_whnf_sort(tty, false, depth)? else { return Ok(None); };
        match self.step_def_eq(depth, DefEqStepInput::FastCheck { lhs_id: t.0, rhs_id: s.0, lhs_is_sort_or_pi: ls, rhs_is_sort_or_pi: rs, has_inferred_sort: true, sort_level: u.0, level_fuel: 256 })? {
            DefEqStepAction::ReturnBool(b) => Ok(Some(b)),
            DefEqStepAction::ApplyProofIrrelCheckTypes => { let sty = self.infer_type_core(s, false, nd)?; Ok(Some(self.is_def_eq_core(tty, sty, nd)?)) }
            DefEqStepAction::ContinueStructural | DefEqStepAction::ExpandLeftNatLit | DefEqStepAction::ExpandRightNatLit | DefEqStepAction::CompareBinderPair | DefEqStepAction::ApplyFunEtaLeft | DefEqStepAction::ApplyFunEtaRight | DefEqStepAction::UnfoldLeftDelta | DefEqStepAction::UnfoldRightDelta | DefEqStepAction::RetryAfterFullWhnf | DefEqStepAction::FallbackNeutralOrStructEta => Ok(None),
        }
    }
    fn try_eta_struct(&mut self, cs: KExprId, os: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let (h, args) = self.exprs.decompose_app(cs);
        let KExpr::Const { name: cn, us: _ } = *self.exprs.get(h) else { return Ok(false); };
        let (Some(c), Some(ind)) = (self.get_ctor_opt(cn), self.get_ctor_opt(cn).and_then(|c| self.get_ind_opt(c.induct))) else { return Ok(false); };
        let is_st = is_valid_struct_proj_target(ind.is_rec, ind.num_indices, ind.ctors.len(), ind.all.len(), ind.num_nested);
        if guard_struct_eta_def_eq(is_st, args.len(), c.num_params, c.num_fields, true).is_none() { return Ok(false); }
        let nd = depth + 1; let (t1, t2) = (self.infer_type_core(cs, false, nd)?, self.infer_type_core(os, false, nd)?);
        let Some(ps) = guard_struct_eta_def_eq(is_st, args.len(), c.num_params, c.num_fields, self.is_def_eq_core(t1, t2, nd)?) else { return Ok(false); };
        for i in 0..c.num_fields { let p = self.exprs.alloc(KExpr::Proj { type_name: c.induct, idx: i, struct_expr: os })?; if !self.is_def_eq_core(args[ps + i as usize], p, nd)? { return Ok(false); } }
        Ok(true)
    }
    fn is_def_eq_core(&mut self, t_in: KExprId, s_in: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let pair = if t_in <= s_in { (t_in, s_in) } else { (s_in, t_in) };
        if self.eval_mode.uses_memos_and_fastpaths() && self.decl_def_eq_true_cache.contains(&pair) { return Ok(true); }
        let eq = self.is_def_eq_core_uncached(t_in, s_in, depth)?;
        if eq && self.eval_mode.uses_memos_and_fastpaths() && self.decl_def_eq_true_cache.len() < 65_536 && self.exprs.meta(t_in).loose_bvar_range == 0 && self.exprs.meta(s_in).loose_bvar_range == 0 { self.decl_def_eq_true_cache.insert(pair); }
        Ok(eq)
    }
    fn is_def_eq_core_uncached(&mut self, t_in: KExprId, s_in: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let nd = depth + 1;
        if let DefEqStepAction::ReturnBool(b) = self.step_def_eq(depth, DefEqStepInput::FastCheck { lhs_id: t_in.0, rhs_id: s_in.0, lhs_is_sort_or_pi: false, rhs_is_sort_or_pi: false, has_inferred_sort: false, sort_level: 0, level_fuel: 256 })? { return Ok(b); }
        let (mut t, mut s, mut red) = (t_in, s_in, false);
        loop {
            if red && self.check_def_eq_fuel(t, s, 0, 0, false)? { return Ok(true); }
            if let Some(ir) = self.try_proof_irrel(t, s, nd)? { return Ok(ir); }
            if !red { (t, s, red) = (self.whnf_core(t, nd)?, self.whnf_core(s, nd)?, true); continue; }
            match (self.exprs.get(t).clone(), self.exprs.get(s).clone()) {
                (KExpr::Sort(u1), KExpr::Sort(u2)) => return self.levels.is_eq(u1, u2),
                (KExpr::Lit(l1), KExpr::Lit(l2)) => return Ok(l1 == l2),
                (KExpr::Lit(KLiteral::Nat(_)), _) | (_, KExpr::Lit(KLiteral::Nat(_))) => { let l = matches!(self.exprs.get(t), KExpr::Lit(KLiteral::Nat(_))); if let Some(exp) = self.expand_nat_lit_step(if l { t } else { s })? { if l { t = exp; } else { s = exp; } continue; } }
                (KExpr::Lam { name: _, ty: ty1, body: b1 }, KExpr::Lam { name: _, ty: ty2, body: b2 }) | (KExpr::ForallE { name: _, ty: ty1, body: b1 }, KExpr::ForallE { name: _, ty: ty2, body: b2 }) => {
                    if !self.is_def_eq_core(ty1, ty2, nd)? { return Ok(false); }
                    return self.with_saved_lctx(|c| { let (_, fv) = c.push_local(ty1, None)?; let (o1, o2) = (c.instantiate1(b1, fv)?, c.instantiate1(b2, fv)?); c.is_def_eq_core(o1, o2, nd) });
                }
                (KExpr::Lam { name: _, ty, body }, _) | (_, KExpr::Lam { name: _, ty, body }) => {
                    let ll = matches!(self.exprs.get(t), KExpr::Lam { name: _, ty: _, body: _ }); let oth = if ll { s } else { t };
                    let oty_w = self.infer_whnf(oth, false, nd)?;
                    let KExpr::ForallE { name: _, ty: odom, body: _ } = *self.exprs.get(oty_w) else { return Ok(false); };
                    if !(if ll { self.is_def_eq_core(ty, odom, nd)? } else { self.is_def_eq_core(odom, ty, nd)? }) { return Ok(false); }
                    return self.with_saved_lctx(|c| { let (_, fv) = c.push_local(ty, None)?; let (ob, oa) = (c.instantiate1(body, fv)?, c.exprs.alloc(KExpr::App(oth, fv))?); if ll { c.is_def_eq_core(ob, oa, nd) } else { c.is_def_eq_core(oa, ob, nd) } });
                }
                _ => {}
            }
            let ((lh, rh), (th, ta), (sh, sa)) = ((self.def_unfold_hint(t), self.def_unfold_hint(s)), self.exprs.decompose_app(t), self.exprs.decompose_app(s));
            let (mut shd, mut eqa) = (false, false);
            if (self.eval_mode.uses_memos_and_fastpaths() || lh.is_none()) && ta.len() == sa.len() {
                if let (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) = (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
                    if n1 == n2 { shd = true; eqa = self.level_list_eq(&u1, &u2)? && self.is_def_eq_args(&ta, &sa, nd)?; }
                }
            }
            match self.step_def_eq(depth, DefEqStepInput::LazyDelta { same_const_head_and_arity: shd, levels_and_args_eq: eqa, left_hint: lh, right_hint: rh })? {
                DefEqStepAction::ReturnBool(b) => return Ok(b),
                act @ (DefEqStepAction::UnfoldLeftDelta | DefEqStepAction::UnfoldRightDelta) => {
                    let is_l = matches!(act, DefEqStepAction::UnfoldLeftDelta);
                    if let Some(u) = self.try_unfold_def(if is_l { t } else { s }, if is_l { DeltaUnfoldContext::DefEqLeft } else { DeltaUnfoldContext::DefEqRight }, nd)? { let uw = self.whnf_core(u, nd)?; if is_l { t = uw; } else { s = uw; } continue; }
                }
                DefEqStepAction::FallbackNeutralOrStructEta | DefEqStepAction::ApplyProofIrrelCheckTypes | DefEqStepAction::ContinueStructural | DefEqStepAction::ExpandLeftNatLit | DefEqStepAction::ExpandRightNatLit | DefEqStepAction::CompareBinderPair | DefEqStepAction::ApplyFunEtaLeft | DefEqStepAction::ApplyFunEtaRight | DefEqStepAction::RetryAfterFullWhnf => {}
            }
            break;
        }
        let (tw, sw) = (self.whnf(t, nd)?, self.whnf(s, nd)?);
        if matches!(self.step_def_eq(depth, DefEqStepInput::FullWhnfRetry { lhs_changed: tw != t, rhs_changed: sw != s })?, DefEqStepAction::RetryAfterFullWhnf) { return self.is_def_eq_core(tw, sw, nd); }
        let ((th, ta), (sh, sa)) = (self.exprs.decompose_app(t), self.exprs.decompose_app(s));
        let heq = ta.len() == sa.len() && match (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
            (KExpr::FVar(a), KExpr::FVar(b)) | (KExpr::BVar(a), KExpr::BVar(b)) => a == b,
            (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => n1 == n2 && self.level_list_eq(&u1, &u2)?,
            (KExpr::Proj { type_name: tn1, idx: i1, struct_expr: e1 }, KExpr::Proj { type_name: tn2, idx: i2, struct_expr: e2 }) => tn1 == tn2 && i1 == i2 && self.is_def_eq_core(e1, e2, nd)?,
            _ => false,
        };
        if self.check_def_eq_fuel(t, s, ta.len(), sa.len(), heq)? && self.is_def_eq_args(&ta, &sa, nd)? { return Ok(true); }
        Ok(self.try_eta_struct(t, s, nd)? || self.try_eta_struct(s, t, nd)?)
    }

    fn with_saved_lctx<T, F: FnOnce(&mut Self) -> Result<T, NoStdKernelError>>(&mut self, f: F) -> Result<T, NoStdKernelError> { let n = self.lctx.len(); let r = f(self); self.lctx.truncate(n); r }
    fn expr_alpha_eq(&mut self, a: KExprId, b: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?; self.consume_step()?; if a == b { return Ok(true); }
        let nd = depth + 1;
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
    fn expr_mentions(&mut self, root: KExprId, targets: &BTreeSet<u32>, ind_all: Option<&[u32]>, depth: usize) -> Result<bool, NoStdKernelError> {
        let (mut vis, mut wl) = (BTreeSet::new(), vec![(root, depth)]);
        while let Some((e, d)) = wl.pop() {
            self.check_depth(d)?; if !vis.insert(e) { continue; } self.consume_step()?;
            let expr = self.exprs.get(e); let nd = d + 1;
            match *expr {
                KExpr::Const { name, us: _ } => {
                    if targets.contains(&name) { return Ok(true); }
                    if let Some(ball) = ind_all { if let Some(ExportDecl { detail: ExportDeclDetail::Rec { all: rall, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = self.dag.get_decl(name) { if rall.iter().any(|r| ball.contains(r)) { return Ok(true); } } }
                }
                KExpr::Proj { type_name, idx: _, struct_expr } => { if targets.contains(&type_name) { return Ok(true); } wl.push((struct_expr, nd)); }
                KExpr::App(f, a) => wl.extend([(a, nd), (f, nd)]),
                KExpr::Lam { name: _, ty, body } | KExpr::ForallE { name: _, ty, body } => wl.extend([(body, nd), (ty, nd)]),
                KExpr::LetE { name: _, ty, val, body } => wl.extend([(body, nd), (val, nd), (ty, nd)]),
                KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Lit(_) => {}
            }
        }
        Ok(false)
    }
    fn mk_binders(&mut self, binders: &[IndParamBinder], mut body: KExprId, is_lam: bool) -> Result<KExprId, NoStdKernelError> {
        for &(fid, _, dom) in binders.iter().rev() { let abs = self.rewrite_offset_memo(body, OffsetRewrite::AbstractFVar(fid), 0, 0, &mut BTreeMap::new())?; body = self.exprs.alloc_binder(is_lam, 0, dom, abs)?; } Ok(body)
    }
    fn mk_foralls(&mut self, tys: &[KExprId], mut body: KExprId) -> Result<KExprId, NoStdKernelError> { for &ty in tys.iter().rev() { body = self.exprs.alloc(KExpr::ForallE { name: 0, ty, body })?; } Ok(body) }
    fn run_decl_driver(&mut self, d: &ExportDecl, payload: DeclCheckPayload<'_>) -> Result<VerifiedDeclSummary, DriverCoreError> {
        let (nb, s) = check_decl_driver(self.budget_state(), self.levels.base_slice(), &self.levels.nodes, DeclCheckInput { decl_name: d.name, level_params_unique: true, level_params_len: d.level_params.len(), expr_level_params_valid: true, payload })?;
        self.steps = nb.steps; Ok(s)
    }
    fn check_levels_match_params(&mut self, us: &[KLevelId], lps: &[u32]) -> Result<bool, NoStdKernelError> {
        if us.len() != lps.len() { return Ok(false); }
        for (&u, &lp) in us.iter().zip(lps) { let p = self.levels.alloc(KLevel::Param(lp))?; if !self.levels.is_eq(u, p)? { return Ok(false); } } Ok(true)
    }
    fn check_param_telescope_match(&mut self, mut cur: KExprId, params: &[IndParamBinder], check_sort: bool, code: &'static str) -> Result<KExprId, NoStdKernelError> {
        for &(_, pfv, pdom) in params {
            cur = self.whnf(cur, 0)?; let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return kfail(code, "param telescope short"); };
            if check_sort { let _ = self.ensure_sort(dom, 0)?; } req_k!(self.is_def_eq_core(dom, pdom, 0)?, code, "param mismatch");
            cur = self.instantiate1(body, pfv)?;
        } Ok(cur)
    }
    fn open_n_foralls(&mut self, mut cur: KExprId, count: usize, ensure_sorts: bool, code: &'static str) -> Result<(Vec<IndParamBinder>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let (mut bs, mut fvs) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for _ in 0..count {
            cur = self.whnf(cur, 0)?; let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return kfail(code, "forall telescope short"); };
            if ensure_sorts { let _ = self.ensure_sort(dom, 0)?; }
            let (fid, fv) = self.push_local(dom, None)?; bs.push((fid, fv, dom)); fvs.push(fv); cur = self.instantiate1(body, fv)?;
        } Ok((bs, fvs, cur))
    }
    fn peel_param_binders(&mut self, mut cur: KExprId, pfvs: &[KExprId]) -> Result<KExprId, NoStdKernelError> {
        for &pfv in pfvs { cur = self.whnf(cur, 0)?; let KExpr::ForallE { name: _, ty: _, body } = *self.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_REC, "param telescope malformed"); }; cur = self.instantiate1(body, pfv)?; } Ok(cur)
    }
    fn open_ind_params_and_level(&mut self, ind_decl: &ExportDecl, code: &'static str) -> Result<(Vec<IndParamBinder>, KLevelId), NoStdKernelError> {
        let ExportDeclDetail::Ind { num_params, num_indices, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } = ind_decl.detail else { return kfail(code, "not Ind"); };
        let (np, ni) = (usize::try_from(num_params).map_err(|_| kerr(code, "num_params overflow"))?, usize::try_from(num_indices).map_err(|_| kerr(code, "num_indices overflow"))?);
        req_k!(np.saturating_add(ni) <= self.limits.max_depth, code, "ind arity > depth");
        let root = self.import_expr(ind_decl.type_expr, 0)?;
        let (params, _, cur) = self.open_n_foralls(root, np, true, code)?;
        let lvl = self.with_saved_lctx(|c| { let (_, _, mut t) = c.open_n_foralls(cur, ni, true, code)?; t = c.whnf(t, 0)?; match *c.exprs.get(t) { KExpr::Sort(u) => Ok(u), _ => kfail(code, "ind not Sort") } })?;
        Ok((params, lvl))
    }

    fn check_quot_decl(&mut self, decl: &ExportDecl, qk: QuotKind, ty_k: KExprId) -> Result<(), NoStdKernelError> {
        let exp_name = qk.expected_name();
        check_quot_decl_header_and_arity(qk.tag(), self.dag.names().matches_dotted_str(decl.name, exp_name), decl.level_params.len(), decl.value_expr.is_some()).map_err(|_| kerr(E_KERNEL_INVALID_QUOT, format!("forged quot `{}`", self.dag.names().display(decl.name))))?;
        let _ = self.ensure_sort(ty_k, 0)?;
        let (prop, u_lvl) = (self.exprs.alloc(KExpr::Sort(self.levels.zero()))?, self.levels.alloc(KLevel::Param(decl.level_params[0]))?);
        let sort_u = self.exprs.alloc(KExpr::Sort(u_lvl))?;
        let [b0, b1, b2, b3, b4] = [self.exprs.alloc(KExpr::BVar(0))?, self.exprs.alloc(KExpr::BVar(1))?, self.exprs.alloc(KExpr::BVar(2))?, self.exprs.alloc(KExpr::BVar(3))?, self.exprs.alloc(KExpr::BVar(4))?];
        let r_ty = self.mk_foralls(&[b0, b1], prop)?;
        let req_q = |c: &Self, nm: &str, ek: QuotKind| -> Result<u32, NoStdKernelError> {
            let qnm = c.dag.names().lookup_dotted(nm).ok_or_else(|| kerr(E_KERNEL_INVALID_QUOT, format!("missing `{nm}`")))?;
            req_k!(c.dag.get_decl(qnm).is_some_and(|qd| matches!(qd.detail, ExportDeclDetail::Quot { quot_kind } if quot_kind == ek)), E_KERNEL_INVALID_QUOT, format!("bad `{nm}`")); Ok(qnm)
        };
        let exp_ty = match qk {
            QuotKind::Type => self.mk_foralls(&[sort_u, r_ty], sort_u)?,
            QuotKind::Ctor => { let qc = self.exprs.alloc(KExpr::Const { name: req_q(self, "Quot", QuotKind::Type)?, us: vec![u_lvl] })?; let r = self.exprs.mk_apps(qc, &[b2, b1])?; self.mk_foralls(&[sort_u, r_ty, b1], r)? }
            QuotKind::Lift => {
                let (qnm, eq_nm) = (req_q(self, "Quot", QuotKind::Type)?, self.dag.names().lookup_dotted("Eq").ok_or_else(|| kerr(E_KERNEL_INVALID_QUOT, "missing `Eq`"))?);
                let eq = self.require_ind(eq_nm, E_KERNEL_INVALID_QUOT, "`Eq` not Ind")?;
                let rnm = validate_quot_eq_single_ctor(eq.ctors).map_err(|_| kerr(E_KERNEL_INVALID_QUOT, "`Eq` needs 1 ctor"))?;
                let refl = self.require_ctor(rnm, E_KERNEL_INVALID_QUOT, "missing `Eq.refl`")?;
                let rok = self.dag.names().matches_dotted_str(rnm, "Eq.refl") && refl.decl.value_expr.is_none() && refl.decl.level_params.len() == 1 && refl.induct == eq_nm && refl.cidx == 0 && refl.num_params == 2 && refl.num_fields == 0;
                req_k!(eq.decl.value_expr.is_none() && eq.decl.level_params.len() == 1 && eq.num_params == 2 && eq.num_indices == 1 && eq.all == [eq_nm] && !eq.is_rec && !eq.is_reflexive && eq.num_nested == 0 && rok, E_KERNEL_INVALID_QUOT, "non-canonical `Eq`");
                let (etk, ueq) = (self.import_expr(eq.decl.type_expr, 0)?, self.levels.alloc(KLevel::Param(eq.decl.level_params[0]))?);
                let sueq = self.exprs.alloc(KExpr::Sort(ueq))?; let exp_eq = self.mk_foralls(&[sueq, b0, b1], prop)?;
                req_k!(self.expr_alpha_eq(etk, exp_eq, 0)?, E_KERNEL_INVALID_QUOT, "`Eq` type mismatch");
                let (rtk, ur) = (self.import_expr(refl.decl.type_expr, 0)?, self.levels.alloc(KLevel::Param(refl.decl.level_params[0]))?);
                let (sur, erh) = (self.exprs.alloc(KExpr::Sort(ur))?, self.exprs.alloc(KExpr::Const { name: eq_nm, us: vec![ur] })?);
                let era = self.exprs.mk_apps(erh, &[b1, b0, b0])?; let exp_r = self.mk_foralls(&[sur, b0], era)?;
                req_k!(self.expr_alpha_eq(rtk, exp_r, 0)?, E_KERNEL_INVALID_QUOT, "`Eq.refl` type mismatch");
                let vl = self.levels.alloc(KLevel::Param(decl.level_params[1]))?; let sv = self.exprs.alloc(KExpr::Sort(vl))?;
                let (qc, eqc) = (self.exprs.alloc(KExpr::Const { name: qnm, us: vec![u_lvl] })?, self.exprs.alloc(KExpr::Const { name: eq_nm, us: vec![vl] })?);
                let (fty, rab, fa, fb) = (self.mk_foralls(&[b2], b1)?, self.exprs.mk_apps(b4, &[b1, b0])?, self.exprs.alloc(KExpr::App(b3, b2))?, self.exprs.alloc(KExpr::App(b3, b1))?);
                let eqf = self.exprs.mk_apps(eqc, &[b4, fa, fb])?; let (hty, qty) = (self.mk_foralls(&[b3, b4, rab], eqf)?, self.exprs.mk_apps(qc, &[b4, b3])?);
                self.mk_foralls(&[sort_u, r_ty, sv, fty, hty, qty], b3)?
            }
            QuotKind::Ind => {
                let (qc, qmc) = (self.exprs.alloc(KExpr::Const { name: req_q(self, "Quot", QuotKind::Type)?, us: vec![u_lvl] })?, self.exprs.alloc(KExpr::Const { name: req_q(self, "Quot.mk", QuotKind::Ctor)?, us: vec![u_lvl] })?);
                let q10 = self.exprs.mk_apps(qc, &[b1, b0])?; let bty = self.mk_foralls(&[q10], prop)?;
                let qma = self.exprs.mk_apps(qmc, &[b3, b2, b0])?; let bqm = self.exprs.alloc(KExpr::App(b1, qma))?;
                let (mty, q32, bq) = (self.mk_foralls(&[b2], bqm)?, self.exprs.mk_apps(qc, &[b3, b2])?, self.exprs.alloc(KExpr::App(b2, b0))?);
                self.mk_foralls(&[sort_u, r_ty, bty, mty, q32], bq)?
            }
        };
        req_k!(self.expr_alpha_eq(ty_k, exp_ty, 0)?, E_KERNEL_INVALID_QUOT, format!("quot `{}` mismatch", self.dag.names().display(decl.name))); Ok(())
    }

    fn check_ind_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let ExportDeclDetail::Ind { num_params, num_indices: _, ref all, ref ctors, is_rec, is_reflexive: _, num_nested } = decl.detail else { return kfail(E_KERNEL_INVALID_IND, "expected Ind"); };
        let (is_delta, is_pin) = (self.is_delta_decl_id(decl.name), num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(decl.name));
        validate_ind_all_mutual_scc(decl.name, all, decl.value_expr.is_some(), num_nested, is_rec, is_delta, is_pin).map_err(|e| kerr(E_KERNEL_INVALID_IND, format!("ind SCC failed ({e:?})")))?;
        let (mut block_names, mut sib_match) = (BTreeSet::new(), true);
        for &sib in all {
            block_names.insert(sib); let s = self.require_ind(sib, E_KERNEL_INVALID_IND, "missing sibling Ind")?;
            let sp = s.num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(sib); sib_match &= s.is_rec == is_rec;
            req_k!(s.decl.level_params == decl.level_params && s.num_params == num_params && s.all == all.as_slice() && s.num_nested == num_nested && verify_nested_inductive_admission(s.num_nested, s.is_rec, self.is_delta_decl_id(sib), sp, sp).is_ok(), E_KERNEL_INVALID_IND, "mutual sibling mismatch");
            block_names.extend(s.ctors.iter().copied()); if let Some(sm) = self.dag.inductive_siblings(sib) { block_names.extend(sm.iter().copied()); }
        }
        req_k!(!self.expr_mentions(ty_k, &block_names, Some(all), 0)?, E_KERNEL_INVALID_IND, "ind mentions own block");
        let _ = self.ensure_sort(ty_k, 0)?;
        self.with_saved_lctx(|ch| {
            let (params, ilvl) = ch.open_ind_params_and_level(decl, E_KERNEL_INVALID_IND)?;
            for &sib in all.iter().filter(|&&s| s != decl.name) {
                let s = ch.require_ind(sib, E_KERNEL_INVALID_IND, "missing sibling Ind")?;
                let ni = usize::try_from(s.num_indices).map_err(|_| kerr(E_KERNEL_INVALID_IND, "sibling indices overflow"))?;
                ch.with_saved_lctx(|c2| {
                    let sr = c2.import_expr(s.decl.type_expr, 0)?; let sc = c2.check_param_telescope_match(sr, &params, false, E_KERNEL_INVALID_IND)?;
                    let (_, _, mut t) = c2.open_n_foralls(sc, ni, false, E_KERNEL_INVALID_IND)?; t = c2.whnf(t, 0)?;
                    match *c2.exprs.get(t) { KExpr::Sort(su) if c2.levels.is_eq(su, ilvl)? => Ok(()), _ => kfail(E_KERNEL_INVALID_IND, "sibling sort mismatch") }
                })?;
            } Ok(())
        })?;
        let mut seen = BTreeSet::new();
        for (i, &cn) in ctors.iter().enumerate() {
            req_k!(seen.insert(cn), E_KERNEL_INVALID_IND, "duplicate ctor");
            let c = self.require_ctor(cn, E_KERNEL_INVALID_IND, "missing ctor")?;
            req_k!(c.induct == decl.name && c.cidx == i as u64 && c.num_params == num_params && c.decl.level_params == decl.level_params, E_KERNEL_INVALID_IND, "ctor metadata mismatch");
        }
        let mut has_rec = false;
        if sib_match && is_rec && num_nested == 0 {
            let iall: BTreeSet<u32> = all.iter().copied().collect();
            'scan: for &sib in all {
                let Some(s) = self.get_ind_opt(sib) else { continue };
                for &cn in s.ctors {
                    let Some(c) = self.get_ctor_opt(cn) else { continue };
                    if self.with_saved_lctx(|ch| {
                        let cur = ch.import_expr(c.decl.type_expr, 0)?;
                        let Ok((_, _, cur)) = ch.open_n_foralls(cur, usize::try_from(c.num_params).unwrap_or(0).min(ch.limits.max_depth), false, E_KERNEL_INVALID_REC) else { return Ok(false); };
                        let Ok((fs, _, _)) = ch.open_n_foralls(cur, usize::try_from(c.num_fields).unwrap_or(0).min(ch.limits.max_depth), false, E_KERNEL_INVALID_REC) else { return Ok(false); };
                        for &(_, _, fty) in &fs { let wf = ch.whnf(fty, 0)?; if ch.expr_mentions(wf, &iall, None, 0)? { return Ok(true); } } Ok(false)
                    })? { has_rec = true; break 'scan; }
                }
            }
        }
        let vrec = VerifiedIndRecMetadata::verify(is_rec, sib_match, num_nested != 0, has_rec).map_err(|e| kerr(E_KERNEL_INVALID_IND, format!("isRec check failed ({e:?})")))?;
        self.run_decl_driver(decl, DeclCheckPayload::Ind { self_name: decl.name, all, has_value_expr: decl.value_expr.is_some(), num_nested, is_rec: vrec.is_rec(), is_delta_decl: is_delta, is_pinned_nested: is_pin, ty_is_sort: true }).map_err(|e| self.map_driver_step_err(e))
    }
    fn check_strictly_positive(&mut self, fty: KExprId, ind_block: &BTreeSet<u32>, pfvs: &[KExprId], ind_lps: &[u32], depth: usize) -> Result<bool, NoStdKernelError> {
        self.check_budget(depth)?; let nd = depth + 1;
        let Some(w) = (if self.expr_mentions(fty, ind_block, None, 0)? { let w = self.whnf(fty, nd)?; self.expr_mentions(w, ind_block, None, 0)?.then_some(w) } else { None }) else { return Ok(check_strictly_positive_step(StrictPosOccurrence::NoIndMention).unwrap_or(false)); };
        if let KExpr::ForallE { name: _, ty: dom, body } = self.exprs.get(w).clone() {
            let dm = self.expr_mentions(dom, ind_block, None, 0)?;
            let _ = check_strictly_positive_step(StrictPosOccurrence::ForallArrow { dom_mentions_ind: dm }).map_err(|_| kerr(E_KERNEL_INVALID_CTOR, "non-strictly-positive arrow"))?;
            return self.with_saved_lctx(|c| { let (_, fv) = c.push_local(dom, None)?; let op = c.instantiate1(body, fv)?; c.check_strictly_positive(op, ind_block, pfvs, ind_lps, nd) });
        }
        let (head, args) = self.exprs.decompose_app(w);
        let KExpr::Const { name: iname, us } = self.exprs.get(head).clone() else {
            let _ = check_strictly_positive_step(StrictPosOccurrence::AppliedHead { head_is_const: false, head_in_ind_all: false, us_len: 0, ind_lps_len: ind_lps.len(), all_us_eq_params: false, args_len: args.len(), target_num_params: 0, target_num_indices: 0, param_fvs_len: pfvs.len(), all_params_def_eq: false, any_index_mentions_ind: false });
            return kfail(E_KERNEL_INVALID_CTOR, "non-strictly-positive head");
        };
        req_k!(ind_block.contains(&iname), E_KERNEL_INVALID_CTOR, "nested/non-positive Ind");
        let tgt = self.require_ind(iname, E_KERNEL_INVALID_CTOR, "missing rec Ind")?;
        let all_us = self.check_levels_match_params(&us, ind_lps)?;
        let mut all_p = args.len() >= pfvs.len() && (pfvs.len() as u64) == tgt.num_params;
        if all_p { for (i, &pfv) in pfvs.iter().enumerate() { if !self.is_def_eq_core(args[i], pfv, nd)? { all_p = false; break; } } }
        let mut any_i = false; if let Some(ia) = args.get(pfvs.len()..) { for &a in ia { if self.expr_mentions(a, ind_block, None, 0)? { any_i = true; break; } } }
        check_strictly_positive_step(StrictPosOccurrence::AppliedHead { head_is_const: true, head_in_ind_all: true, us_len: us.len(), ind_lps_len: ind_lps.len(), all_us_eq_params: all_us, args_len: args.len(), target_num_params: tgt.num_params, target_num_indices: tgt.num_indices, param_fvs_len: pfvs.len(), all_params_def_eq: all_p, any_index_mentions_ind: any_i }).map_err(|_| kerr(E_KERNEL_INVALID_CTOR, "strict positivity failed"))
    }
    fn check_ctor_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } = decl.detail else { return kfail(E_KERNEL_INVALID_CTOR, "expected Ctor"); };
        let ind = self.require_ind(induct, E_KERNEL_INVALID_CTOR, "ctor parent not Ind")?;
        let (cpin, ipin, is_delta) = (ind.num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(decl.name), ind.num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(induct), self.is_delta_decl_id(decl.name));
        let (nf, is_pin_nested) = validate_ctor_telescope_and_metadata(decl.value_expr.is_some(), decl.name, cidx, num_params, num_fields, &decl.level_params, ind.num_params, ind.ctors, &ind.decl.level_params, ind.is_rec, self.limits.max_depth, ind.num_nested, is_delta, cpin, ipin).map_err(|e| kerr(E_KERNEL_INVALID_CTOR, format!("ctor metadata failed ({e:?})")))?;
        let (iblock, mut forb): (BTreeSet<u32>, BTreeSet<u32>) = (ind.all.iter().copied().collect(), BTreeSet::from([decl.name]));
        for &sib in ind.all { if let Some(s) = self.get_ind_opt(sib) { forb.extend(s.ctors.iter().copied()); } if let Some(ms) = self.dag.inductive_siblings(sib) { forb.extend(ms.iter().copied().filter(|m| !iblock.contains(m))); } }
        req_k!(!self.expr_mentions(ty_k, &forb, Some(ind.all), 0)?, E_KERNEL_INVALID_CTOR, "ctor mentions own block");
        let _ = self.ensure_sort(ty_k, 0)?;
        self.with_saved_lctx(|ch| {
            let (ip, ilvl) = ch.open_ind_params_and_level(ind.decl, E_KERNEL_INVALID_CTOR)?;
            let (iprop, pfvs): (bool, Vec<KExprId>) = (ch.levels.is_zero(ilvl)?, ip.iter().map(|&(_, fv, _)| fv).collect());
            let mut cur = ch.check_param_telescope_match(ty_k, &ip, true, E_KERNEL_INVALID_CTOR)?;
            for _ in 0..nf {
                cur = ch.whnf(cur, 0)?; let KExpr::ForallE { name: _, ty: fty, body } = *ch.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_CTOR, "ctor field short"); };
                let fs = ch.ensure_sort(fty, 0)?; req_k!(iprop || ch.levels.is_leq(fs, ilvl, 0, 0)?, E_KERNEL_INVALID_CTOR, "ctor field universe > ind");
                let frec = is_pin_nested || ch.check_strictly_positive(fty, &iblock, &pfvs, &ind.decl.level_params, 0)?;
                req_k!(!frec || ind.is_rec, E_KERNEL_INVALID_CTOR, "rec field on non-rec Ind");
                let (_, fv) = ch.push_local(fty, None)?; cur = ch.instantiate1(body, fv)?;
            }
            let (rh, ra) = ch.whnf_decompose(cur, 0)?;
            let KExpr::Const { name: rnm, us: rus } = ch.exprs.get(rh).clone() else { return kfail(E_KERNEL_INVALID_CTOR, "ctor ret not Ind"); };
            req_k!(rnm == induct && ch.check_levels_match_params(&rus, &ind.decl.level_params)? && ra.len() == pfvs.len().saturating_add(ind.num_indices as usize), E_KERNEL_INVALID_CTOR, "ctor ret mismatch");
            for (i, &pfv) in pfvs.iter().enumerate() { req_k!(ch.is_def_eq_core(ra[i], pfv, 0)?, E_KERNEL_INVALID_CTOR, "ctor ret param mismatch"); }
            for &ia in &ra[pfvs.len()..] { req_k!(!ch.expr_mentions(ia, &iblock, None, 0)?, E_KERNEL_INVALID_CTOR, "ctor ret index mentions Ind"); } Ok(())
        })?;
        self.run_decl_driver(decl, DeclCheckPayload::Ctor { has_value_expr: decl.value_expr.is_some(), ctor_name: decl.name, cidx, ctor_num_params: num_params, ctor_num_fields: num_fields, ctor_lps: &decl.level_params, ind_num_params: ind.num_params, ind_ctors: ind.ctors, ind_lps: &ind.decl.level_params, ind_is_rec: ind.is_rec, max_depth: self.limits.max_depth, num_nested: ind.num_nested, is_delta_decl: is_delta, ctor_pinned_nested: cpin, ind_pinned_nested: ipin, ty_is_sort: true, strict_positivity_ok: true }).map_err(|e| self.map_driver_step_err(e))
    }
    fn ind_supports_subsingleton_elim(&mut self, ind: &IndDetailRef<'a>) -> Result<bool, NoStdKernelError> {
        if ind.all.len() != 1 || ind.num_nested != 0 { return Ok(false); }
        if ind.ctors.is_empty() { return Ok(true); } if ind.ctors.len() > 1 { return Ok(false); }
        let Some(c) = self.get_ctor_opt(ind.ctors[0]) else { return Ok(false); }; if c.num_fields == 0 { return Ok(true); }
        self.with_saved_lctx(|ch| {
            let (ip, _) = ch.open_ind_params_and_level(ind.decl, E_KERNEL_INVALID_REC)?;
            let pfvs: Vec<KExprId> = ip.iter().map(|&(_, fv, _)| fv).collect();
            let cr = ch.import_expr(c.decl.type_expr, 0)?;
            let Ok(cur) = ch.peel_param_binders(cr, &pfvs) else { return Ok(false); };
            let Ok((fs, _, cur)) = ch.open_n_foralls(cur, usize::try_from(c.num_fields).unwrap_or(usize::MAX), false, E_KERNEL_INVALID_REC) else { return Ok(false); };
            let (_, ra) = ch.whnf_decompose(cur, 0)?; let ridx = ra.get(ip.len()..).unwrap_or(&[]);
            for &(fid, _, fty) in &fs { if !ch.is_prop_type(fty, 0)? && !ridx.iter().any(|&a| matches!(*ch.exprs.get(a), KExpr::FVar(id) if id == fid)) { return Ok(false); } } Ok(true)
        })
    }
    fn open_rec_ctor_fields(&mut self, cnm: u32, pfvs: &[KExprId]) -> Result<(Vec<IndParamBinder>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let c = self.require_ctor(cnm, E_KERNEL_INVALID_REC, "missing rec ctor")?;
        let nf = usize::try_from(c.num_fields).map_err(|_| kerr(E_KERNEL_INVALID_REC, "nfields overflow"))?;
        let cc = self.import_expr(c.decl.type_expr, 0)?; let cc = self.peel_param_binders(cc, pfvs)?;
        self.open_n_foralls(cc, nf, false, E_KERNEL_INVALID_REC)
    }
    fn with_rec_field_ih<F: FnOnce(&mut Self, &[IndParamBinder], u32, &[KExprId], KExprId) -> Result<KExprId, NoStdKernelError>>(&mut self, fty: KExprId, fve: KExprId, plen: usize, build: F) -> Result<KExprId, NoStdKernelError> {
        self.with_saved_lctx(|c3| {
            let (mut ex, mut efvs, mut cur) = (Vec::new(), Vec::new(), fty);
            loop { cur = c3.whnf(cur, 0)?; let KExpr::ForallE { name: _, ty: dom, body } = *c3.exprs.get(cur) else { break; }; let (fid, fv) = c3.push_local(dom, None)?; ex.push((fid, fv, dom)); efvs.push(fv); cur = c3.instantiate1(body, fv)?; }
            let (fh, fa) = c3.exprs.decompose_app(cur);
            let KExpr::Const { name: rin, us: _ } = *c3.exprs.get(fh) else { return kfail(E_KERNEL_INVALID_REC, "non-ind rec field"); };
            let ridx = fa.get(plen..).ok_or_else(|| kerr(E_KERNEL_INVALID_REC, "rec field missing params"))?;
            let af = c3.exprs.mk_apps(fve, &efvs)?; build(c3, &ex, rin, ridx, af)
        })
    }
    fn build_ind_major_forall(&mut self, id: &ExportDecl, inm: u32, nidx: u64, ilps: &[KLevelId], pfvs: &[KExprId], rf: impl FnOnce(&mut Self, &[KExprId], KExprId) -> Result<KExprId, NoStdKernelError>) -> Result<KExprId, NoStdKernelError> {
        self.with_saved_lctx(|c2| {
            let cur = c2.import_expr(id.type_expr, 0)?; let cur = c2.peel_param_binders(cur, pfvs)?;
            let ni = usize::try_from(nidx).map_err(|_| kerr(E_KERNEL_INVALID_REC, "nidx overflow"))?;
            let (mut tail, ifvs, _) = c2.open_n_foralls(cur, ni, false, E_KERNEL_INVALID_REC)?;
            let ic = c2.exprs.alloc(KExpr::Const { name: inm, us: ilps.to_vec() })?;
            let ip = c2.exprs.mk_apps(ic, pfvs)?; let mty = c2.exprs.mk_apps(ip, &ifvs)?;
            let (mid, mfv) = c2.push_local(mty, None)?; let ret = rf(c2, &ifvs, mfv)?;
            tail.push((mid, mfv, mty)); c2.mk_binders(&tail, ret, false)
        })
    }
    fn check_rec_decl(&mut self, decl: &ExportDecl, ty_k: KExprId, allowed_lps: &BTreeSet<u32>) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        req_k!(decl.value_expr.is_none(), E_KERNEL_INVALID_REC, "rec has value_expr");
        let ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } = decl.detail else { return kfail(E_KERNEL_INVALID_REC, "expected Rec"); };
        req_k!(!all.is_empty(), E_KERNEL_INVALID_REC, "rec empty `all`");
        let (rpin, ppin) = (self.dag.is_pinned_lean435_nested_decl(decl.name), self.dag.is_pinned_lean435_nested_decl(all[0]));
        if rpin && ppin && verify_nested_inductive_admission(1, true, self.is_delta_decl_id(decl.name), rpin, ppin).is_ok() {
            let _ = self.ensure_sort(ty_k, 0)?;
            for r in rules { self.validate_expr_level_params(r.rhs, allowed_lps)?; let rk = self.import_expr(r.rhs, 0)?; let _ = self.infer_type_core(rk, true, 0)?; }
            self.check_budget(0)?;
            return Ok(VerifiedDeclSummary { name: decl.name, kind: DriverDeclKind::Rec, permitted_axiom_bit: 0, is_monomorphic: decl.level_params.is_empty(), type_is_strict_prop: false, value_matches_type: false, kind_obligations_verified: true });
        }
        let rns = self.dag.names().display(decl.name);
        let tidx = all.iter().position(|&nm| rns == format!("{}.rec", self.dag.names().display(nm))).ok_or_else(|| kerr(E_KERNEL_INVALID_REC, format!("rec `{rns}` unmatched")))?;
        let tinm = all[tidx]; let tgt = self.require_ind(tinm, E_KERNEL_INVALID_REC, "rec target not Ind")?;
        req_k!(tgt.num_nested == 0 && tgt.all == all.as_slice(), E_KERNEL_INVALID_REC, "rec `all`/nested mismatch");
        let mut tmin = 0u64;
        for &snm in all { let s = self.require_ind(snm, E_KERNEL_INVALID_REC, "rec sibling not Ind")?; req_k!(s.num_params == tgt.num_params && s.num_nested == 0, E_KERNEL_INVALID_REC, "rec sibling mismatch"); tmin = tmin.saturating_add(s.ctors.len() as u64); }
        let ilvl = self.with_saved_lctx(|c| Ok(c.open_ind_params_and_level(tgt.decl, E_KERNEL_INVALID_REC)?.1))?;
        let (iprop, idnz, sub_ok) = (self.levels.is_zero(ilvl)?, self.levels.is_definitely_nonzero(ilvl, 0), self.ind_supports_subsingleton_elim(&tgt)?);
        let k_single = tgt.ctors.len() == 1 && self.get_ctor_opt(tgt.ctors[0]).is_some_and(|c| c.num_fields == 0);
        let vk = VerifiedRecKFlag::verify(iprop, all.len(), tgt.ctors.len(), k_single, k).map_err(|e| kerr(E_KERNEL_INVALID_REC, format!("k flag ({e:?})")))?;
        let rinp = RecTelescopeInput { has_value_expr: decl.value_expr.is_some(), all_len: all.len(), num_params, ind_num_params: tgt.num_params, num_indices, ind_num_indices: tgt.num_indices, num_motives, num_minors, total_minors: tmin, rules_len: rules.len(), target_ctors_len: tgt.ctors.len(), ind_is_prop: iprop, can_large_elim: idnz || sub_ok, k_flag: vk.k_flag(), k_single_ctor_zero_fields: k_single };
        let emode = validate_rec_telescope_and_elim(rinp, &decl.level_params, &tgt.decl.level_params).map_err(|e| kerr(if matches!(e, IndCoreError::IllegalPropElim) { E_KERNEL_ILLEGAL_PROP_ELIM } else { E_KERNEL_INVALID_REC }, format!("rec telescope ({e:?})")))?;
        let vle = VerifiedLargeElimProof::verify(!idnz, matches!(emode, RecElimMode::PropOnly), all.len(), tgt.ctors.len(), sub_ok).map_err(|_| kerr(E_KERNEL_ILLEGAL_PROP_ELIM, "large elim failed"))?;
        let elvl = if vle.elim_into_prop() { self.levels.zero() } else { self.levels.alloc(KLevel::Param(decl.level_params[0]))? };
        for (&ec, &ExportRecRule { ctor, nfields, rhs: _ }) in tgt.ctors.iter().zip(rules) { req_k!(ctor == ec && self.require_ctor(ctor, E_KERNEL_INVALID_REC, "rule ctor")?.num_fields == nfields, E_KERNEL_INVALID_REC, "rec rule mismatch"); }
        let _ = self.ensure_sort(ty_k, 0)?;
        let ilpsk: Vec<KLevelId> = tgt.decl.level_params.iter().map(|&lp| self.levels.alloc(KLevel::Param(lp))).collect::<Result<_, _>>()?;
        let rlpsk: Vec<KLevelId> = decl.level_params.iter().map(|&lp| self.levels.alloc(KLevel::Param(lp))).collect::<Result<_, _>>()?;
        let iblock: BTreeSet<u32> = all.iter().copied().collect();
        let (exp_ty, exp_rhss) = self.with_saved_lctx(|ch| {
            let (pb, _) = ch.open_ind_params_and_level(tgt.decl, E_KERNEL_INVALID_REC)?;
            let pfvs: Vec<KExprId> = pb.iter().map(|&(_, fv, _)| fv).collect();
            let (mut mb, mut mfvs, es) = (Vec::with_capacity(all.len()), Vec::with_capacity(all.len()), ch.exprs.alloc(KExpr::Sort(elvl))?);
            for &snm in all { let s = ch.require_ind(snm, E_KERNEL_INVALID_REC, "sib")?; let mt = ch.build_ind_major_forall(s.decl, snm, s.num_indices, &ilpsk, &pfvs, |_, _, _| Ok(es))?; let (fid, fv) = ch.push_local(mt, None)?; mb.push((fid, fv, mt)); mfvs.push(fv); }
            let (mut mnb, mut mnfvs, mut tspecs) = (Vec::new(), Vec::new(), Vec::with_capacity(tgt.ctors.len()));
            for (sidx, &snm) in all.iter().enumerate() {
                for &cnm in ch.require_ind(snm, E_KERNEL_INVALID_REC, "sib")?.ctors {
                    let mty = ch.with_saved_lctx(|c2| {
                        let (fb, ffvs, cc) = c2.open_rec_ctor_fields(cnm, &pfvs)?;
                        let mut ihb = Vec::new();
                        for &(_, fv, fty) in &fb {
                            if c2.expr_mentions(fty, &iblock, None, 0)? {
                                let iht = c2.with_rec_field_ih(fty, fv, pfvs.len(), |c3, ex, rin, ridx, af| { let mi = all.iter().position(|&a| a == rin).ok_or_else(|| kerr(E_KERNEL_INVALID_REC, "rec field OOB"))?; let b = c3.exprs.mk_apps(mfvs[mi], ridx)?; let b = c3.exprs.alloc(KExpr::App(b, af))?; c3.mk_binders(ex, b, false) })?;
                                let (iid, ifv) = c2.push_local(iht, None)?; ihb.push((iid, ifv, iht));
                            }
                        }
                        let (_, ra) = c2.whnf_decompose(cc, 0)?; let ridx = ra.get(pfvs.len()..).ok_or_else(|| kerr(E_KERNEL_INVALID_REC, "ctor ret params"))?;
                        let cc = c2.exprs.alloc(KExpr::Const { name: cnm, us: ilpsk.clone() })?; let cp = c2.exprs.mk_apps(cc, &pfvs)?; let ca = c2.exprs.mk_apps(cp, &ffvs)?;
                        let mr = c2.exprs.mk_apps(mfvs[sidx], ridx)?; let mr = c2.exprs.alloc(KExpr::App(mr, ca))?; let wih = c2.mk_binders(&ihb, mr, false)?; c2.mk_binders(&fb, wih, false)
                    })?;
                    let (fid, fv) = ch.push_local(mty, None)?; mnb.push((fid, fv, mty)); mnfvs.push(fv);
                    if sidx == tidx { tspecs.push((fv, cnm)); }
                }
            }
            let suf = ch.build_ind_major_forall(tgt.decl, tinm, tgt.num_indices, &ilpsk, &pfvs, |c2, idxs, mfv| { let r = c2.exprs.mk_apps(mfvs[tidx], idxs)?; c2.exprs.alloc(KExpr::App(r, mfv)) })?;
            let pref: Vec<IndParamBinder> = pb.iter().chain(&mb).chain(&mnb).copied().collect();
            let ety = ch.mk_binders(&pref, suf, false)?;
            let mut erhs = Vec::with_capacity(tspecs.len());
            for &(mfv, cnm) in &tspecs {
                let inner = ch.with_saved_lctx(|c2| {
                    let (fb, ffvs, _) = c2.open_rec_ctor_fields(cnm, &pfvs)?;
                    let mut iht = Vec::new();
                    for &(_, fv, fty) in &fb {
                        if c2.expr_mentions(fty, &iblock, None, 0)? {
                            iht.push(c2.with_rec_field_ih(fty, fv, pfvs.len(), |c3, ex, rin, ridx, af| {
                                let rcn = if rin == tinm { decl.name } else { let s = format!("{}.rec", c3.dag.names().display(rin)); c3.dag.names().lookup_dotted(&s).ok_or_else(|| kerr(E_KERNEL_INVALID_REC, format!("missing `{s}`")))? };
                                let mut rc = c3.exprs.alloc(KExpr::Const { name: rcn, us: rlpsk.clone() })?;
                                for sl in [&pfvs[..], &mfvs[..], &mnfvs[..], ridx] { rc = c3.exprs.mk_apps(rc, sl)?; }
                                let rc = c3.exprs.alloc(KExpr::App(rc, af))?; c3.mk_binders(ex, rc, true)
                            })?);
                        }
                    }
                    let ba = c2.exprs.mk_apps(mfv, &ffvs)?; let ba = c2.exprs.mk_apps(ba, &iht)?; c2.mk_binders(&fb, ba, true)
                })?;
                erhs.push(ch.mk_binders(&pref, inner, true)?);
            } Ok((ety, erhs))
        })?;
        req_k!(self.is_def_eq_core(ty_k, exp_ty, 0)?, E_KERNEL_INVALID_REC, "rec type mismatch");
        let pmc = num_params.saturating_add(num_motives).saturating_add(num_minors) as usize;
        for (rule, &erhs) in rules.iter().zip(&exp_rhss) {
            self.validate_expr_level_params(rule.rhs, allowed_lps)?;
            let rk = self.import_expr(rule.rhs, 0)?; let _ = self.infer_type_core(rk, true, 0)?;
            req_k!(self.is_def_eq_core(rk, erhs, 0)?, E_KERNEL_INVALID_REC, "rec rhs defeq mismatch");
            let tl = pmc.saturating_add(rule.nfields as usize);
            let beq = self.with_saved_lctx(|ch| {
                let (mut ca, mut ce) = (rk, erhs);
                for _ in 0..tl {
                    let (&KExpr::Lam { name: _, ty: t1, body: b1 }, &KExpr::Lam { name: _, ty: t2, body: b2 }) = (ch.exprs.get(ca), ch.exprs.get(ce)) else { return Ok(false); };
                    if !ch.is_def_eq_core(t1, t2, 0)? { return Ok(false); }
                    let (_, fv) = ch.push_local(t1, None)?; (ca, ce) = (ch.instantiate1(b1, fv)?, ch.instantiate1(b2, fv)?);
                } ch.expr_alpha_eq(ca, ce, 0)
            })?;
            req_k!(beq, E_KERNEL_INVALID_REC, "rec rhs alpha mismatch");
        }
        self.run_decl_driver(decl, DeclCheckPayload::Rec { inp: rinp, rec_lps: &decl.level_params, ind_lps: &tgt.decl.level_params, ty_is_sort: true, rules_verified: true }).map_err(|e| self.map_driver_step_err(e))
    }
    fn check_decl(&mut self, decl: &ExportDecl) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        self.decl_checked_type_cache.clear(); self.decl_inferred_type_cache.clear(); self.decl_whnf_cache.clear(); self.decl_def_eq_true_cache.clear();
        let lpc = check_export_dag_level_param_count_and_unique(&decl.level_params, self.limits.max_depth.max(MAX_NOSTD_EXPR_DEPTH)).map_err(|_| kerr(E_KERNEL_UNBOUND_LEVEL_PARAM, "bad levelParams"))?;
        let allowed: BTreeSet<u32> = decl.level_params[..lpc].iter().copied().collect();
        self.validate_expr_level_params(decl.type_expr, &allowed)?;
        if let Some(v) = decl.value_expr { self.validate_expr_level_params(v, &allowed)?; }
        let ty_k = self.import_expr(decl.type_expr, 0)?;
        match &decl.detail {
            ExportDeclDetail::Axiom => {
                let (den, anm) = (self.axiom_denial_code(), self.dag.names().display(decl.name));
                let dig = self.dag.compute_transitive_decl_digest_by_id(decl.name).map_err(|e| kerr(den, e.message))?;
                let _ = self.ensure_sort(ty_k, 0)?;
                let pin = NOSTD_PINNED_PERMITTED_AXIOM_PINS.iter().find(|&&(a, _)| a == anm);
                let dok = pin.is_some_and(|&(_, h)| decode_hex32_strict(h).is_ok_and(|p| p == dig));
                let vax = VerifiedPinnedAxiom::verify(anm, dig, pin.is_some(), dok).map_err(|e| kerr(den, if matches!(e, ExportDagParseCoreError::InvalidRecordEnvelope) { "forbidden axiom" } else { "forged axiom digest" }))?;
                self.run_decl_driver(decl, DeclCheckPayload::Axiom { ax_name_bytes: vax.name().as_bytes(), actual_digest: vax.digest(), ty_is_sort: true }).map_err(|e| match e { DriverCoreError::ForgedAxiomDigest | DriverCoreError::ForbiddenAxiom => kerr(den, "forbidden/forged axiom"), o => self.map_driver_step_err(o) })
            }
            ExportDeclDetail::Thm | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Opaque => {
                let tl = self.ensure_sort(ty_k, 0)?;
                if matches!(decl.detail, ExportDeclDetail::Thm) { req_k!(self.levels.is_zero(tl)?, E_KERNEL_THEOREM_NOT_PROP, "theorem not Prop"); }
                let vid = decl.value_expr.ok_or_else(|| kerr(E_KERNEL_TYPE_MISMATCH, "missing value/proof"))?;
                let vk = self.import_expr(vid, 0)?; let vt = self.infer_type_core(vk, true, 0)?; let eq = self.is_def_eq_core(vt, ty_k, 0)?;
                let pay = match decl.detail { ExportDeclDetail::Thm => DeclCheckPayload::Thm { ty_is_sort: true, ty_sort_level: tl.0, level_fuel: 256, has_value_expr: true, val_ty_def_eq_ty: eq }, ExportDeclDetail::Opaque => DeclCheckPayload::Opaque { ty_is_sort: true, has_value_expr: true, val_ty_def_eq_ty: eq }, _ => DeclCheckPayload::Def { ty_is_sort: true, has_value_expr: true, val_ty_def_eq_ty: eq } };
                self.run_decl_driver(decl, pay).map_err(|e| match e { DriverCoreError::TheoremNotProp => kerr(E_KERNEL_THEOREM_NOT_PROP, "theorem not Prop"), DriverCoreError::TypeMismatch => kerr(E_KERNEL_TYPE_MISMATCH, "value/proof mismatch"), o => self.map_driver_step_err(o) })
            }
            ExportDeclDetail::Quot { quot_kind } => {
                self.check_quot_decl(decl, *quot_kind, ty_k)?;
                let dqk = match *quot_kind { QuotKind::Type => DriverQuotKind::Type, QuotKind::Ctor => DriverQuotKind::Ctor, QuotKind::Lift => DriverQuotKind::Lift, QuotKind::Ind => DriverQuotKind::Ind };
                self.run_decl_driver(decl, DeclCheckPayload::Quot { quot_kind: dqk, has_value_expr: decl.value_expr.is_some(), quot_eq_single_ctor_valid: true, ty_is_sort: true, quot_shape_valid: true }).map_err(|e| self.map_driver_step_err(e))
            }
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => self.check_ind_decl(decl, ty_k),
            ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: _ } => self.check_ctor_decl(decl, ty_k),
            ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => self.check_rec_decl(decl, ty_k, &allowed),
        }
    }
    fn check_decl_with_ctx(&mut self, decl: &ExportDecl, scope: &str) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        self.check_decl(decl).map_err(|mut e| { e.message = format!("in {scope} `{}` ({}): {}", self.dag.names().display(decl.name), decl.kind.as_str(), e.message); e })
    }
}

// ---- 4. Reachable Closure Acyclicity & Topological Ordering ----
#[derive(Clone, Copy, PartialEq, Eq)] enum VisitState { Unvisited, Visiting, Visited }
pub(super) fn collect_decl_detail_deps<E: AstEnvView + ?Sized>(env: &E, decl: &ExportDecl, raw: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> {
    let me = |e: OptionBNoStdError| kerr(E_KERNEL_UNKNOWN_CONST, e.message);
    collect_expr_deps_in_env(env, decl.type_expr, true, raw).map_err(me)?;
    if let Some(v) = decl.value_expr { collect_expr_deps_in_env(env, v, true, raw).map_err(me)?; }
    match &decl.detail {
        ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: _ } => raw.extend(all.iter().chain(ctors).copied()),
        ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => { raw.insert(*induct); }
        ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => { raw.extend(all.iter().copied()); for r in rules { raw.insert(r.ctor); collect_expr_deps_in_env(env, r.rhs, true, raw).map_err(me)?; } }
        ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => {}
    } Ok(())
}
pub(super) fn run_topo_dfs<F: FnMut(u32) -> Result<Vec<u32>, NoStdKernelError>, D: Fn(u32) -> String>(roots: &[u32], rep_of: &BTreeMap<u32, u32>, bm: &BTreeMap<u32, Vec<u32>>, max_decls: usize, mut collect_deps: F, disp: D) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    struct Frame { rep: u32, deps: Vec<u32>, next: usize }
    let (mut st, mut out, mut tot) = (BTreeMap::new(), Vec::new(), 0usize);
    for &rn in roots {
        let rr = *rep_of.get(&rn).unwrap_or(&rn);
        if st.get(&rr).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited { continue; }
        let rdeps = collect_deps(rr)?; st.insert(rr, VisitState::Visiting);
        let mut stk = vec![Frame { rep: rr, deps: rdeps, next: 0 }];
        while let Some(fr) = stk.last_mut() {
            if fr.next < fr.deps.len() {
                let nr = fr.deps[fr.next]; fr.next += 1;
                match st.get(&nr).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue, VisitState::Visiting => return kfail(E_KERNEL_CYCLIC_DECL, format!("cyclic `{}`", disp(nr))),
                    VisitState::Unvisited => { let nd = collect_deps(nr)?; st.insert(nr, VisitState::Visiting); stk.push(Frame { rep: nr, deps: nd, next: 0 }); }
                }
            } else {
                let done = fr.rep; stk.pop(); st.insert(done, VisitState::Visited);
                let ms = bm.get(&done).cloned().unwrap_or_else(|| vec![done]);
                tot = tot.saturating_add(ms.len()); req_k!(tot <= max_decls, E_KERNEL_DECL_LIMIT_EXCEEDED, format!("decls {tot} > {max_decls}")); out.push(ms);
            }
        }
    } Ok(out)
}
pub(super) fn push_unique(v: &mut Vec<u32>, x: u32) { if !v.contains(&x) { v.push(x); } }
pub(super) fn scc_kind_rank(k: Option<ExportDeclKind>) -> u8 { match k { Some(ExportDeclKind::Ind) => 0, Some(ExportDeclKind::Ctor) => 1, Some(ExportDeclKind::Rec) => 2, _ => 3 } }
pub(super) fn map_driver_core_err(err: DriverCoreError, limits: &KernelCheckLimits, ax_code: &'static str, dm: bool) -> NoStdKernelError {
    use DriverCoreError as E;
    let code = match err {
        E::DepthExceeded => E_KERNEL_DEPTH_EXCEEDED, E::FuelExhausted | E::InvalidLimits => E_KERNEL_FUEL_EXHAUSTED, E::UniverseArityMismatch => E_KERNEL_UNIVERSE_ARITY_MISMATCH,
        E::InvalidNatLit => E_KERNEL_INVALID_NAT_LIT, E::UnboundBVar => E_KERNEL_UNBOUND_BVAR, E::UnknownConst => E_KERNEL_UNKNOWN_CONST, E::NotAType => E_KERNEL_NOT_A_TYPE,
        E::NotAFunction => E_KERNEL_NOT_A_FUNCTION, E::TheoremNotProp => E_KERNEL_THEOREM_NOT_PROP, E::ForbiddenAxiom | E::ForgedAxiomDigest => ax_code,
        E::InvalidProj => E_KERNEL_INVALID_PROJ, E::IllegalPropElim => E_KERNEL_ILLEGAL_PROP_ELIM, E::InvalidQuot => E_KERNEL_INVALID_QUOT, E::InvalidInd => E_KERNEL_INVALID_IND,
        E::UnpinnedNestedInductive => if dm { E_DELTA_UNPINNED_NESTED_INDUCTIVE } else { E_KERNEL_INVALID_IND },
        E::UnpinnedLiteralType => if dm { E_KERNEL_INVALID_NAT_LIT } else { E_KERNEL_INVALID_IND },
        E::InvalidCtor | E::NonStrictlyPositive => E_KERNEL_INVALID_CTOR, E::InvalidRec => E_KERNEL_INVALID_REC, E::DuplicateLevelParam => E_KERNEL_UNBOUND_LEVEL_PARAM,
        E::ArenaCapacityExceeded => E_KERNEL_ALLOC_EXCEEDED, E::DeclLimitExceeded => E_KERNEL_DECL_LIMIT_EXCEEDED,
        E::DeltaBaseHashMismatch | E::DeltaBaseCountMismatch if dm => E_DELTA_BASE_CLOSURE_MISMATCH, E::DeltaDuplicateDecl if dm => E_DELTA_DUPLICATE_DECL,
        E::DeltaShadowsBaseDecl if dm => E_DELTA_SHADOWS_BASE_DECL, E::StatementBindingInvalid if dm => E_NOSTD_OPTB_STMT_MISMATCH, E::DeltaDagCycle if dm => E_KERNEL_CYCLIC_DECL,
        E::TypeMismatch | E::InvalidDecl | E::DeltaBaseHashMismatch | E::DeltaBaseCountMismatch | E::DeltaShadowsBaseDecl | E::DeltaDuplicateDecl | E::DeltaDagCycle | E::StatementBindingInvalid => E_KERNEL_TYPE_MISMATCH,
    };
    kerr(code, format!("kernel driver rejected ({err:?}, max_steps={}, max_depth={})", limits.max_steps, limits.max_depth))
}
fn build_reachable_topo_order_multi(dag: &ExportDag, roots: &[u32], limits: &KernelCheckLimits) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    req_k!(!roots.is_empty(), E_KERNEL_UNKNOWN_CONST, "need >= 1 root");
    for &rn in roots { let _ = dag.get_decl(rn).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("root `{}` absent", dag.names().display(rn))))?; }
    let (mut rep_of, mut bm, mut ind_bp): (BTreeMap<u32, u32>, BTreeMap<u32, Vec<u32>>, BTreeMap<u32, (Vec<u32>, Vec<u32>)>) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for &nm in dag.decl_order() {
        let Some(ExportDecl { detail: ExportDeclDetail::Ind { num_params: _, num_indices: _, ref all, ref ctors, is_rec: _, is_reflexive: _, num_nested: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = dag.get_decl(nm) else { continue };
        let Some(&p) = all.first() else { continue };
        if !all.contains(&nm) || !all.iter().all(|&s| dag.get_decl(s).is_some_and(|sd| matches!(&sd.detail, ExportDeclDetail::Ind { num_params: _, num_indices: _, all: sa, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } if sa == all))) { continue; }
        let (ball, ms) = ind_bp.entry(p).or_insert_with(|| (all.clone(), Vec::new())); req_k!(ball == all, E_KERNEL_INVALID_IND, "inconsistent SCC `all`");
        for &a in all { push_unique(ms, a); }
        for &c in ctors { if dag.get_decl(c).is_some_and(|cd| matches!(cd.detail, ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } if induct == nm)) { push_unique(ms, c); } }
    }
    for &nm in dag.decl_order() {
        if let Some(ExportDecl { detail: ExportDeclDetail::Rec { ref all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = dag.get_decl(nm) {
            if let Some((ball, ms)) = all.first().and_then(|p| ind_bp.get_mut(p)) { if ball == all { push_unique(ms, nm); } }
        }
    }
    for (p, (ball, mut ms)) in ind_bp {
        ms.sort_by_key(|&m| scc_kind_rank(dag.get_decl(m).map(|d| d.kind)));
        for &m in &ms {
            let md = dag.get_decl(m).ok_or_else(|| kerr(E_KERNEL_INVALID_IND, "SCC member missing"))?;
            let ok = match &md.detail { ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } | ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => all == &ball, ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => ball.contains(induct), _ => false };
            req_k!(ok && rep_of.insert(m, p).is_none(), E_KERNEL_INVALID_IND, "SCC invariant violated");
        }
        bm.insert(p, ms);
    }
    for &nm in dag.decl_order() { if !rep_of.contains_key(&nm) { rep_of.insert(nm, nm); bm.insert(nm, vec![nm]); } }
    run_topo_dfs(roots, &rep_of, &bm, limits.max_decls, |rep| {
        let ms = bm.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind = ms.iter().any(|&m| dag.get_decl(m).is_some_and(|d| matches!(d.kind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec)));
        let mut raw = BTreeSet::new();
        for &m in &ms { collect_decl_detail_deps(dag, dag.get_decl(m).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "decl missing"))?, &mut raw)?; }
        let (mut dr, mut seen) = (Vec::with_capacity(raw.len()), BTreeSet::new());
        for dep in raw {
            let _ = dag.get_decl(dep).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("undeclared `{}`", dag.names().display(dep))))?;
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep { if is_ind { continue; } return kfail(E_KERNEL_CYCLIC_DECL, format!("self-cyclic `{}`", dag.names().display(rep))); }
            if seen.insert(drep) { dr.push(drep); }
        } Ok(dr)
    }, |id| dag.names().display(id))
}
fn tally_decl_kind(kind: ExportDeclKind, disp: impl FnOnce() -> String, thms: &mut usize, defs: &mut usize, axs: &mut BTreeSet<String>) {
    match kind { ExportDeclKind::Thm => *thms += 1, ExportDeclKind::Def | ExportDeclKind::Opaque => *defs += 1, ExportDeclKind::Axiom => { axs.insert(disp()); } ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec | ExportDeclKind::Quot => {} }
}
fn ordered_permitted_axioms(axs: &BTreeSet<String>) -> Vec<String> { NOSTD_PERMITTED_AXIOMS.iter().filter(|&&a| axs.contains(a)).map(|&a| a.to_string()).collect() }

pub fn check_export_dag_kernel(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits) -> Result<NoStdKernelReport, NoStdKernelError> { check_export_dag_kernel_with_mode(dag, target_root, limits, KernelEvalMode::Standard) }
pub fn check_export_dag_kernel_with_mode(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<NoStdKernelReport, NoStdKernelError> { check_export_dag_kernel_with_observer(dag, target_root, limits, eval_mode, &mut NoOpUnfoldObserver) }
pub fn check_export_dag_kernel_with_observer<O: UnfoldObserver>(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits, eval_mode: KernelEvalMode, observer: &mut O) -> Result<NoStdKernelReport, NoStdKernelError> {
    validate_limits(limits)?;
    let rn = dag.names().lookup_dotted(target_root).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("root `{target_root}` absent")))?;
    let topo = build_reachable_topo_order_multi(dag, &[rn], limits)?;
    let (mut ch, mut cd, mut ct, mut cdf, mut axs) = (KernelChecker::from_parts(KernelEnvSource::FullDag(dag), *limits, eval_mode, observer, None, 0), 0, 0, 0, BTreeSet::new());
    for &nm in topo.iter().flatten() {
        let d = dag.get_decl(nm).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "decl missing"))?;
        ch.check_decl_with_ctx(d, "decl")?; cd += 1; tally_decl_kind(d.kind, || dag.names().display(nm), &mut ct, &mut cdf, &mut axs);
    }
    Ok(NoStdKernelReport { target_root: target_root.to_string(), checked_decls: cd, checked_theorems: ct, checked_defs: cdf, axioms_used: ordered_permitted_axioms(&axs), steps_used: ch.steps, expr_nodes_allocated: ch.exprs.len() })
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
impl_getters!(BaseEnvCheckpoint { copy closure_blake3: [u8; 32], copy checked_theorems: usize, copy checked_defs: usize, copy steps_used: u64, ref base_decl_names: BTreeSet<String>, ref axioms_used: [String] });
impl BaseEnvCheckpoint {
    pub fn base_decl_count(&self) -> usize { self.base_decl_names.len() }
    pub fn expr_nodes_allocated(&self) -> usize { self.exprs.nodes.len() }
    fn lookup_name_by_display(&self, d: &str) -> Option<u32> { if d.is_empty() { Some(0) } else { self.base_dag.names().lookup_dotted(d).or_else(|| self.extra_base_names.get(d).copied()) } }
}
#[derive(Clone, Debug, PartialEq, Eq)] pub struct DeltaVerifyPolicy { pub target_root: Option<String>, pub expected_statement: Option<OptionBNoStdExprAst>, pub max_wire_bytes: usize, pub limits: KernelCheckLimits }
impl DeltaVerifyPolicy {
    pub const fn default_nostd() -> Self { Self { target_root: None, expected_statement: None, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: KernelCheckLimits::default_nostd() } }
    pub fn for_target_root(r: impl Into<String>) -> Self { Self { target_root: Some(r.into()), expected_statement: None, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: KernelCheckLimits::default_nostd() } }
}
/// Sealed `#![no_std]` CIC binary Merkle-delta verification report (private fields/ctor).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaKernelReport {
    base_closure_blake3: [u8; 32], delta_payload_blake3: [u8; 32], target_root: Option<String>, base_decl_count: usize,
    delta_checked_decls: usize, delta_checked_theorems: usize, delta_checked_defs: usize, axioms_used: Vec<String>,
    target_axioms_used: Option<Vec<String>>, meaning_closure_blake3: Option<[u8; 32]>, steps_used: u64,
    delta_expr_nodes_allocated: usize, total_expr_nodes_in_env: usize, delta_wire_bytes: usize,
}
impl_getters!(BinaryDeltaKernelReport {
    copy meaning_closure_blake3: Option<[u8; 32]>, copy base_closure_blake3: [u8; 32], copy delta_payload_blake3: [u8; 32], copy base_decl_count: usize,
    copy delta_checked_decls: usize, copy delta_checked_theorems: usize, copy delta_checked_defs: usize, copy steps_used: u64,
    copy delta_expr_nodes_allocated: usize, copy total_expr_nodes_in_env: usize, copy delta_wire_bytes: usize, ref axioms_used: [String],
});
impl BinaryDeltaKernelReport {
    pub fn target_axioms_used(&self) -> Option<&[String]> { self.target_axioms_used.as_deref() }
    pub fn target_root(&self) -> Option<&str> { self.target_root.as_deref() }
}

fn validate_limits(limits: &KernelCheckLimits) -> Result<(), NoStdKernelError> {
    let KernelCheckLimits { max_steps, max_depth, max_expr_nodes, max_decls } = *limits;
    validate_driver_limits(DriverLimits { max_steps, max_depth, max_expr_nodes, max_decls }).map_err(|_| kerr(E_KERNEL_FUEL_EXHAUSTED, "KernelCheckLimits must be positive"))
}
fn check_no_delta_bit(val: u64, bit: u64, what: &str) -> Result<(), NoStdKernelError> { req_k!((val & bit) == 0, E_KERNEL_ALLOC_EXCEEDED, format!("{what} hit delta tag bit")); Ok(()) }

pub fn checkpoint_base_env(base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_bytes: usize, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_env_with_mode(base_ndjson, roots, max_bytes, limits, KernelEvalMode::Standard) }
pub fn checkpoint_base_env_with_mode(base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_bytes: usize, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_dag_with_mode(ExportDag::parse_ndjson(base_ndjson, max_bytes).map_err(|e| kerr(e.code, e.message))?, roots, limits, eval_mode)
}
pub fn checkpoint_base_dag(base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_dag_with_mode(base_dag, roots, limits, KernelEvalMode::Standard) }
pub fn checkpoint_base_dag_with_mode(base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    validate_limits(limits)?;
    let rids: Vec<u32> = match roots {
        BaseCheckpointRoots::AllDeclsInDag => { req_k!(!base_dag.decl_order().is_empty(), E_KERNEL_UNKNOWN_CONST, "base DAG empty"); base_dag.decl_order().to_vec() }
        BaseCheckpointRoots::ReachableFrom(rs) => { req_k!(!rs.is_empty(), E_KERNEL_UNKNOWN_CONST, "need >= 1 root"); rs.iter().map(|&r| base_dag.names().lookup_dotted(r).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("root `{r}` absent")))).collect::<Result<_, _>>()? }
    };
    let topo = build_reachable_topo_order_multi(&base_dag, &rids, limits)?;
    let (mut v_ids, mut b_names, mut extra, mut axs, mut c_thms, mut c_defs) = (BTreeSet::new(), BTreeSet::new(), BTreeMap::new(), BTreeSet::new(), 0, 0);
    let (levels, exprs, export_level_map, export_expr_map, checked_type_cache, inferred_type_cache, closed_whnf_cache, nat_pin_ok, string_pin_ok, nat_op_pin_ok, steps_used) = {
        let mut ch = KernelChecker::from_parts(KernelEnvSource::FullDag(&base_dag), *limits, eval_mode, NoOpUnfoldObserver, None, 0);
        for &nm in topo.iter().flatten() {
            check_no_delta_bit(nm as u64, DELTA_NAME_BIT as u64, "base name")?;
            let d = base_dag.get_decl(nm).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "base decl missing"))?;
            check_no_delta_bit(d.type_expr, DELTA_ID_BIT, "base expr")?; if let Some(v) = d.value_expr { check_no_delta_bit(v, DELTA_ID_BIT, "base expr")?; }
            ch.check_decl_with_ctx(d, "base decl")?; v_ids.insert(nm);
            let disp = base_dag.names().display(nm); if base_dag.names().lookup_dotted(&disp).is_none() { extra.insert(disp.clone(), nm); }
            for &lp in &d.level_params { check_no_delta_bit(lp as u64, DELTA_NAME_BIT as u64, "base lp")?; let ld = base_dag.names().display(lp); if base_dag.names().lookup_dotted(&ld).is_none() { extra.insert(ld, lp); } }
            tally_decl_kind(d.kind, || disp.clone(), &mut c_thms, &mut c_defs, &mut axs); b_names.insert(disp);
        }
        for &eid in ch.export_level_map.keys().chain(ch.export_expr_map.keys()) { check_no_delta_bit(eid, DELTA_ID_BIT, "base export ID")?; }
        let np = ch.nm_nat.is_some_and(|n| v_ids.contains(&n)) && ch.is_pinned_builtin(false);
        let sp = ch.nm_string.is_some_and(|s| v_ids.contains(&s)) && ch.is_pinned_builtin(true);
        let mut ops = [false; 8]; if np { for op in NatBuiltinOp::ALL { ops[op as usize] = base_dag.names().lookup_dotted(op.meta().0).is_some_and(|id| v_ids.contains(&id)) && ch.is_pinned_lean435_nat_op(op); } }
        (ch.levels.freeze(), ch.exprs.freeze(), ch.export_level_map, ch.export_expr_map, ch.checked_type_cache, ch.inferred_type_cache, ch.closed_whnf_cache, np, sp, ops, ch.steps)
    };
    let closure_blake3 = compute_base_closure_blake3(&base_dag, &b_names).map_err(|e| kerr(e.code, e.message))?;
    let axioms_used = ordered_permitted_axioms(&axs);
    let base_permitted_axiom_mask = axioms_used.iter().fold(0u8, |m, a| m | permitted_axiom_bit(a).unwrap_or(0));
    let sorted_base_decl_ids = v_ids.iter().copied().collect();
    let base_axiom_masks = compute_base_axiom_masks(&base_dag, &topo, &v_ids)?;
    Ok(BaseEnvCheckpoint { closure_blake3, base_decl_names: b_names, verified_base_decl_ids: v_ids, sorted_base_decl_ids, base_permitted_axiom_mask, base_axiom_masks, extra_base_names: extra, base_dag, levels, exprs, export_level_map, export_expr_map, checked_type_cache, inferred_type_cache, closed_whnf_cache, nat_pin_ok, string_pin_ok, nat_op_pin_ok, axioms_used, checked_theorems: c_thms, checked_defs: c_defs, steps_used })
}
fn permitted_axiom_bit(name: &str) -> Option<u8> { match name { "propext" => Some(AXIOM_BIT_PROPEXT), "Classical.choice" => Some(AXIOM_BIT_CLASSICAL_CHOICE), "Quot.sound" => Some(AXIOM_BIT_QUOT_SOUND), _ => None } }
fn compute_base_axiom_masks(dag: &ExportDag, topo: &[Vec<u32>], verified: &BTreeSet<u32>) -> Result<BTreeMap<u32, u8>, NoStdKernelError> {
    let (mut masks, mut dc): (BTreeMap<u32, u8>, BTreeMap<u32, Vec<u32>>) = (BTreeMap::new(), BTreeMap::new());
    for block in topo {
        for &d in block {
            let decl = dag.get_decl(d).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "base decl missing"))?;
            let mut raw = BTreeSet::new();
            collect_expr_deps_in_env(dag, decl.type_expr, false, &mut raw).map_err(|e| kerr(E_KERNEL_UNKNOWN_CONST, e.message))?;
            if let Some(v) = decl.value_expr { collect_expr_deps_in_env(dag, v, false, &mut raw).map_err(|e| kerr(E_KERNEL_UNKNOWN_CONST, e.message))?; }
            let deps: Vec<u32> = raw.into_iter().filter(|dep| *dep != d && verified.contains(dep)).collect();
            let sm = if decl.kind == ExportDeclKind::Axiom { let nm = dag.names().display(d); permitted_axiom_bit(&nm).ok_or_else(|| kerr(E_KERNEL_FORBIDDEN_AXIOM, format!("bad axiom `{nm}`")))? } else { 0 };
            masks.insert(d, deps.iter().fold(sm, |m, dep| m | masks.get(dep).copied().unwrap_or(0))); dc.insert(d, deps);
        }
        if block.len() > 1 {
            loop {
                let mut ch = false;
                for &d in block { let m = dc.get(&d).map(Vec::as_slice).unwrap_or(&[]).iter().fold(masks.get(&d).copied().unwrap_or(0), |a, dep| a | masks.get(dep).copied().unwrap_or(0)); if masks.get(&d) != Some(&m) { masks.insert(d, m); ch = true; } }
                if !ch { break; }
            }
        }
    } Ok(masks)
}

mod code_binding; mod delta_verify;
pub use code_binding::{DeltaCodeBinding, DELTA_MEANING_CLOSURE_DOMAIN, E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH};
pub use delta_verify::{derive_delta_meaning_closure_blake3, verify_binary_delta_export, verify_binary_delta_export_with_code_binding, verify_binary_delta_export_with_mode, verify_binary_delta_export_with_observer, verify_delta_against_base_checkpoint};

impl crate::ports::NoStdLeanKernel {
    pub fn checkpoint_base_env(&self, n: &[u8], r: BaseCheckpointRoots<'_>, m: usize, l: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_env_with_mode(n, r, m, l, self.eval_mode()) }
    pub fn checkpoint_base_dag(&self, d: ExportDag, r: BaseCheckpointRoots<'_>, l: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> { checkpoint_base_dag_with_mode(d, r, l, self.eval_mode()) }
    pub fn verify_binary_delta_export(&self, b: &BaseEnvCheckpoint, d: &[u8], p: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { verify_binary_delta_export_with_mode(b, d, p, self.eval_mode()) }
    pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(&self, b: &BaseEnvCheckpoint, d: &[u8], p: &DeltaVerifyPolicy, o: &mut O) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { verify_binary_delta_export_with_observer(b, d, p, self.eval_mode(), o) }
    pub fn verify_binary_delta_export_with_code_binding(&self, b: &BaseEnvCheckpoint, d: &[u8], p: &DeltaVerifyPolicy, bd: &DeltaCodeBinding, c: &[u8]) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { verify_binary_delta_export_with_code_binding(b, d, p, self.eval_mode(), bd, c) }
    pub fn verify_delta_against_base_checkpoint(&self, b: &BaseEnvCheckpoint, d: &[u8], p: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> { self.verify_binary_delta_export(b, d, p) }
}
