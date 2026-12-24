#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).
//!
//! Independently typechecks every declaration transitively reachable from a target theorem
//! root inside an [`ExportDag`] with ZERO POSIX, ZERO `unsafe`, ZERO `#[allow(...)]`, and
//! ZERO unbounded native-stack recursion (explicit fuel, depth, declaration, and expression
//! allocation budgets via [`KernelCheckLimits`]).
//!
//! Enforces:
//! - Closed transitive declaration environment (no dangling references, no cyclic defs/thms,
//!   no `unsafe`/non-`safe` declarations).
//! - Permitted axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`
//!   (`E_KERNEL_FORBIDDEN_AXIOM`).
//! - Universe parameter well-scopedness and Lean 4 universe level arithmetic (`Zero`, `Succ`,
//!   `Max`, `IMax`, `Param` normalization & semantic equality).
//! - Dependent Type Theory (CIC) bi-directional type inference (`infer_type`), weak head normal
//!   form reduction (`whnf`: β, ζ, δ, ι-recursor + K-like reduction + structure η, `Quot.lift`/
//!   `Quot.ind`, `Proj`, built-in `Nat` literal arithmetic), and definitional equality
//!   (`is_def_eq` with `Prop` proof irrelevance, function η, structure η, and lazy δ-reduction).
//! - For every reachable `thm`: `T : Prop` (`Sort 0`), `v : V`, and `is_def_eq(V, T)`.
//! - For every reachable `def` / `opaque`: `T : Sort u`, `v : V`, and `is_def_eq(V, T)`.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::dag_scc_core::{is_valid_struct_proj_target, validate_quot_eq_single_ctor};
use noble_pcc_elf_core::lean_kernel_arena_core::{
    can_skip_abstract_fvar, can_skip_instantiate, check_arena_alloc_capacity,
    check_bvar_within_depth, check_checkpoint_and_expr_bounds, check_checkpoint_base_le_total,
    checked_next_binder_offset, classify_instantiate_rev_bvar, compute_expr_meta,
    is_expr_closed_for_memo, open_addr_advance_slot, open_addr_initial_slot, open_addr_should_grow,
    resolve_layered_expr_slot, shift_bvar_up_for_abstract, ArenaCoreError, ArenaSlotLocation,
    ClosedTermCacheKey, ExprMeta, ExprNodeKind, MemoCacheKind, SubstBVarAction,
    HASHCONS_EMPTY_SLOT, HASHCONS_MAX_PROBES, HASHCONS_MIN_TABLE_CAP,
};
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    check_decl_driver, check_driver_depth_and_step, decide_memo_insert, decide_memo_lookup,
    infer_type_driver_step, is_def_eq_driver_step, validate_driver_limits, whnf_driver_step,
    DeclCheckInput, DeclCheckPayload, DefEqStepAction, DefEqStepInput, DriverBudgetState,
    DriverCoreError, DriverDeclKind, DriverLimits, DriverMemoInsertDecision, DriverMemoVerdict,
    DriverQuotKind, InferStepAction, InferStepInput, VerifiedDeclSummary, WhnfStepAction,
    WhnfStepInput, AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND,
};
use noble_pcc_elf_core::lean_kernel_ind_core::{
    check_app_typing, check_const_universe_arity, check_ind_is_rec_and_siblings_exact,
    check_inductive_recursor_major_bounds, check_let_typing, check_nat_literal_typing,
    check_pi_typing, check_proj_header_typing, check_proj_prop_field_guard,
    check_prop_large_elim_sound, check_quot_decl_header_and_arity, check_rec_k_flag_exact,
    check_strictly_positive_step, check_string_literal_typing, is_canonical_decimal_nat_bytes,
    validate_ctor_telescope_and_metadata, validate_ind_all_mutual_scc,
    validate_rec_telescope_and_elim, verify_nested_inductive_admission, verify_pinned_nat_digest,
    verify_pinned_nat_op_digest, verify_pinned_string_digest, IndCoreError, ProjTypingInput,
    RecElimMode, RecTelescopeInput, StrictPosOccurrence,
};
use noble_pcc_elf_core::lean_kernel_level_core::{
    check_depth_bound, check_pi_sort_predicativity_sound, check_sort_no_girard_self_typing,
    check_sort_typing_level_bound, classify_imax_rule, classify_max_rule, consume_fuel,
    is_definitely_nonzero as verus_level_is_definitely_nonzero, is_strict_prop_sort,
    level_leq as verus_level_leq, level_node_imax, level_node_max, level_node_param,
    level_node_succ, level_node_zero, IMaxReduction, LeanKernelLevelError, LevelNode,
    LevelNodeKind, MaxReduction,
};
use noble_pcc_elf_core::lean_kernel_whnf_core::{
    check_def_eq_fuel_and_structural_match, check_whnf_step_budget_and_depth,
    compute_rec_reduction_layout, eval_pinned_nat_builtin, guard_delta_unfold,
    guard_k_like_reduction, guard_nat_lit_expand, guard_proj_reduction, guard_quot_reduction,
    guard_struct_eta_def_eq, guard_struct_eta_expand, validate_iota_ctor_args, CoreNatBuiltinOp,
    CoreQuotKind, CoreReducibilityHint, NatBuiltinOutcome, QuotReductionLayout, RecReductionLayout,
    WhnfCoreError,
};
use noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::{
    check_export_dag_level_param_count_and_unique, ExportDagParseCoreError,
};

use crate::binary_delta_export::{
    compute_base_closure_blake3, E_DELTA_FORBIDDEN_AXIOM, MAX_DELTA_WIRE_BYTES,
};
use crate::option_b_dag::{
    collect_expr_deps_in_env, decode_hex32_strict, AstEnvView, ExportDag, ExportDecl,
    ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel, ExportLit, ExportRecRule,
    OptionBNoStdError, OptionBNoStdExprAst, QuotKind, ReducibilityHint, VerifiedPinnedAxiom,
    MAX_NOSTD_EXPR_DEPTH, NOSTD_PERMITTED_AXIOMS, NOSTD_PINNED_PERMITTED_AXIOM_PINS,
    OPTB_BASE_DECL_DIGEST_DOMAIN,
};

pub const E_KERNEL_UNKNOWN_CONST: &str = "E_KERNEL_UNKNOWN_CONST";
pub const E_KERNEL_CYCLIC_DECL: &str = "E_KERNEL_CYCLIC_DECL";
pub const E_KERNEL_FORBIDDEN_AXIOM: &str = "E_KERNEL_FORBIDDEN_AXIOM";
pub const E_KERNEL_UNBOUND_LEVEL_PARAM: &str = "E_KERNEL_UNBOUND_LEVEL_PARAM";
pub const E_KERNEL_LEVEL_ARITY_MISMATCH: &str = "E_KERNEL_LEVEL_ARITY_MISMATCH";
pub const E_KERNEL_UNIVERSE_ARITY_MISMATCH: &str = "E_KERNEL_UNIVERSE_ARITY_MISMATCH";
pub const E_KERNEL_TYPE_MISMATCH: &str = "E_KERNEL_TYPE_MISMATCH";
pub const E_KERNEL_THEOREM_NOT_PROP: &str = "E_KERNEL_THEOREM_NOT_PROP";
pub const E_KERNEL_NOT_A_TYPE: &str = "E_KERNEL_NOT_A_TYPE";
pub const E_KERNEL_NOT_A_FUNCTION: &str = "E_KERNEL_NOT_A_FUNCTION";
pub const E_KERNEL_INVALID_PROJ: &str = "E_KERNEL_INVALID_PROJ";
pub const E_KERNEL_ILLEGAL_PROP_ELIM: &str = "E_KERNEL_ILLEGAL_PROP_ELIM";
pub const E_KERNEL_INVALID_NAT_LIT: &str = "E_KERNEL_INVALID_NAT_LIT";
pub const E_KERNEL_INVALID_QUOT: &str = "E_KERNEL_INVALID_QUOT";
pub const E_KERNEL_INVALID_IND: &str = "E_KERNEL_INVALID_IND";
pub const E_KERNEL_INVALID_CTOR: &str = "E_KERNEL_INVALID_CTOR";
pub const E_KERNEL_INVALID_REC: &str = "E_KERNEL_INVALID_REC";
pub const E_KERNEL_UNBOUND_BVAR: &str = "E_KERNEL_UNBOUND_BVAR";
pub const E_KERNEL_FUEL_EXHAUSTED: &str = "E_KERNEL_FUEL_EXHAUSTED";
pub const E_KERNEL_DEPTH_EXCEEDED: &str = "E_KERNEL_DEPTH_EXCEEDED";
pub const E_KERNEL_ALLOC_EXCEEDED: &str = "E_KERNEL_ALLOC_EXCEEDED";
pub const E_KERNEL_DECL_LIMIT_EXCEEDED: &str = "E_KERNEL_DECL_LIMIT_EXCEEDED";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NatBuiltinOp { Add = 0, Sub = 1, Mul = 2, Div = 3, Mod = 4, Pow = 5, Beq = 6, Ble = 7 }

impl NatBuiltinOp {
    const ALL: [Self; 8] = [Self::Add, Self::Sub, Self::Mul, Self::Div, Self::Mod, Self::Pow, Self::Beq, Self::Ble];

    const fn decl_name(self) -> &'static str {
        match self {
            Self::Add => "Nat.add", Self::Sub => "Nat.sub", Self::Mul => "Nat.mul", Self::Div => "Nat.div",
            Self::Mod => "Nat.mod", Self::Pow => "Nat.pow", Self::Beq => "Nat.beq", Self::Ble => "Nat.ble",
        }
    }

    const fn to_core_op(self) -> CoreNatBuiltinOp {
        match self {
            Self::Add => CoreNatBuiltinOp::Add, Self::Sub => CoreNatBuiltinOp::Sub,
            Self::Mul => CoreNatBuiltinOp::Mul, Self::Div => CoreNatBuiltinOp::Div,
            Self::Mod => CoreNatBuiltinOp::Mod, Self::Pow => CoreNatBuiltinOp::Pow,
            Self::Beq => CoreNatBuiltinOp::Beq, Self::Ble => CoreNatBuiltinOp::Ble,
        }
    }
}

type IndParamBinder = (u32, KExprId, KExprId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelCheckLimits {
    pub max_steps: u64,
    pub max_depth: usize,
    pub max_expr_nodes: usize,
    pub max_decls: usize,
}

impl KernelCheckLimits {
    pub const fn default_nostd() -> Self {
        Self { max_steps: 4_000_000, max_depth: 256, max_expr_nodes: 500_000, max_decls: 50_000 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelEvalMode { Standard, PlainWayNoMemo }

impl KernelEvalMode {
    pub const fn uses_memos_and_fastpaths(self) -> bool {
        match self { Self::Standard => true, Self::PlainWayNoMemo => false }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeltaUnfoldContext { Whnf, DefEqLeft, DefEqRight }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaUnfoldEvent { pub decl_name: String, pub context: DeltaUnfoldContext }

pub trait UnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext);
}

impl<O: UnfoldObserver> UnfoldObserver for &mut O {
    const IS_NOOP: bool = O::IS_NOOP;
    #[inline]
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext) {
        (**self).on_delta_unfold(decl_name, context);
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoOpUnfoldObserver;

impl UnfoldObserver for NoOpUnfoldObserver {
    const IS_NOOP: bool = true;
    #[inline(always)]
    fn on_delta_unfold(&mut self, _decl_name: &str, _context: DeltaUnfoldContext) {}
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordingUnfoldObserver {
    events: Vec<DeltaUnfoldEvent>,
    max_events: usize,
    total_unfolds: u64,
    dropped_events: u64,
}

impl RecordingUnfoldObserver {
    pub fn with_capacity_limit(max_events: usize) -> Self {
        Self { events: Vec::new(), max_events, total_unfolds: 0, dropped_events: 0 }
    }
    pub fn events(&self) -> &[DeltaUnfoldEvent] { &self.events }
    pub const fn max_events(&self) -> usize { self.max_events }
    pub const fn total_unfolds(&self) -> u64 { self.total_unfolds }
    pub const fn dropped_events(&self) -> u64 { self.dropped_events }
    pub fn unfolded_decl_names(&self) -> BTreeSet<String> {
        self.events.iter().map(|ev| ev.decl_name.clone()).collect()
    }
}

impl UnfoldObserver for RecordingUnfoldObserver {
    const IS_NOOP: bool = false;
    fn on_delta_unfold(&mut self, decl_name: &str, context: DeltaUnfoldContext) {
        self.total_unfolds = self.total_unfolds.saturating_add(1);
        if self.events.len() < self.max_events {
            self.events.push(DeltaUnfoldEvent { decl_name: decl_name.to_string(), context });
        } else {
            self.dropped_events = self.dropped_events.saturating_add(1);
        }
    }
}

#[inline]
pub fn guard_delta_unfold_observed<O: UnfoldObserver>(
    observer: &mut O,
    decl_name: &str,
    context: DeltaUnfoldContext,
    is_def_kind: bool,
    has_value: bool,
    expected_lps: usize,
    actual_us: usize,
) -> Result<bool, WhnfCoreError> {
    let should_unfold = guard_delta_unfold(is_def_kind, has_value, expected_lps, actual_us)?;
    if should_unfold && !O::IS_NOOP {
        observer.on_delta_unfold(decl_name, context);
    }
    Ok(should_unfold)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdKernelError { pub code: &'static str, pub message: String }

impl NoStdKernelError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self { code, message: message.into() }
    }
}

impl fmt::Display for NoStdKernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) }
}

#[inline]
fn kfail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, NoStdKernelError> {
    Err(NoStdKernelError::new(code, msg))
}

#[inline]
fn alloc_err(msg: impl Into<String>) -> NoStdKernelError {
    NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, msg)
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

impl NoStdKernelReport {
    pub fn target_root(&self) -> &str { &self.target_root }
    pub const fn checked_decls(&self) -> usize { self.checked_decls }
    pub const fn checked_theorems(&self) -> usize { self.checked_theorems }
    pub const fn checked_defs(&self) -> usize { self.checked_defs }
    pub fn axioms_used(&self) -> &[String] { &self.axioms_used }
    pub const fn steps_used(&self) -> u64 { self.steps_used }
    pub const fn expr_nodes_allocated(&self) -> usize { self.expr_nodes_allocated }
}

// ============================================================================
// 1. Arena-Allocated Universe Levels & Expressions
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct KLevelId(u32);

mod cic_witnesses {
    use super::{
        check_ind_is_rec_and_siblings_exact, check_pi_sort_predicativity_sound,
        check_prop_large_elim_sound, check_rec_k_flag_exact, check_sort_no_girard_self_typing,
        IndCoreError, KLevelId, LeanKernelLevelError,
    };
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) struct VerifiedRecKFlag { k_flag: bool }
    impl VerifiedRecKFlag {
        pub(super) const fn verify(ind_is_prop: bool, block_ind_count: usize, ctor_count: usize, single_ctor_zero_fields: bool, declared_k: bool) -> Result<Self, IndCoreError> {
            match check_rec_k_flag_exact(ind_is_prop, block_ind_count, ctor_count, single_ctor_zero_fields, declared_k) {
                Ok(()) => Ok(Self { k_flag: declared_k }),
                Err(e) => Err(e),
            }
        }
        pub(super) const fn k_flag(self) -> bool { self.k_flag }
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) struct VerifiedIndRecMetadata { is_rec: bool }
    impl VerifiedIndRecMetadata {
        pub(super) const fn verify(declared_is_rec: bool, sibling_is_rec_all_match: bool, is_nested: bool, has_recursive_ctor_field: bool) -> Result<Self, IndCoreError> {
            match check_ind_is_rec_and_siblings_exact(declared_is_rec, sibling_is_rec_all_match, is_nested, has_recursive_ctor_field) {
                Ok(()) => Ok(Self { is_rec: declared_is_rec }),
                Err(e) => Err(e),
            }
        }
        pub(super) const fn is_rec(self) -> bool { self.is_rec }
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) struct VerifiedLargeElimProof { elim_into_prop: bool }
    impl VerifiedLargeElimProof {
        pub(super) const fn verify(ind_is_prop: bool, elim_into_prop: bool, block_ind_count: usize, ctor_count: usize, ctor_fields_all_prop_or_index_bound: bool) -> Result<Self, IndCoreError> {
            match check_prop_large_elim_sound(ind_is_prop, elim_into_prop, block_ind_count, ctor_count, ctor_fields_all_prop_or_index_bound) {
                Ok(()) => Ok(Self { elim_into_prop }),
                Err(e) => Err(e),
            }
        }
        pub(super) const fn elim_into_prop(self) -> bool { self.elim_into_prop }
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) struct VerifiedPiSortTyping { sort_level: KLevelId }
    impl VerifiedPiSortTyping {
        pub(super) const fn verify(dom_is_prop: bool, cod_is_prop: bool, res_is_prop: bool, res_matches_imax: bool, sort_level: KLevelId) -> Result<Self, LeanKernelLevelError> {
            match check_pi_sort_predicativity_sound(dom_is_prop, cod_is_prop, res_is_prop, res_matches_imax) {
                Ok(()) => Ok(Self { sort_level }),
                Err(e) => Err(e),
            }
        }
        pub(super) const fn sort_level(self) -> KLevelId { self.sort_level }
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) struct VerifiedSortTyping { type_level: KLevelId }
    impl VerifiedSortTyping {
        pub(super) const fn verify(src_level: KLevelId, type_level: KLevelId) -> Result<Self, LeanKernelLevelError> {
            match check_sort_no_girard_self_typing(src_level.0, type_level.0) {
                Ok(()) => Ok(Self { type_level }),
                Err(e) => Err(e),
            }
        }
        pub(super) const fn type_level(self) -> KLevelId { self.type_level }
    }
}
use cic_witnesses::{
    VerifiedIndRecMetadata, VerifiedLargeElimProof, VerifiedPiSortTyping, VerifiedRecKFlag,
    VerifiedSortTyping,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KLevel { Zero, Succ(KLevelId), Max(KLevelId, KLevelId), IMax(KLevelId, KLevelId), Param(u32) }

fn klevel_to_node(lvl: KLevel) -> LevelNode {
    match lvl {
        KLevel::Zero => level_node_zero(),
        KLevel::Succ(a) => level_node_succ(a.0),
        KLevel::Max(a, b) => level_node_max(a.0, b.0),
        KLevel::IMax(a, b) => level_node_imax(a.0, b.0),
        KLevel::Param(p) => level_node_param(p),
    }
}

fn node_to_klevel(node: LevelNode) -> KLevel {
    let LevelNode { kind, a, b } = node;
    match kind {
        LevelNodeKind::Zero => KLevel::Zero,
        LevelNodeKind::Succ => KLevel::Succ(KLevelId(a)),
        LevelNodeKind::Max => KLevel::Max(KLevelId(a), KLevelId(b)),
        LevelNodeKind::IMax => KLevel::IMax(KLevelId(a), KLevelId(b)),
        LevelNodeKind::Param => KLevel::Param(a),
    }
}

fn map_level_core_err(err: LeanKernelLevelError) -> NoStdKernelError {
    match err {
        LeanKernelLevelError::FuelExhausted => NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "universe level fuel exhausted"),
        LeanKernelLevelError::DepthExceeded => NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "universe level depth exceeded"),
        LeanKernelLevelError::InvalidLevelId | LeanKernelLevelError::LevelDagCycle | LeanKernelLevelError::OffsetOverflow => {
            NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "invalid or overflowed universe level DAG")
        }
        LeanKernelLevelError::DeltaBaseHashMismatch | LeanKernelLevelError::DeltaBaseCountMismatch
        | LeanKernelLevelError::DeltaBaseNotSorted | LeanKernelLevelError::DeltaShadowsBaseDecl
        | LeanKernelLevelError::DeltaDuplicateDecl | LeanKernelLevelError::DeltaDagCycle
        | LeanKernelLevelError::DeltaInvalidRank => {
            NoStdKernelError::new(E_KERNEL_CYCLIC_DECL, "delta level overlay invariant violated")
        }
    }
}

struct FrozenLevelArena { nodes: Vec<LevelNode>, intern: BTreeMap<LevelNode, KLevelId> }

struct KLevelArena<'base> {
    base: Option<&'base FrozenLevelArena>,
    nodes: Vec<LevelNode>,
    intern: BTreeMap<LevelNode, KLevelId>,
    max_nodes: usize,
}

impl<'base> KLevelArena<'base> {
    fn new(max_nodes: usize) -> Self {
        let mut arena = Self { base: None, nodes: Vec::with_capacity(64), intern: BTreeMap::new(), max_nodes };
        let z = level_node_zero();
        arena.nodes.push(z);
        arena.intern.insert(z, KLevelId(0));
        arena
    }
    fn with_base(base: &'base FrozenLevelArena, max_delta_nodes: usize) -> Self {
        Self { base: Some(base), nodes: Vec::with_capacity(32), intern: BTreeMap::new(), max_nodes: max_delta_nodes }
    }
    fn freeze(self) -> FrozenLevelArena { FrozenLevelArena { nodes: self.nodes, intern: self.intern } }
    fn base_slice(&self) -> &[LevelNode] { self.base.map_or(&[], |b| b.nodes.as_slice()) }
    fn base_len(&self) -> usize { self.base.map_or(0, |b| b.nodes.len()) }
    fn zero(&self) -> KLevelId { KLevelId(0) }

    fn get(&self, id: KLevelId) -> KLevel {
        let base_len = self.base_len();
        let slot = check_checkpoint_and_expr_bounds(base_len, self.nodes.len(), id.0)
            .and_then(|total| resolve_layered_expr_slot(id.0, base_len, total.saturating_sub(base_len)));
        let node = match slot {
            Ok(ArenaSlotLocation::Base(i)) => self.base.map_or_else(|| self.nodes[i], |b| b.nodes[i]),
            Ok(ArenaSlotLocation::Delta(i)) => self.nodes[i],
            Err(_) => self.nodes[id.0 as usize],
        };
        node_to_klevel(node)
    }

    fn alloc(&mut self, lvl: KLevel) -> Result<KLevelId, NoStdKernelError> {
        let node = klevel_to_node(lvl);
        if let Some(&id) = self.base.and_then(|b| b.intern.get(&node)).or_else(|| self.intern.get(&node)) {
            return Ok(id);
        }
        let id = check_arena_alloc_capacity(self.base_len(), self.nodes.len(), self.max_nodes).map_err(|err| match err {
            ArenaCoreError::ArenaCapacityExceeded => alloc_err("universe level arena capacity exceeded"),
            ArenaCoreError::ArenaIdOverflow | ArenaCoreError::ExprIdOutOfBounds | ArenaCoreError::BVarIndexOverflow
            | ArenaCoreError::SubstLenOverflow | ArenaCoreError::BinderOffsetOverflow => alloc_err("universe level id overflow"),
        })?;
        let kid = KLevelId(id);
        self.nodes.push(node);
        self.intern.insert(node, kid);
        Ok(kid)
    }

    fn succ(&mut self, a: KLevelId) -> Result<KLevelId, NoStdKernelError> { self.alloc(KLevel::Succ(a)) }

    fn add_offset(&mut self, mut base: KLevelId, off: u32) -> Result<KLevelId, NoStdKernelError> {
        for _ in 0..off { base = self.succ(base)?; }
        Ok(base)
    }

    fn is_definitely_nonzero(&self, id: KLevelId, depth: usize) -> bool {
        verus_level_is_definitely_nonzero(self.base_slice(), &self.nodes, id.0, 65usize.saturating_sub(depth) as u32).unwrap_or(false)
    }

    fn mk_max(&mut self, a: KLevelId, b: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        match classify_max_rule(self.base_slice(), &self.nodes, a.0, b.0, 256).map_err(map_level_core_err)? {
            MaxReduction::First => Ok(a),
            MaxReduction::Second => Ok(b),
            MaxReduction::ShiftCommon { base_a, rem_a, base_b, rem_b, common } => {
                let (a_rem, b_rem) = (self.add_offset(KLevelId(base_a), rem_a)?, self.add_offset(KLevelId(base_b), rem_b)?);
                let m = self.mk_max(a_rem, b_rem)?;
                self.add_offset(m, common)
            }
            MaxReduction::KeepMax => self.alloc(KLevel::Max(a, b)),
        }
    }

    fn mk_imax(&mut self, a: KLevelId, b: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        match classify_imax_rule(self.base_slice(), &self.nodes, a.0, b.0, 256).map_err(map_level_core_err)? {
            IMaxReduction::Zero => Ok(self.zero()),
            IMaxReduction::Second => Ok(b),
            IMaxReduction::MaxOfBoth => self.mk_max(a, b),
            IMaxReduction::KeepIMax => self.alloc(KLevel::IMax(a, b)),
        }
    }

    fn subst_param(&mut self, id: KLevelId, param: u32, replacement: KLevelId, depth: usize) -> Result<KLevelId, NoStdKernelError> {
        self.inst_levels(id, &[param], &[replacement], depth)
    }

    fn find_imax_param(&self, id: KLevelId, depth: usize) -> Option<u32> {
        if depth > 64 { return None; }
        let nd = depth.saturating_add(1);
        match self.get(id) {
            KLevel::Zero | KLevel::Param(_) => None,
            KLevel::Succ(a) => self.find_imax_param(a, nd),
            KLevel::Max(a, b) => self.find_imax_param(a, nd).or_else(|| self.find_imax_param(b, nd)),
            KLevel::IMax(a, b) => match self.get(b) {
                KLevel::Param(p) => Some(p),
                _ => self.find_imax_param(b, nd).or_else(|| self.find_imax_param(a, nd)),
            },
        }
    }

    fn is_leq(&mut self, a: KLevelId, b: KLevelId, balance: i64, depth: usize) -> Result<bool, NoStdKernelError> {
        if depth > 96 { return kfail(E_KERNEL_DEPTH_EXCEEDED, "universe level comparison depth exceeded"); }
        if a == b && balance >= 0 { return Ok(true); }
        if let Some(p) = self.find_imax_param(a, 0).or_else(|| self.find_imax_param(b, 0)) {
            let nd = depth.saturating_add(1);
            let zero = self.zero();
            let (a0, b0) = (self.subst_param(a, p, zero, 0)?, self.subst_param(b, p, zero, 0)?);
            if !self.is_leq(a0, b0, balance, nd)? { return Ok(false); }
            let p_node = self.alloc(KLevel::Param(p))?;
            let sp = self.succ(p_node)?;
            let (a1, b1) = (self.subst_param(a, p, sp, 0)?, self.subst_param(b, p, sp, 0)?);
            return self.is_leq(a1, b1, balance, nd);
        }
        verus_level_leq(self.base_slice(), &self.nodes, a.0, b.0, balance, 97usize.saturating_sub(depth) as u32)
            .map_err(map_level_core_err)
    }

    fn is_eq(&mut self, a: KLevelId, b: KLevelId) -> Result<bool, NoStdKernelError> {
        Ok(a == b || (self.is_leq(a, b, 0, 0)? && self.is_leq(b, a, 0, 0)?))
    }

    fn is_zero(&mut self, a: KLevelId) -> Result<bool, NoStdKernelError> {
        if self.find_imax_param(a, 0).is_none() {
            return is_strict_prop_sort(self.base_slice(), &self.nodes, a.0, 97).map_err(map_level_core_err);
        }
        let z = self.zero();
        self.is_eq(a, z)
    }

    fn inst_levels(&mut self, id: KLevelId, params: &[u32], args: &[KLevelId], depth: usize) -> Result<KLevelId, NoStdKernelError> {
        if params.len() != args.len() {
            return kfail(E_KERNEL_UNIVERSE_ARITY_MISMATCH, format!("universe level instantiation arity mismatch: expected {} args, got {}", params.len(), args.len()));
        }
        if params.is_empty() { return Ok(id); }
        if depth > 128 { return kfail(E_KERNEL_DEPTH_EXCEEDED, "universe instantiation depth exceeded"); }
        let nd = depth.saturating_add(1);
        match self.get(id) {
            KLevel::Zero => Ok(id),
            KLevel::Param(p) => match params.iter().position(|&lp| lp == p) {
                Some(i) => args.get(i).copied().ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNIVERSE_ARITY_MISMATCH, "universe level argument index out of range")),
                None => Ok(id),
            },
            KLevel::Succ(inner) => { let ni = self.inst_levels(inner, params, args, nd)?; self.succ(ni) }
            KLevel::Max(a, b) => { let (na, nb) = (self.inst_levels(a, params, args, nd)?, self.inst_levels(b, params, args, nd)?); self.mk_max(na, nb) }
            KLevel::IMax(a, b) => { let (na, nb) = (self.inst_levels(a, params, args, nd)?, self.inst_levels(b, params, args, nd)?); self.mk_imax(na, nb) }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct KExprId(u32);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KLiteral { Nat(String), Str(String) }

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KExpr {
    BVar(u32),
    FVar(u32),
    Sort(KLevelId),
    Const { name: u32, us: Vec<KLevelId> },
    App(KExprId, KExprId),
    Lam { name: u32, ty: KExprId, body: KExprId },
    ForallE { name: u32, ty: KExprId, body: KExprId },
    LetE { name: u32, ty: KExprId, val: KExprId, body: KExprId },
    Lit(KLiteral),
    Proj { type_name: u32, idx: u64, struct_expr: KExprId },
}

#[inline]
const fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
const fn mix_u64(state: u64, v: u64) -> u64 { splitmix64(state ^ splitmix64(v)) }

fn hash_str_lit(seed: u64, s: &str) -> u64 {
    let mut h = mix_u64(seed, s.len() as u64);
    for &b in s.as_bytes() { h = h.wrapping_mul(0x1000_0000_01b3) ^ u64::from(b); }
    splitmix64(h)
}

fn hash_kexpr(expr: &KExpr) -> u64 {
    match expr {
        KExpr::BVar(idx) => mix_u64(0x101, u64::from(*idx)),
        KExpr::FVar(id) => mix_u64(0x202, u64::from(*id)),
        KExpr::Sort(lvl) => mix_u64(0x303, u64::from(lvl.0)),
        KExpr::Const { name, us } => {
            let mut h = mix_u64(mix_u64(0x404, u64::from(*name)), us.len() as u64);
            for u in us { h = mix_u64(h, u64::from(u.0)); }
            h
        }
        KExpr::App(f, a) => mix_u64(mix_u64(0x505, u64::from(f.0)), u64::from(a.0)),
        KExpr::Lam { name, ty, body } => mix_u64(mix_u64(mix_u64(0x606, u64::from(*name)), u64::from(ty.0)), u64::from(body.0)),
        KExpr::ForallE { name, ty, body } => mix_u64(mix_u64(mix_u64(0x707, u64::from(*name)), u64::from(ty.0)), u64::from(body.0)),
        KExpr::LetE { name, ty, val, body } => mix_u64(mix_u64(mix_u64(mix_u64(0x808, u64::from(*name)), u64::from(ty.0)), u64::from(val.0)), u64::from(body.0)),
        KExpr::Lit(KLiteral::Nat(s)) => hash_str_lit(0x909, s),
        KExpr::Lit(KLiteral::Str(s)) => hash_str_lit(0xa0a, s),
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
        let table_len = slots.len();
        let mut slot = open_addr_initial_slot(hash, table_len).ok_or_else(|| alloc_err("KExprArena empty hash table"))?;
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
            if local_idx >= nodes.len() { return Err(alloc_err("KExprArena hash index out-of-bounds slot")); }
            if nodes[local_idx].expr == *expr {
                let global_id = base_len.checked_add(local_idx).ok_or_else(|| alloc_err("KExprArena global expression ID overflow"))?;
                if global_id >= (HASHCONS_EMPTY_SLOT as usize) {
                    return Err(alloc_err("KExprArena global expression ID collided with empty-slot sentinel"));
                }
                return Ok(Some(KExprId(global_id as u32)));
            }
            slot = open_addr_advance_slot(slot, table_len).ok_or_else(|| alloc_err("KExprArena slot advance overflow"))?;
        }
        Err(alloc_err(format!("KExprArena hash-consing probe cap exceeded ({})", self.max_probes)))
    }

    fn grow_and_rehash(&mut self, nodes: &[KExprNode], max_nodes: usize) -> Result<(), NoStdKernelError> {
        let max_table_cap = max_nodes.saturating_mul(2).max(HASHCONS_MIN_TABLE_CAP)
            .checked_next_power_of_two().ok_or_else(|| alloc_err("KExprArena hash table capacity overflow"))?;
        let next_cap = if self.slots.is_empty() {
            HASHCONS_MIN_TABLE_CAP.min(max_table_cap)
        } else {
            self.slots.len().checked_mul(2).ok_or_else(|| alloc_err("KExprArena hash table growth overflow"))?.min(max_table_cap)
        };
        if next_cap <= self.slots.len() || nodes.len() >= next_cap {
            return Err(alloc_err(format!("KExprArena hash table reached bounded capacity ({})", self.slots.len())));
        }
        let mut new_slots = vec![HASHCONS_EMPTY_SLOT; next_cap];
        for (idx, node) in nodes.iter().enumerate() {
            if idx >= (HASHCONS_EMPTY_SLOT as usize) { return Err(alloc_err("KExprArena local index collided with empty-slot sentinel")); }
            let slot = Self::find_empty_slot(&new_slots, self.max_probes, hash_kexpr(&node.expr), "during rehash")?;
            new_slots[slot] = idx as u32;
        }
        self.slots = new_slots;
        Ok(())
    }

    fn reserve_empty_slot_with_hash(&mut self, nodes: &[KExprNode], hash: u64, max_nodes: usize) -> Result<usize, NoStdKernelError> {
        if open_addr_should_grow(nodes.len(), self.slots.len()) {
            self.grow_and_rehash(nodes, max_nodes)?;
        }
        Self::find_empty_slot(&self.slots, self.max_probes, hash, "on insert")
    }
}

struct KExprNode { expr: KExpr, loose_bvar_range: u32, has_fvar: bool }
struct FrozenExprArena { nodes: Vec<KExprNode>, intern: KExprHashIndex }

struct KExprArena<'base> {
    base: Option<&'base FrozenExprArena>,
    nodes: Vec<KExprNode>,
    intern: KExprHashIndex,
    max_nodes: usize,
}

impl<'base> KExprArena<'base> {
    fn new(max_nodes: usize) -> Self {
        Self { base: None, nodes: Vec::with_capacity(256), intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP), max_nodes }
    }
    fn with_base(base: &'base FrozenExprArena, max_delta_nodes: usize) -> Self {
        Self { base: Some(base), nodes: Vec::with_capacity(128), intern: KExprHashIndex::new(HASHCONS_MIN_TABLE_CAP), max_nodes: max_delta_nodes }
    }
    fn freeze(self) -> FrozenExprArena { FrozenExprArena { nodes: self.nodes, intern: self.intern } }
    fn base_len(&self) -> usize { self.base.map_or(0, |b| b.nodes.len()) }
    fn delta_len(&self) -> usize { self.nodes.len() }
    fn len(&self) -> usize {
        check_checkpoint_base_le_total(self.base_len(), self.nodes.len()).unwrap_or_else(|_| self.base_len().saturating_add(self.nodes.len()))
    }

    fn node(&self, id: KExprId) -> &KExprNode {
        let base_len = self.base_len();
        let slot = check_checkpoint_and_expr_bounds(base_len, self.nodes.len(), id.0)
            .and_then(|total| resolve_layered_expr_slot(id.0, base_len, total.saturating_sub(base_len)));
        match slot {
            Ok(ArenaSlotLocation::Base(i)) => self.base.map_or_else(|| &self.nodes[i], |b| &b.nodes[i]),
            Ok(ArenaSlotLocation::Delta(i)) => &self.nodes[i],
            Err(_) => &self.nodes[id.0 as usize],
        }
    }

    fn meta(&self, id: KExprId) -> ExprMeta {
        let n = self.node(id);
        ExprMeta { loose_bvar_range: n.loose_bvar_range, has_fvar: n.has_fvar }
    }
    fn get(&self, id: KExprId) -> &KExpr { &self.node(id).expr }
    fn loose_bvar_range(&self, id: KExprId) -> u32 { self.node(id).loose_bvar_range }
    fn has_fvar(&self, id: KExprId) -> bool { self.node(id).has_fvar }

    fn alloc(&mut self, expr: KExpr) -> Result<KExprId, NoStdKernelError> {
        let hash = hash_kexpr(&expr);
        if let Some(base) = self.base {
            if let Some(existing) = base.intern.lookup_with_hash(&base.nodes, 0, &expr, hash)? { return Ok(existing); }
        }
        let base_len = self.base_len();
        if let Some(existing) = self.intern.lookup_with_hash(&self.nodes, base_len, &expr, hash)? { return Ok(existing); }
        let id = check_arena_alloc_capacity(base_len, self.nodes.len(), self.max_nodes).map_err(|err| match err {
            ArenaCoreError::ArenaCapacityExceeded => alloc_err(format!("kernel expression arena exceeded limit ({})", self.max_nodes)),
            ArenaCoreError::ArenaIdOverflow | ArenaCoreError::ExprIdOutOfBounds | ArenaCoreError::BVarIndexOverflow
            | ArenaCoreError::SubstLenOverflow | ArenaCoreError::BinderOffsetOverflow => alloc_err("expression arena id overflow"),
        })?;
        if id == HASHCONS_EMPTY_SLOT || self.nodes.len() >= (HASHCONS_EMPTY_SLOT as usize) {
            return Err(alloc_err("expression arena id collided with empty-slot sentinel"));
        }
        let z = ExprMeta { loose_bvar_range: 0, has_fvar: false };
        let (kind, bvar_idx, c1, c2, c3) = match &expr {
            KExpr::BVar(idx) => (ExprNodeKind::BVar, *idx, z, z, z),
            KExpr::FVar(_) => (ExprNodeKind::FVar, 0, z, z, z),
            KExpr::Sort(_) => (ExprNodeKind::Sort, 0, z, z, z),
            KExpr::Const { name: _, us: _ } => (ExprNodeKind::Const, 0, z, z, z),
            KExpr::Lit(KLiteral::Nat(_)) => (ExprNodeKind::LitNat, 0, z, z, z),
            KExpr::Lit(KLiteral::Str(_)) => (ExprNodeKind::LitStr, 0, z, z, z),
            KExpr::App(f, a) => (ExprNodeKind::App, 0, self.meta(*f), self.meta(*a), z),
            KExpr::Lam { name: _, ty, body } => (ExprNodeKind::Lam, 0, self.meta(*ty), self.meta(*body), z),
            KExpr::ForallE { name: _, ty, body } => (ExprNodeKind::ForallE, 0, self.meta(*ty), self.meta(*body), z),
            KExpr::LetE { name: _, ty, val, body } => (ExprNodeKind::LetE, 0, self.meta(*ty), self.meta(*val), self.meta(*body)),
            KExpr::Proj { type_name: _, idx: _, struct_expr } => (ExprNodeKind::Proj, 0, self.meta(*struct_expr), z, z),
        };
        let ExprMeta { loose_bvar_range, has_fvar } = compute_expr_meta(kind, bvar_idx, c1, c2, c3)
            .map_err(|_| alloc_err("expression BVar metadata overflow"))?;
        let slot = self.intern.reserve_empty_slot_with_hash(&self.nodes, hash, self.max_nodes)?;
        let local_idx = self.nodes.len() as u32;
        self.nodes.push(KExprNode { expr, loose_bvar_range, has_fvar });
        self.intern.slots[slot] = local_idx;
        Ok(KExprId(id))
    }

    fn mk_apps(&mut self, mut f: KExprId, args: &[KExprId]) -> Result<KExprId, NoStdKernelError> {
        for &a in args { f = self.alloc(KExpr::App(f, a))?; }
        Ok(f)
    }

    fn decompose_app(&self, mut e: KExprId) -> (KExprId, Vec<KExprId>) {
        let mut args = Vec::new();
        while let KExpr::App(f, a) = *self.get(e) { args.push(a); e = f; }
        args.reverse();
        (e, args)
    }
}

// ============================================================================
// 2. Local Context & Big-Nat Decimal String Helpers
// ============================================================================

#[derive(Clone, Copy)]
struct LocalDecl { id: u32, ty: KExprId, val: Option<KExprId> }

#[inline]
fn is_canonical_decimal_nat(s: &str) -> bool { is_canonical_decimal_nat_bytes(s.as_bytes()) }

fn dec_decimal_str(s: &str) -> Option<String> {
    if !is_canonical_decimal_nat(s) || s == "0" { return None; }
    let mut digits: Vec<u8> = s.bytes().collect();
    let mut i = digits.len();
    while i > 0 {
        i = i.saturating_sub(1);
        if digits[i] > b'0' { digits[i] = digits[i].saturating_sub(1); break; }
        digits[i] = b'9';
    }
    match digits.iter().position(|&b| b != b'0') {
        Some(idx) => core::str::from_utf8(&digits[idx..]).ok().map(String::from),
        None => Some("0".to_string()),
    }
}

fn parse_nat_u128(s: &str) -> Option<u128> {
    if is_canonical_decimal_nat(s) { s.parse::<u128>().ok() } else { None }
}

// ============================================================================
// 2b. Layered Zero-Copy Kernel Environment Source (Full DAG vs Base + Delta)
// ============================================================================

const DELTA_NAME_BIT: u32 = 1u32 << 31;
const DELTA_ID_BIT: u64 = 1u64 << 63;

fn parse_delta_seg(seg: &str) -> (u8, &str, u64) {
    if let Some(num_str) = seg.strip_prefix('#') {
        if is_canonical_decimal_nat(num_str) {
            if let Ok(v) = num_str.parse::<u64>() { return (2u8, "", v); }
        }
    }
    (1u8, seg, 0u64)
}

fn hash_tagged(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(tag);
    for p in parts { h.update(p); }
    *h.finalize().as_bytes()
}

#[derive(Clone, Copy)]
enum KernelNameView<'a> {
    FullDag(&'a ExportDag),
    DeltaOverlay { checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay },
}

impl<'a> KernelNameView<'a> {
    fn display(&self, name: u32) -> String {
        match *self {
            Self::FullDag(dag) => dag.names().display(name),
            Self::DeltaOverlay { checkpoint, overlay } => {
                if (name & DELTA_NAME_BIT) != 0 { overlay.display_delta_name(name) }
                else { checkpoint.base_dag.names().display(name) }
            }
        }
    }

    fn matches_dotted_str(&self, name: u32, expected: &str) -> bool {
        match *self {
            Self::FullDag(dag) => dag.names().matches_dotted_str(name, expected),
            Self::DeltaOverlay { checkpoint, overlay } => {
                if (name & DELTA_NAME_BIT) != 0 { overlay.matches_delta_name(name, expected) }
                else { checkpoint.base_dag.names().matches_dotted_str(name, expected) }
            }
        }
    }

    fn lookup_dotted(&self, dotted: &str) -> Option<u32> {
        match *self {
            Self::FullDag(dag) => dag.names().lookup_dotted(dotted),
            Self::DeltaOverlay { checkpoint, overlay } => {
                checkpoint.lookup_name_by_display(dotted).or_else(|| overlay.delta_name_by_display.get(dotted).copied())
            }
        }
    }
}

#[derive(Clone, Copy)]
enum KernelEnvSource<'a> {
    FullDag(&'a ExportDag),
    DeltaOverlay { checkpoint: &'a BaseEnvCheckpoint, overlay: &'a DeltaEnvOverlay },
}

impl<'a> KernelEnvSource<'a> {
    fn names(&self) -> KernelNameView<'a> {
        match *self {
            Self::FullDag(dag) => KernelNameView::FullDag(dag),
            Self::DeltaOverlay { checkpoint, overlay } => KernelNameView::DeltaOverlay { checkpoint, overlay },
        }
    }

    fn get_level(&self, id: u64) -> Option<ExportLevel> {
        match *self {
            Self::FullDag(dag) => dag.get_level(id),
            Self::DeltaOverlay { checkpoint, overlay } => {
                if (id & DELTA_ID_BIT) != 0 { overlay.levels.get(usize::try_from(id & !DELTA_ID_BIT).ok()?).copied() }
                else { checkpoint.base_dag.get_level(id) }
            }
        }
    }

    fn get_expr(&self, id: u64) -> Option<&'a ExportExpr> {
        match *self {
            Self::FullDag(dag) => dag.get_expr(id),
            Self::DeltaOverlay { checkpoint, overlay } => {
                if (id & DELTA_ID_BIT) != 0 { overlay.exprs.get(usize::try_from(id & !DELTA_ID_BIT).ok()?) }
                else { checkpoint.base_dag.get_expr(id) }
            }
        }
    }

    fn get_decl(&self, name: u32) -> Option<&'a ExportDecl> {
        match *self {
            Self::FullDag(dag) => dag.get_decl(name),
            Self::DeltaOverlay { checkpoint, overlay } => {
                overlay.decls.get(&name).or_else(|| checkpoint.verified_base_decl_ids.contains(&name).then(|| checkpoint.base_dag.get_decl(name)).flatten())
            }
        }
    }

    fn is_pinned_lean435_nested_decl(&self, name: u32) -> bool {
        match *self {
            Self::FullDag(dag) => dag.is_pinned_lean435_nested_decl(name),
            Self::DeltaOverlay { checkpoint, overlay } => {
                !overlay.decls.contains_key(&name)
                    && checkpoint.verified_base_decl_ids.contains(&name)
                    && checkpoint.base_dag.is_pinned_lean435_nested_decl(name)
            }
        }
    }

    fn inductive_siblings(&self, ty_name: u32) -> Option<&'a [u32]> {
        match *self {
            Self::FullDag(dag) => dag.inductive_siblings(ty_name),
            Self::DeltaOverlay { checkpoint, overlay } => {
                overlay.inductive_siblings.get(&ty_name).map(Vec::as_slice)
                    .or_else(|| checkpoint.verified_base_decl_ids.contains(&ty_name).then(|| checkpoint.base_dag.inductive_siblings(ty_name)).flatten())
            }
        }
    }

    fn hash_name_into(&self, name: u32, hasher: &mut blake3::Hasher) {
        match *self {
            Self::FullDag(dag) => dag.names().hash_into(name, hasher),
            Self::DeltaOverlay { checkpoint, overlay } => {
                if (name & DELTA_NAME_BIT) == 0 {
                    checkpoint.base_dag.names().hash_into(name, hasher);
                    return;
                }
                let disp = overlay.display_delta_name(name);
                if disp.is_empty() { hasher.update(&0u64.to_le_bytes()); return; }
                let segs: Vec<&str> = disp.split('.').collect();
                hasher.update(&(segs.len() as u64).to_le_bytes());
                for seg in segs {
                    let (kind, s, v) = parse_delta_seg(seg);
                    if kind == 2 { hasher.update(&[2u8]); hasher.update(&v.to_le_bytes()); }
                    else { hasher.update(&[1u8]); hasher.update(&(s.len() as u64).to_le_bytes()); hasher.update(s.as_bytes()); }
                }
            }
        }
    }

    fn cmp_names(&self, a: u32, b: u32) -> core::cmp::Ordering {
        if a == b { return core::cmp::Ordering::Equal; }
        match *self {
            Self::FullDag(dag) => dag.names().cmp_names(a, b),
            Self::DeltaOverlay { checkpoint, overlay: _ } => {
                if (a & DELTA_NAME_BIT) == 0 && (b & DELTA_NAME_BIT) == 0 {
                    return checkpoint.base_dag.names().cmp_names(a, b);
                }
                let (da, db) = (self.names().display(a), self.names().display(b));
                let sa: Vec<_> = if da.is_empty() { Vec::new() } else { da.split('.').map(parse_delta_seg).collect() };
                let sb: Vec<_> = if db.is_empty() { Vec::new() } else { db.split('.').map(parse_delta_seg).collect() };
                for (xa, xb) in sa.iter().zip(sb.iter()) {
                    let ord = match (xa.0, xb.0) {
                        (1, 1) => xa.1.cmp(xb.1), (2, 2) => xa.2.cmp(&xb.2),
                        (1, 2) => core::cmp::Ordering::Less, (2, 1) => core::cmp::Ordering::Greater,
                        _ => core::cmp::Ordering::Equal,
                    };
                    if ord != core::cmp::Ordering::Equal { return ord; }
                }
                sa.len().cmp(&sb.len())
            }
        }
    }

    fn compute_level_merkle_digest(&self, id: u64, memo: &mut BTreeMap<u64, [u8; 32]>, depth: usize) -> Result<[u8; 32], NoStdKernelError> {
        if depth > MAX_NOSTD_EXPR_DEPTH { return kfail(E_KERNEL_DEPTH_EXCEEDED, "universe level depth exceeded while computing Merkle digest"); }
        if let Some(&d) = memo.get(&id) { return Ok(d); }
        let lvl = self.get_level(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling universe level id 0x{id:x}")))?;
        let nd = depth.saturating_add(1);
        let digest = match lvl {
            ExportLevel::Zero => hash_tagged(b"noble-pcc-optb-level/v1\0zero", &[]),
            ExportLevel::Succ(a) => hash_tagged(b"noble-pcc-optb-level/v1\0succ:", &[&self.compute_level_merkle_digest(a, memo, nd)?]),
            ExportLevel::Max(a, b) => hash_tagged(b"noble-pcc-optb-level/v1\0max:", &[&self.compute_level_merkle_digest(a, memo, nd)?, &self.compute_level_merkle_digest(b, memo, nd)?]),
            ExportLevel::IMax(a, b) => hash_tagged(b"noble-pcc-optb-level/v1\0imax:", &[&self.compute_level_merkle_digest(a, memo, nd)?, &self.compute_level_merkle_digest(b, memo, nd)?]),
            ExportLevel::Param(nm) => {
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-level/v1\0param:");
                self.hash_name_into(nm, &mut h);
                *h.finalize().as_bytes()
            }
        };
        memo.insert(id, digest);
        Ok(digest)
    }

    fn compute_expr_merkle_digest(
        &self,
        id: u64,
        level_memo: &mut BTreeMap<u64, [u8; 32]>,
        expr_memo: &mut BTreeMap<u64, [u8; 32]>,
        depth: usize,
    ) -> Result<[u8; 32], NoStdKernelError> {
        if depth > MAX_NOSTD_EXPR_DEPTH { return kfail(E_KERNEL_DEPTH_EXCEEDED, "expression depth exceeded while computing Merkle digest"); }
        match *self {
            Self::FullDag(dag) => return dag.expr_merkle_digest(id).map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay { checkpoint, overlay: _ } if (id & DELTA_ID_BIT) == 0 => {
                return checkpoint.base_dag.expr_merkle_digest(id).map_err(|e| NoStdKernelError::new(e.code, e.message));
            }
            Self::DeltaOverlay { checkpoint: _, overlay: _ } => {}
        }
        if let Some(&d) = expr_memo.get(&id) { return Ok(d); }
        let expr = self.get_expr(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expression id 0x{id:x}")))?;
        let nd = depth.saturating_add(1);
        let digest = match expr {
            ExportExpr::MData { inner } => self.compute_expr_merkle_digest(*inner, level_memo, expr_memo, nd)?,
            ExportExpr::BVar(v) => hash_tagged(b"noble-pcc-optb-expr/v2\0bvar:", &[&v.to_le_bytes()]),
            ExportExpr::Sort(lid) => hash_tagged(b"noble-pcc-optb-expr/v2\0sort:", &[&self.compute_level_merkle_digest(*lid, level_memo, 0)?]),
            ExportExpr::Const { name, us } => {
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0const:");
                self.hash_name_into(*name, &mut h);
                h.update(&(us.len() as u64).to_le_bytes());
                for &u in us { h.update(&self.compute_level_merkle_digest(u, level_memo, 0)?); }
                *h.finalize().as_bytes()
            }
            ExportExpr::App { fn_expr: a, arg_expr: b }
            | ExportExpr::Lam { binder_name: _, binder_info: _, ty: a, body: b }
            | ExportExpr::ForallE { binder_name: _, binder_info: _, ty: a, body: b } => {
                let tag: &[u8] = match expr {
                    ExportExpr::App { fn_expr: _, arg_expr: _ } => b"noble-pcc-optb-expr/v2\0app:",
                    ExportExpr::Lam { binder_name: _, binder_info: _, ty: _, body: _ } => b"noble-pcc-optb-expr/v2\0lam:",
                    _ => b"noble-pcc-optb-expr/v2\0forall:",
                };
                let (ah, bh) = (self.compute_expr_merkle_digest(*a, level_memo, expr_memo, nd)?, self.compute_expr_merkle_digest(*b, level_memo, expr_memo, nd)?);
                hash_tagged(tag, &[&ah, &bh])
            }
            ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => {
                let (th, vh, bh) = (
                    self.compute_expr_merkle_digest(*ty, level_memo, expr_memo, nd)?,
                    self.compute_expr_merkle_digest(*val, level_memo, expr_memo, nd)?,
                    self.compute_expr_merkle_digest(*body, level_memo, expr_memo, nd)?,
                );
                hash_tagged(b"noble-pcc-optb-expr/v2\0let:", &[&th, &vh, &bh])
            }
            ExportExpr::Proj { type_name, idx, struct_expr } => {
                let sh = self.compute_expr_merkle_digest(*struct_expr, level_memo, expr_memo, nd)?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0proj:");
                self.hash_name_into(*type_name, &mut h);
                h.update(&idx.to_le_bytes());
                h.update(&sh);
                *h.finalize().as_bytes()
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) | ExportExpr::Lit(ExportLit::StrVal(s)) => {
                let tag: &[u8] = match expr {
                    ExportExpr::Lit(ExportLit::NatVal(_)) => b"noble-pcc-optb-expr/v2\0nat:",
                    _ => b"noble-pcc-optb-expr/v2\0str:",
                };
                hash_tagged(tag, &[&(s.len() as u64).to_le_bytes(), s.as_bytes()])
            }
        };
        expr_memo.insert(id, digest);
        Ok(digest)
    }

    fn collect_expr_const_deps(&self, root_id: u64, deps: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> {
        collect_expr_deps_in_env(self, root_id, false, deps).map_err(|e| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, e.message))
    }

    fn hash_name_list(&self, ids: &[u32], hasher: &mut blake3::Hasher) {
        hasher.update(&(ids.len() as u64).to_le_bytes());
        for &id in ids { self.hash_name_into(id, hasher); }
    }

    fn compute_transitive_decl_digest_inner(
        &self,
        name: u32,
        visiting: &mut BTreeSet<u32>,
        decl_memo: &mut BTreeMap<u32, [u8; 32]>,
        level_memo: &mut BTreeMap<u64, [u8; 32]>,
        expr_memo: &mut BTreeMap<u64, [u8; 32]>,
        decl_depth: usize,
    ) -> Result<([u8; 32], bool), NoStdKernelError> {
        if decl_depth > MAX_NOSTD_EXPR_DEPTH { return kfail(E_KERNEL_DEPTH_EXCEEDED, "declaration depth exceeded while computing transitive Merkle digest"); }
        if visiting.contains(&name) {
            let mut cyc = blake3::Hasher::new();
            cyc.update(b"noble-pcc-optb-cycle/v1\0");
            self.hash_name_into(name, &mut cyc);
            return Ok((*cyc.finalize().as_bytes(), true));
        }
        if let Some(&cached) = decl_memo.get(&name) { return Ok((cached, false)); }
        let decl = self.get_decl(name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("declaration `{}` absent from kernel environment", self.names().display(name))))?;
        let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *decl;

        visiting.insert(name);
        let mut hasher = blake3::Hasher::new();
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_str().as_bytes());
        hasher.update(&[0u8]);
        self.hash_name_into(name, &mut hasher);
        self.hash_name_list(level_params, &mut hasher);

        let mut deps = BTreeSet::new();
        hasher.update(&self.compute_expr_merkle_digest(type_expr, level_memo, expr_memo, 0)?);
        self.collect_expr_const_deps(type_expr, &mut deps)?;
        match value_expr {
            Some(v) => {
                hasher.update(&[1u8]);
                hasher.update(&self.compute_expr_merkle_digest(v, level_memo, expr_memo, 0)?);
                self.collect_expr_const_deps(v, &mut deps)?;
            }
            None => { hasher.update(&[0u8]); }
        }

        if let Some(siblings) = self.inductive_siblings(name) {
            for &sib in siblings {
                if sib == name { continue; }
                if let Some(sdecl) = self.get_decl(sib) {
                    let ExportDecl { name: _, kind: skind, level_params: ref slps, type_expr: s_ty, value_expr: _, detail: _ } = *sdecl;
                    hasher.update(b"ind-sib:");
                    hasher.update(skind.as_str().as_bytes());
                    hasher.update(&[0u8]);
                    self.hash_name_into(sib, &mut hasher);
                    self.hash_name_list(slps, &mut hasher);
                    hasher.update(&self.compute_expr_merkle_digest(s_ty, level_memo, expr_memo, 0)?);
                    self.collect_expr_const_deps(s_ty, &mut deps)?;
                }
            }
            for &sib in siblings { deps.remove(&sib); }
        }

        let mut ordered_deps: Vec<u32> = deps.into_iter().collect();
        ordered_deps.sort_by(|&a, &b| self.cmp_names(a, b));
        let mut hit_cycle = false;
        hasher.update(&(ordered_deps.len() as u64).to_le_bytes());
        for dep in ordered_deps {
            if self.get_decl(dep).is_some() {
                let (dep_digest, dep_cyc) = self.compute_transitive_decl_digest_inner(dep, visiting, decl_memo, level_memo, expr_memo, decl_depth.saturating_add(1))?;
                hit_cycle |= dep_cyc;
                hasher.update(b"dep:");
                self.hash_name_into(dep, &mut hasher);
                hasher.update(&dep_digest);
            } else {
                hasher.update(b"ext:");
                self.hash_name_into(dep, &mut hasher);
            }
        }

        visiting.remove(&name);
        let digest = *hasher.finalize().as_bytes();
        if !hit_cycle { decl_memo.insert(name, digest); }
        Ok((digest, hit_cycle))
    }

    fn compute_transitive_decl_digest_by_id(&self, decl_id: u32) -> Result<[u8; 32], NoStdKernelError> {
        match *self {
            Self::FullDag(dag) => dag.compute_transitive_decl_digest(&dag.names().display(decl_id)).map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay { checkpoint, overlay } => {
                if !overlay.decls.contains_key(&decl_id) && checkpoint.verified_base_decl_ids.contains(&decl_id) {
                    return checkpoint.base_dag.compute_transitive_decl_digest(&checkpoint.base_dag.names().display(decl_id))
                        .map_err(|e| NoStdKernelError::new(e.code, e.message));
                }
                let (mut visiting, mut decl_memo, mut level_memo, mut expr_memo) = (BTreeSet::new(), BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
                Ok(self.compute_transitive_decl_digest_inner(decl_id, &mut visiting, &mut decl_memo, &mut level_memo, &mut expr_memo, 0)?.0)
            }
        }
    }

    fn compute_transitive_decl_digest(&self, decl_name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let id = self.names().lookup_dotted(decl_name).ok_or_else(|| {
            OptionBNoStdError::new(crate::option_b_dag::E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("declaration `{decl_name}` absent from kernel environment"))
        })?;
        self.compute_transitive_decl_digest_by_id(id).map_err(|e| OptionBNoStdError::new(e.code, e.message))
    }
}

impl AstEnvView for KernelEnvSource<'_> {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> { self.get_level(id) }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> { self.get_expr(id) }
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool { self.names().matches_dotted_str(name, expected) }
    fn display_name_view(&self, name: u32) -> String { self.names().display(name) }
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32> { self.names().lookup_dotted(dotted) }
}

struct DeltaEnvOverlay {
    delta_names: Vec<String>,
    delta_name_by_display: BTreeMap<String, u32>,
    levels: Vec<ExportLevel>,
    exprs: Vec<ExportExpr>,
    decls: BTreeMap<u32, ExportDecl>,
    decl_order: Vec<u32>,
    inductive_siblings: BTreeMap<u32, Vec<u32>>,
}

impl DeltaEnvOverlay {
    fn display_delta_name(&self, id: u32) -> String {
        self.delta_names.get((id & !DELTA_NAME_BIT) as usize).cloned().unwrap_or_default()
    }
    fn matches_delta_name(&self, id: u32, expected: &str) -> bool {
        self.delta_names.get((id & !DELTA_NAME_BIT) as usize).is_some_and(|s| s.as_str() == expected)
    }
}

// ============================================================================
// 3. Embedded CIC Typechecker Engine
// ============================================================================

struct KernelChecker<'a, O: UnfoldObserver = NoOpUnfoldObserver> {
    dag: KernelEnvSource<'a>,
    limits: KernelCheckLimits,
    eval_mode: KernelEvalMode,
    observer: O,
    steps: u64,
    levels: KLevelArena<'a>,
    exprs: KExprArena<'a>,
    base_export_level_map: Option<&'a BTreeMap<u64, KLevelId>>,
    base_export_expr_map: Option<&'a BTreeMap<u64, KExprId>>,
    export_level_map: BTreeMap<u64, KLevelId>,
    export_expr_map: BTreeMap<u64, KExprId>,
    lctx: Vec<LocalDecl>,
    next_fvar: u32,
    base_checked_type_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    base_inferred_type_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    base_closed_whnf_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    checked_type_cache: BTreeMap<KExprId, KExprId>,
    inferred_type_cache: BTreeMap<KExprId, KExprId>,
    closed_whnf_cache: BTreeMap<KExprId, KExprId>,
    decl_checked_type_cache: BTreeMap<KExprId, KExprId>,
    decl_inferred_type_cache: BTreeMap<KExprId, KExprId>,
    decl_whnf_cache: BTreeMap<KExprId, KExprId>,
    decl_def_eq_true_cache: BTreeSet<(KExprId, KExprId)>,
    nm_nat: Option<u32>,
    nm_nat_zero: Option<u32>,
    nm_nat_succ: Option<u32>,
    nm_string: Option<u32>,
    nm_bool_true: Option<u32>,
    nm_bool_false: Option<u32>,
    nat_pin_ok: Option<bool>,
    string_pin_ok: Option<bool>,
    nat_op_pin_ok: [Option<bool>; 8],
    env_epoch: u64,
    base_env_epoch: u64,
}

#[derive(Clone, Copy)]
enum OffsetRewrite<'s> { Instantiate(&'s [KExprId]), AbstractFVar(u32) }

impl<'a, O: UnfoldObserver> KernelChecker<'a, O> {
    fn from_parts(
        env: KernelEnvSource<'a>,
        limits: KernelCheckLimits,
        eval_mode: KernelEvalMode,
        observer: O,
        checkpoint: Option<&'a BaseEnvCheckpoint>,
        overlay_decls_len: usize,
    ) -> Self {
        let names = env.names();
        let use_base = eval_mode.uses_memos_and_fastpaths();
        let mut nat_op_pin_ok = [None; 8];
        let (base_env_epoch, env_epoch) = match checkpoint {
            Some(cp) => {
                for (slot, &val) in cp.nat_op_pin_ok.iter().enumerate() {
                    if val { nat_op_pin_ok[slot] = Some(true); }
                }
                let c = cp.closure_blake3;
                let be = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
                (be, be ^ (overlay_decls_len as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1)
            }
            None => (0, 1),
        };
        Self {
            dag: env, limits, eval_mode, observer, steps: 0,
            levels: match checkpoint { Some(cp) => KLevelArena::with_base(&cp.levels, limits.max_expr_nodes), None => KLevelArena::new(limits.max_expr_nodes) },
            exprs: match checkpoint { Some(cp) => KExprArena::with_base(&cp.exprs, limits.max_expr_nodes), None => KExprArena::new(limits.max_expr_nodes) },
            base_export_level_map: checkpoint.map(|cp| &cp.export_level_map),
            base_export_expr_map: checkpoint.map(|cp| &cp.export_expr_map),
            export_level_map: BTreeMap::new(), export_expr_map: BTreeMap::new(),
            lctx: Vec::with_capacity(64), next_fvar: 1,
            base_checked_type_cache: checkpoint.filter(|_| use_base).map(|cp| &cp.checked_type_cache),
            base_inferred_type_cache: checkpoint.filter(|_| use_base).map(|cp| &cp.inferred_type_cache),
            base_closed_whnf_cache: checkpoint.filter(|_| use_base).map(|cp| &cp.closed_whnf_cache),
            checked_type_cache: BTreeMap::new(), inferred_type_cache: BTreeMap::new(), closed_whnf_cache: BTreeMap::new(),
            decl_checked_type_cache: BTreeMap::new(), decl_inferred_type_cache: BTreeMap::new(),
            decl_whnf_cache: BTreeMap::new(), decl_def_eq_true_cache: BTreeSet::new(),
            nm_nat: names.lookup_dotted("Nat"), nm_nat_zero: names.lookup_dotted("Nat.zero"),
            nm_nat_succ: names.lookup_dotted("Nat.succ"), nm_string: names.lookup_dotted("String"),
            nm_bool_true: names.lookup_dotted("Bool.true"), nm_bool_false: names.lookup_dotted("Bool.false"),
            nat_pin_ok: checkpoint.and_then(|cp| cp.nat_pin_ok.then_some(true)),
            string_pin_ok: checkpoint.and_then(|cp| cp.string_pin_ok.then_some(true)),
            nat_op_pin_ok, env_epoch, base_env_epoch,
        }
    }

    fn new_with_mode_and_observer(dag: &'a ExportDag, limits: KernelCheckLimits, eval_mode: KernelEvalMode, observer: O) -> Self {
        Self::from_parts(KernelEnvSource::FullDag(dag), limits, eval_mode, observer, None, 0)
    }

    fn new_with_delta_mode_and_observer(
        checkpoint: &'a BaseEnvCheckpoint,
        overlay: &'a DeltaEnvOverlay,
        limits: KernelCheckLimits,
        eval_mode: KernelEvalMode,
        observer: O,
    ) -> Self {
        Self::from_parts(KernelEnvSource::DeltaOverlay { checkpoint, overlay }, limits, eval_mode, observer, Some(checkpoint), overlay.decls.len())
    }

    #[inline]
    fn lookup_closed_memo(&self, e: KExprId, kind: MemoCacheKind) -> Option<KExprId> {
        if !self.eval_mode.uses_memos_and_fastpaths() { return None; }
        let (lbr, has_fv) = (self.exprs.loose_bvar_range(e), self.exprs.has_fvar(e));
        if !is_expr_closed_for_memo(lbr, has_fv) { return None; }
        let query = ClosedTermCacheKey { env_epoch: self.env_epoch, univ_context_hash: 0, expr_id: e.0, kind };
        let (local_map, base_map) = match kind {
            MemoCacheKind::ClosedWhnf => (&self.closed_whnf_cache, self.base_closed_whnf_cache),
            MemoCacheKind::CheckedType => (&self.checked_type_cache, self.base_checked_type_cache),
            MemoCacheKind::InferredType => (&self.inferred_type_cache, self.base_inferred_type_cache),
        };
        for (map_opt, epoch, allow_base) in [(Some(local_map), self.env_epoch, false), (base_map, self.base_env_epoch, true)] {
            if let Some(&cached) = map_opt.and_then(|m| m.get(&e)) {
                let entry = ClosedTermCacheKey { env_epoch: epoch, univ_context_hash: 0, expr_id: e.0, kind };
                if decide_memo_lookup(entry, query, lbr, has_fv, allow_base, self.base_env_epoch) {
                    return Some(cached);
                }
            }
        }
        None
    }

    #[inline]
    fn budget_state(&self) -> DriverBudgetState {
        DriverBudgetState { steps: self.steps, max_steps: self.limits.max_steps, max_depth: self.limits.max_depth }
    }

    #[inline]
    fn map_driver_step_err(&self, err: DriverCoreError) -> NoStdKernelError {
        let (code, msg): (&'static str, String) = match err {
            DriverCoreError::DepthExceeded => (E_KERNEL_DEPTH_EXCEEDED, format!("kernel logical depth exceeded ({})", self.limits.max_depth)),
            DriverCoreError::FuelExhausted | DriverCoreError::InvalidLimits => (E_KERNEL_FUEL_EXHAUSTED, format!("kernel step fuel exhausted ({})", self.limits.max_steps)),
            DriverCoreError::UniverseArityMismatch => (E_KERNEL_UNIVERSE_ARITY_MISMATCH, "universe parameter arity mismatch".into()),
            DriverCoreError::InvalidNatLit => (E_KERNEL_INVALID_NAT_LIT, "invalid Nat literal".into()),
            DriverCoreError::UnboundBVar => (E_KERNEL_UNBOUND_BVAR, "unbound de Bruijn variable".into()),
            DriverCoreError::UnknownConst => (E_KERNEL_UNKNOWN_CONST, "reference to unknown constant".into()),
            DriverCoreError::NotAType => (E_KERNEL_NOT_A_TYPE, "expression is not a type (Sort u)".into()),
            DriverCoreError::NotAFunction => (E_KERNEL_NOT_A_FUNCTION, "application head is not a function (ForallE)".into()),
            DriverCoreError::TheoremNotProp => (E_KERNEL_THEOREM_NOT_PROP, "theorem type does not live in Prop (Sort 0)".into()),
            DriverCoreError::ForbiddenAxiom | DriverCoreError::ForgedAxiomDigest => (self.axiom_denial_code(), "forbidden or forged axiom".into()),
            DriverCoreError::InvalidProj => (E_KERNEL_INVALID_PROJ, "invalid structure projection".into()),
            DriverCoreError::IllegalPropElim => (E_KERNEL_ILLEGAL_PROP_ELIM, "illegal Prop elimination".into()),
            DriverCoreError::InvalidQuot => (E_KERNEL_INVALID_QUOT, "invalid quotient declaration".into()),
            DriverCoreError::InvalidInd | DriverCoreError::UnpinnedNestedInductive | DriverCoreError::UnpinnedLiteralType => (E_KERNEL_INVALID_IND, "invalid inductive declaration".into()),
            DriverCoreError::InvalidCtor | DriverCoreError::NonStrictlyPositive => (E_KERNEL_INVALID_CTOR, "invalid constructor declaration".into()),
            DriverCoreError::InvalidRec => (E_KERNEL_INVALID_REC, "invalid recursor declaration".into()),
            DriverCoreError::DuplicateLevelParam => (E_KERNEL_UNBOUND_LEVEL_PARAM, "duplicate or unbound universe level parameter".into()),
            DriverCoreError::ArenaCapacityExceeded => (E_KERNEL_ALLOC_EXCEEDED, "arena capacity exceeded".into()),
            DriverCoreError::DeclLimitExceeded => (E_KERNEL_DECL_LIMIT_EXCEEDED, "declaration limit exceeded".into()),
            DriverCoreError::TypeMismatch | DriverCoreError::InvalidDecl | DriverCoreError::DeltaBaseHashMismatch
            | DriverCoreError::DeltaBaseCountMismatch | DriverCoreError::DeltaShadowsBaseDecl
            | DriverCoreError::DeltaDuplicateDecl | DriverCoreError::DeltaDagCycle
            | DriverCoreError::StatementBindingInvalid => (E_KERNEL_TYPE_MISMATCH, "kernel driver check rejected".into()),
        };
        NoStdKernelError::new(code, msg)
    }

    fn axiom_denial_code(&self) -> &'static str {
        match self.dag {
            KernelEnvSource::FullDag(_) => E_KERNEL_FORBIDDEN_AXIOM,
            KernelEnvSource::DeltaOverlay { checkpoint: _, overlay: _ } => E_DELTA_FORBIDDEN_AXIOM,
        }
    }

    fn is_delta_decl_id(&self, name: u32) -> bool {
        match self.dag {
            KernelEnvSource::FullDag(_) => false,
            KernelEnvSource::DeltaOverlay { checkpoint: _, overlay } => overlay.decls.contains_key(&name),
        }
    }

    fn verify_pinned_builtin_ind(
        &self,
        nm_opt: Option<u32>,
        expected_ctors: usize,
        expected_is_rec: bool,
        dotted: &str,
        verify_digest: fn(bool, &[u8; 32]) -> bool,
    ) -> bool {
        let structural_ok = nm_opt.is_some_and(|nm| {
            self.dag.get_decl(nm).is_some_and(|decl| {
                decl.level_params.is_empty()
                    && matches!(
                        &decl.detail,
                        ExportDeclDetail::Ind { num_params: 0, num_indices: 0, all: _, ctors, is_rec, is_reflexive: false, num_nested: 0 }
                        if ctors.len() == expected_ctors && *is_rec == expected_is_rec
                    )
            })
        });
        self.dag.compute_transitive_decl_digest(dotted).is_ok_and(|d| verify_digest(structural_ok, &d))
    }

    fn is_pinned_lean435_nat(&mut self) -> bool {
        if let Some(c) = self.nat_pin_ok { return c; }
        let ok = self.verify_pinned_builtin_ind(self.nm_nat, 2, true, "Nat", verify_pinned_nat_digest);
        self.nat_pin_ok = Some(ok);
        ok
    }

    fn is_pinned_lean435_string(&mut self) -> bool {
        if let Some(c) = self.string_pin_ok { return c; }
        let ok = self.verify_pinned_builtin_ind(self.nm_string, 1, false, "String", verify_pinned_string_digest);
        self.string_pin_ok = Some(ok);
        ok
    }

    fn is_pinned_lean435_nat_op(&mut self, op: NatBuiltinOp) -> bool {
        if !self.is_pinned_lean435_nat() { return false; }
        let slot = op as usize;
        if let Some(c) = self.nat_op_pin_ok[slot] { return c; }
        let ok = self.dag.compute_transitive_decl_digest(op.decl_name())
            .is_ok_and(|d| verify_pinned_nat_op_digest(op as u8, true, &d));
        self.nat_op_pin_ok[slot] = Some(ok);
        ok
    }

    #[inline]
    fn consume_step(&mut self) -> Result<(), NoStdKernelError> {
        self.steps = consume_fuel(self.steps, self.limits.max_steps)
            .map_err(|_| NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, format!("kernel step fuel exhausted ({})", self.limits.max_steps)))?;
        Ok(())
    }

    #[inline]
    fn check_depth(&self, depth: usize) -> Result<(), NoStdKernelError> {
        check_depth_bound(depth, self.limits.max_depth)
            .map_err(|_| NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, format!("kernel logical depth exceeded ({})", self.limits.max_depth)))
    }

    #[inline]
    fn check_budget(&mut self, depth: usize) -> Result<(), NoStdKernelError> {
        self.steps = check_driver_depth_and_step(self.budget_state(), depth).map_err(|err| self.map_driver_step_err(err))?.steps;
        Ok(())
    }

    fn import_level(&mut self, export_id: u64, allowed_params: Option<&BTreeSet<u32>>, depth: usize) -> Result<KLevelId, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if allowed_params.is_none() {
            if (export_id & DELTA_ID_BIT) == 0 {
                if let Some(&kid) = self.base_export_level_map.and_then(|m| m.get(&export_id)) { return Ok(kid); }
            }
            if let Some(&kid) = self.export_level_map.get(&export_id) { return Ok(kid); }
        }
        let raw = self.dag.get_level(export_id)
            .ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling universe level export id {export_id}")))?;
        let nd = depth.saturating_add(1);
        let kid = match raw {
            ExportLevel::Zero => self.levels.zero(),
            ExportLevel::Succ(a) => { let ka = self.import_level(a, allowed_params, nd)?; self.levels.succ(ka)? }
            ExportLevel::Max(a, b) => {
                let (ka, kb) = (self.import_level(a, allowed_params, nd)?, self.import_level(b, allowed_params, nd)?);
                self.levels.mk_max(ka, kb)?
            }
            ExportLevel::IMax(a, b) => {
                let (ka, kb) = (self.import_level(a, allowed_params, nd)?, self.import_level(b, allowed_params, nd)?);
                self.levels.mk_imax(ka, kb)?
            }
            ExportLevel::Param(nm) => {
                if let Some(allowed) = allowed_params {
                    if !allowed.contains(&nm) {
                        return kfail(E_KERNEL_UNBOUND_LEVEL_PARAM, format!("unbound universe level parameter `{}`", self.dag.names().display(nm)));
                    }
                }
                self.levels.alloc(KLevel::Param(nm))?
            }
        };
        if allowed_params.is_none() { self.export_level_map.insert(export_id, kid); }
        Ok(kid)
    }

    fn validate_expr_level_params(&mut self, root_id: u64, allowed: &BTreeSet<u32>) -> Result<(), NoStdKernelError> {
        let mut stack = vec![root_id];
        let mut visited = BTreeSet::new();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) { continue; }
            self.consume_step()?;
            let expr = self.dag.get_expr(id)
                .ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expression export id {id}")))?;
            match expr {
                ExportExpr::Sort(lid) => { let _ = self.import_level(*lid, Some(allowed), 0)?; }
                ExportExpr::Const { name: _, us } => {
                    for &u in us { let _ = self.import_level(u, Some(allowed), 0)?; }
                }
                ExportExpr::App { fn_expr, arg_expr } => { stack.push(*fn_expr); stack.push(*arg_expr); }
                ExportExpr::Lam { binder_name: _, binder_info: _, ty, body }
                | ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body } => { stack.push(*ty); stack.push(*body); }
                ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => { stack.push(*ty); stack.push(*val); stack.push(*body); }
                ExportExpr::Proj { type_name: _, idx: _, struct_expr } => stack.push(*struct_expr),
                ExportExpr::MData { inner } => stack.push(*inner),
                ExportExpr::Lit(ExportLit::NatVal(s)) if !is_canonical_decimal_nat(s) => {
                    return kfail(E_KERNEL_INVALID_NAT_LIT, format!("non-canonical or invalid natVal literal `{s}`"));
                }
                ExportExpr::BVar(_) | ExportExpr::Lit(_) => {}
            }
        }
        Ok(())
    }

    fn import_expr(&mut self, export_id: u64, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if (export_id & DELTA_ID_BIT) == 0 {
            if let Some(&kid) = self.base_export_expr_map.and_then(|m| m.get(&export_id)) { return Ok(kid); }
        }
        if let Some(&kid) = self.export_expr_map.get(&export_id) { return Ok(kid); }
        let expr = self.dag.get_expr(export_id)
            .ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expression export id {export_id}")))?;
        let nd = depth.saturating_add(1);
        let kid = match expr {
            ExportExpr::MData { inner } => self.import_expr(*inner, nd)?,
            ExportExpr::BVar(idx) => {
                let idx32 = u32::try_from(*idx).map_err(|_| NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, "BVar index exceeds u32"))?;
                self.exprs.alloc(KExpr::BVar(idx32))?
            }
            ExportExpr::Sort(lid) => { let kl = self.import_level(*lid, None, nd)?; self.exprs.alloc(KExpr::Sort(kl))? }
            ExportExpr::Const { name, us } => {
                let mut kus = Vec::with_capacity(us.len());
                for &u in us { kus.push(self.import_level(u, None, nd)?); }
                self.exprs.alloc(KExpr::Const { name: *name, us: kus })?
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                let (kf, ka) = (self.import_expr(*fn_expr, nd)?, self.import_expr(*arg_expr, nd)?);
                self.exprs.alloc(KExpr::App(kf, ka))?
            }
            ExportExpr::Lam { binder_name, binder_info: _, ty, body } => {
                let (kt, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*body, nd)?);
                self.exprs.alloc(KExpr::Lam { name: *binder_name, ty: kt, body: kb })?
            }
            ExportExpr::ForallE { binder_name, binder_info: _, ty, body } => {
                let (kt, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*body, nd)?);
                self.exprs.alloc(KExpr::ForallE { name: *binder_name, ty: kt, body: kb })?
            }
            ExportExpr::LetE { decl_name, ty, val, body, nondep: _ } => {
                let (kt, kv, kb) = (self.import_expr(*ty, nd)?, self.import_expr(*val, nd)?, self.import_expr(*body, nd)?);
                self.exprs.alloc(KExpr::LetE { name: *decl_name, ty: kt, val: kv, body: kb })?
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) => {
                if !is_canonical_decimal_nat(s) {
                    return kfail(E_KERNEL_INVALID_NAT_LIT, format!("non-canonical or invalid natVal literal `{s}`"));
                }
                self.exprs.alloc(KExpr::Lit(KLiteral::Nat(s.clone())))?
            }
            ExportExpr::Lit(ExportLit::StrVal(s)) => self.exprs.alloc(KExpr::Lit(KLiteral::Str(s.clone())))?,
            ExportExpr::Proj { type_name, idx, struct_expr } => {
                let ks = self.import_expr(*struct_expr, nd)?;
                self.exprs.alloc(KExpr::Proj { type_name: *type_name, idx: *idx, struct_expr: ks })?
            }
        };
        self.export_expr_map.insert(export_id, kid);
        Ok(kid)
    }

    // ========================================================================
    // Substitution, Abstraction & Universe Instantiation
    // ========================================================================

    /// Instantiate `BVar(offset + i)` with `subst[i]` (where `subst` are closed w.r.t. bvars).
    fn instantiate_rev(&mut self, e: KExprId, subst: &[KExprId], offset: u32, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let mut memo = BTreeMap::new();
        self.rewrite_offset_memo(e, OffsetRewrite::Instantiate(subst), offset, depth, &mut memo)
    }

    fn instantiate1(&mut self, e: KExprId, val: KExprId) -> Result<KExprId, NoStdKernelError> {
        self.instantiate_rev(e, &[val], 0, 0)
    }

    /// Replace `FVar(fvar_id)` with `BVar(offset)` (and shift loose `BVar(i >= offset)` up by 1).
    fn abstract_fvar(&mut self, e: KExprId, fvar_id: u32, offset: u32, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let mut memo = BTreeMap::new();
        self.rewrite_offset_memo(e, OffsetRewrite::AbstractFVar(fvar_id), offset, depth, &mut memo)
    }

    fn rewrite_offset_memo(
        &mut self,
        e: KExprId,
        mode: OffsetRewrite<'_>,
        offset: u32,
        depth: usize,
        memo: &mut BTreeMap<(KExprId, u32), KExprId>,
    ) -> Result<KExprId, NoStdKernelError> {
        if self.eval_mode.uses_memos_and_fastpaths() {
            let skip = match mode {
                OffsetRewrite::Instantiate(subst) => can_skip_instantiate(self.exprs.loose_bvar_range(e), offset, subst.len()),
                OffsetRewrite::AbstractFVar(_) => can_skip_abstract_fvar(self.exprs.has_fvar(e), self.exprs.loose_bvar_range(e), offset),
            };
            if skip { return Ok(e); }
            if let Some(&cached) = memo.get(&(e, offset)) { return Ok(cached); }
        } else if let OffsetRewrite::Instantiate(subst) = mode {
            if subst.is_empty() { return Ok(e); }
        }
        self.check_budget(depth)?;
        let next_depth = depth.saturating_add(1);
        let res = match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => match mode {
                OffsetRewrite::Instantiate(subst) => {
                    let action = classify_instantiate_rev_bvar(idx, offset, subst.len()).map_err(|_| {
                        NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "de Bruijn substitution index overflow")
                    })?;
                    match action {
                        SubstBVarAction::KeepBound => {
                            check_bvar_within_depth(idx, offset).map_err(|_| {
                                NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, format!("BVar({idx}) exceeds binder offset {offset}"))
                            })?;
                            e
                        }
                        SubstBVarAction::ReplaceWithSubst { subst_pos } => subst[subst_pos],
                        SubstBVarAction::ShiftDown { new_idx } => self.exprs.alloc(KExpr::BVar(new_idx))?,
                    }
                }
                OffsetRewrite::AbstractFVar(_) => {
                    let shifted = shift_bvar_up_for_abstract(idx, offset).map_err(|_| {
                        NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "de Bruijn abstraction shift overflow")
                    })?;
                    if shifted == idx { e } else { self.exprs.alloc(KExpr::BVar(shifted))? }
                }
            },
            KExpr::FVar(id) => match mode {
                OffsetRewrite::AbstractFVar(fvar_id) if id == fvar_id => self.exprs.alloc(KExpr::BVar(offset))?,
                OffsetRewrite::Instantiate(_) | OffsetRewrite::AbstractFVar(_) => e,
            },
            KExpr::App(f, a) => {
                let nf = self.rewrite_offset_memo(f, mode, offset, next_depth, memo)?;
                let na = self.rewrite_offset_memo(a, mode, offset, next_depth, memo)?;
                if nf == f && na == a { e } else { self.exprs.alloc(KExpr::App(nf, na))? }
            }
            KExpr::Lam { name, ty, body } | KExpr::ForallE { name, ty, body } => {
                let is_lam = matches!(self.exprs.get(e), KExpr::Lam { name: _, ty: _, body: _ });
                let next_off = checked_next_binder_offset(offset)
                    .map_err(|_| NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "binder offset overflow"))?;
                let nt = self.rewrite_offset_memo(ty, mode, offset, next_depth, memo)?;
                let nb = self.rewrite_offset_memo(body, mode, next_off, next_depth, memo)?;
                if nt == ty && nb == body {
                    e
                } else if is_lam {
                    self.exprs.alloc(KExpr::Lam { name, ty: nt, body: nb })?
                } else {
                    self.exprs.alloc(KExpr::ForallE { name, ty: nt, body: nb })?
                }
            }
            KExpr::LetE { name, ty, val, body } => {
                let next_off = checked_next_binder_offset(offset)
                    .map_err(|_| NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "binder offset overflow"))?;
                let nt = self.rewrite_offset_memo(ty, mode, offset, next_depth, memo)?;
                let nv = self.rewrite_offset_memo(val, mode, offset, next_depth, memo)?;
                let nb = self.rewrite_offset_memo(body, mode, next_off, next_depth, memo)?;
                if nt == ty && nv == val && nb == body {
                    e
                } else {
                    self.exprs.alloc(KExpr::LetE { name, ty: nt, val: nv, body: nb })?
                }
            }
            KExpr::Proj { type_name, idx, struct_expr } => {
                let ns = self.rewrite_offset_memo(struct_expr, mode, offset, next_depth, memo)?;
                if ns == struct_expr { e } else { self.exprs.alloc(KExpr::Proj { type_name, idx, struct_expr: ns })? }
            }
            KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => e,
        };
        if self.eval_mode.uses_memos_and_fastpaths() && memo.len() < 65_536 {
            memo.insert((e, offset), res);
        }
        Ok(res)
    }

    fn inst_expr_levels(&mut self, e: KExprId, params: &[u32], args: &[KLevelId], depth: usize) -> Result<KExprId, NoStdKernelError> {
        if params.len() != args.len() {
            return kfail(E_KERNEL_UNIVERSE_ARITY_MISMATCH, format!("universe expression instantiation arity mismatch: expected {} args, got {}", params.len(), args.len()));
        }
        if params.is_empty() { return Ok(e); }
        self.check_depth(depth)?;
        self.consume_step()?;
        let nd = depth.saturating_add(1);
        match self.exprs.get(e).clone() {
            KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Lit(_) => Ok(e),
            KExpr::Sort(l) => {
                let nl = self.levels.inst_levels(l, params, args, 0)?;
                if nl == l { Ok(e) } else { self.exprs.alloc(KExpr::Sort(nl)) }
            }
            KExpr::Const { name, us } => {
                let mut changed = false;
                let mut nus = Vec::with_capacity(us.len());
                for u in us {
                    let nu = self.levels.inst_levels(u, params, args, 0)?;
                    changed |= nu != u;
                    nus.push(nu);
                }
                if !changed { Ok(e) } else { self.exprs.alloc(KExpr::Const { name, us: nus }) }
            }
            KExpr::App(f, a) => {
                let (nf, na) = (self.inst_expr_levels(f, params, args, nd)?, self.inst_expr_levels(a, params, args, nd)?);
                if nf == f && na == a { Ok(e) } else { self.exprs.alloc(KExpr::App(nf, na)) }
            }
            KExpr::Lam { name, ty, body } | KExpr::ForallE { name, ty, body } => {
                let is_lam = matches!(self.exprs.get(e), KExpr::Lam { name: _, ty: _, body: _ });
                let (nt, nb) = (self.inst_expr_levels(ty, params, args, nd)?, self.inst_expr_levels(body, params, args, nd)?);
                if nt == ty && nb == body { Ok(e) }
                else if is_lam { self.exprs.alloc(KExpr::Lam { name, ty: nt, body: nb }) }
                else { self.exprs.alloc(KExpr::ForallE { name, ty: nt, body: nb }) }
            }
            KExpr::LetE { name, ty, val, body } => {
                let (nt, nv, nb) = (
                    self.inst_expr_levels(ty, params, args, nd)?,
                    self.inst_expr_levels(val, params, args, nd)?,
                    self.inst_expr_levels(body, params, args, nd)?,
                );
                if nt == ty && nv == val && nb == body { Ok(e) } else { self.exprs.alloc(KExpr::LetE { name, ty: nt, val: nv, body: nb }) }
            }
            KExpr::Proj { type_name, idx, struct_expr } => {
                let ns = self.inst_expr_levels(struct_expr, params, args, nd)?;
                if ns == struct_expr { Ok(e) } else { self.exprs.alloc(KExpr::Proj { type_name, idx, struct_expr: ns }) }
            }
        }
    }

    fn alloc_const0(&mut self, name: u32) -> Result<KExprId, NoStdKernelError> {
        self.exprs.alloc(KExpr::Const { name, us: Vec::new() })
    }

    fn push_local(&mut self, ty: KExprId, val: Option<KExprId>) -> Result<(u32, KExprId), NoStdKernelError> {
        let id = self.next_fvar;
        self.next_fvar = self.next_fvar.checked_add(1).ok_or_else(|| alloc_err("local FVar counter overflow"))?;
        self.lctx.push(LocalDecl { id, ty, val });
        Ok((id, self.exprs.alloc(KExpr::FVar(id))?))
    }

    fn lookup_local(&self, id: u32) -> Option<LocalDecl> {
        self.lctx.iter().rev().find(|d| d.id == id).copied()
    }

    // ========================================================================
    // Weak Head Normal Form (`whnf_core` & full `whnf`)
    // ========================================================================

    fn eval_nat_u128(&mut self, e: KExprId, depth: usize) -> Result<Option<u128>, NoStdKernelError> {
        let w = self.whnf(e, depth.saturating_add(1))?;
        match self.exprs.get(w).clone() {
            KExpr::Lit(KLiteral::Nat(s)) => Ok(parse_nat_u128(&s)),
            KExpr::Const { name, us } if us.is_empty() && Some(name) == self.nm_nat_zero => Ok(Some(0)),
            KExpr::App(f, a) => {
                if let KExpr::Const { name, us } = self.exprs.get(f) {
                    if us.is_empty() && Some(*name) == self.nm_nat_succ {
                        return Ok(self.eval_nat_u128(a, depth.saturating_add(1))?.and_then(|n| n.checked_add(1)));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn try_reduce_nat_builtin(&mut self, name: u32, args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        if args.len() != 2 { return Ok(None); }
        let names = self.dag.names();
        let Some(op) = NatBuiltinOp::ALL.into_iter().find(|op| names.matches_dotted_str(name, op.decl_name())) else { return Ok(None); };
        let pinned = self.is_pinned_lean435_nat_op(op);
        if !pinned { return Ok(None); }
        let Some(a) = self.eval_nat_u128(args[0], depth.saturating_add(1))? else { return Ok(None); };
        let Some(b) = self.eval_nat_u128(args[1], depth.saturating_add(1))? else { return Ok(None); };
        match eval_pinned_nat_builtin(op.to_core_op(), pinned, a, b) {
            NatBuiltinOutcome::BoolVal(flag) => match if flag { self.nm_bool_true } else { self.nm_bool_false } {
                Some(bn) => Ok(Some(self.alloc_const0(bn)?)),
                None => Ok(None),
            },
            NatBuiltinOutcome::NatVal(v) => Ok(Some(self.exprs.alloc(KExpr::Lit(KLiteral::Nat(v.to_string())))?)),
            NatBuiltinOutcome::FallbackToCic => Ok(None),
        }
    }

    fn expand_nat_lit_step(&mut self, e: KExprId) -> Result<Option<KExprId>, NoStdKernelError> {
        let KExpr::Lit(KLiteral::Nat(s)) = self.exprs.get(e).clone() else { return Ok(None); };
        let is_canon = is_canonical_decimal_nat_bytes(s.as_bytes());
        let is_pinned = is_canon && self.is_pinned_lean435_nat();
        match guard_nat_lit_expand(is_canon, is_pinned) {
            Err(_) => return kfail(E_KERNEL_INVALID_NAT_LIT, format!("non-canonical or invalid natVal literal `{s}`")),
            Ok(false) => return Ok(None),
            Ok(true) => {}
        }
        if s == "0" {
            return match self.nm_nat_zero { Some(z) => Ok(Some(self.alloc_const0(z)?)), None => Ok(None) };
        }
        let (Some(succ), Some(prev)) = (self.nm_nat_succ, dec_decimal_str(&s)) else { return Ok(None); };
        let succ_c = self.alloc_const0(succ)?;
        let prev_e = self.exprs.alloc(KExpr::Lit(KLiteral::Nat(prev)))?;
        Ok(Some(self.exprs.alloc(KExpr::App(succ_c, prev_e))?))
    }

    fn expand_structure_to_ctor(&mut self, ind_name: u32, major: KExprId, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let Some(ind_decl) = self.dag.get_decl(ind_name) else { return Ok(None); };
        let ExportDeclDetail::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive: _, num_nested } = ind_decl.detail else { return Ok(None); };
        let is_struct_target = is_valid_struct_proj_target(is_rec, num_indices, ctors.len(), all.len(), num_nested);
        if !is_struct_target { return Ok(None); }
        let ctor_name = ctors[0];
        let Some(ctor_decl) = self.dag.get_decl(ctor_name) else { return Ok(None); };
        let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields } = ctor_decl.detail else { return Ok(None); };
        let nd = depth.saturating_add(1);
        let major_ty = self.infer_type_core(major, false, nd)?;
        let major_ty_whnf = self.whnf(major_ty, nd)?;
        let major_is_prop = self.is_prop_type(major_ty_whnf, depth)?;
        let (ty_head, ty_args) = self.exprs.decompose_app(major_ty_whnf);
        let KExpr::Const { name: ty_ind, us: ty_us } = self.exprs.get(ty_head).clone() else { return Ok(None); };
        if !guard_struct_eta_expand(is_struct_target, major_is_prop, ty_ind == ind_name, ty_args.len(), num_params) {
            return Ok(None);
        }
        let ctor_c = self.exprs.alloc(KExpr::Const { name: ctor_name, us: ty_us })?;
        let mut res = self.exprs.mk_apps(ctor_c, &ty_args)?;
        for idx in 0..num_fields {
            let proj = self.exprs.alloc(KExpr::Proj { type_name: ind_name, idx, struct_expr: major })?;
            res = self.exprs.alloc(KExpr::App(res, proj))?;
        }
        Ok(Some(res))
    }

    fn instantiate_rec_rhs(&mut self, rec_decl: &'a ExportDecl, rhs_id: u64, rec_us: &[KLevelId], depth: usize) -> Result<KExprId, NoStdKernelError> {
        let rhs_raw = self.import_expr(rhs_id, depth)?;
        self.inst_expr_levels(rhs_raw, &rec_decl.level_params, rec_us, depth)
    }

    fn try_reduce_rec(&mut self, rec_decl: &'a ExportDecl, rec_us: &[KLevelId], args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } = rec_decl.detail else { return Ok(None); };
        let Some(RecReductionLayout { pm_end, major_idx, tail_start }) = compute_rec_reduction_layout(
            num_params, num_motives, num_minors, num_indices, args.len(), rec_decl.level_params.len(), rec_us.len(),
        ).map_err(|_| NoStdKernelError::new(
            E_KERNEL_UNIVERSE_ARITY_MISMATCH,
            format!("recursor `{}` expects {} universe args, got {}", self.dag.names().display(rec_decl.name), rec_decl.level_params.len(), rec_us.len()),
        ))? else { return Ok(None); };
        let verified_major_idx = check_inductive_recursor_major_bounds(num_params, num_motives, num_minors, num_indices, args.len())
            .map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, format!("recursor `{}` major-premise index out of bounds (args={})", self.dag.names().display(rec_decl.name), args.len())))?;
        if verified_major_idx != major_idx { return kfail(E_KERNEL_INVALID_REC, "recursor major index invariant mismatch"); }
        let major_raw = args[verified_major_idx];
        let nd = depth.saturating_add(1);

        // K-like reduction (e.g. Eq.rec) when major is any proof of `I params indices`
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let major_ty = self.infer_type_core(major_raw, false, nd)?;
            let major_ty_whnf = self.whnf(major_ty, nd)?;
            let (ty_head, _) = self.exprs.decompose_app(major_ty_whnf);
            if let KExpr::Const { name: ind_name, us: ind_us } = self.exprs.get(ty_head).clone() {
                let ind_matches = ind_name == all[0];
                let ctor_lp_ok = self.dag.get_decl(rules[0].ctor).is_some_and(|cd| cd.level_params.len() == ind_us.len());
                if ind_matches && ctor_lp_ok {
                    let ctor_c = self.exprs.alloc(KExpr::Const { name: rules[0].ctor, us: ind_us })?;
                    let ctor_app = self.exprs.mk_apps(ctor_c, &args[..num_params as usize])?;
                    let ctor_ty = self.infer_type_core(ctor_app, false, nd)?;
                    let types_eq = self.is_def_eq_core(ctor_ty, major_ty_whnf, nd)?;
                    if guard_k_like_reduction(k, rules.len(), rules[0].nfields, all.len(), ind_matches, ctor_lp_ok, types_eq) {
                        let rhs_inst = self.instantiate_rec_rhs(rec_decl, rules[0].rhs, rec_us, nd)?;
                        let out = self.exprs.mk_apps(rhs_inst, &args[..pm_end])?;
                        return Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?));
                    }
                }
            }
        }

        let mut major = self.whnf(major_raw, nd)?;
        if let Some(expanded) = self.expand_nat_lit_step(major)? { major = expanded; }
        let (mut m_head, mut m_args) = self.exprs.decompose_app(major);
        let is_ctor = matches!(self.exprs.get(m_head), KExpr::Const { name, us: _ } if rules.iter().any(|r| r.ctor == *name));
        if !is_ctor && all.len() == 1 {
            if let Some(eta_ctor) = self.expand_structure_to_ctor(all[0], major, nd)? {
                (m_head, m_args) = self.exprs.decompose_app(eta_ctor);
            }
        }
        let KExpr::Const { name: ctor_name, us: _ } = *self.exprs.get(m_head) else { return Ok(None); };
        let Some(rule) = rules.iter().find(|r| r.ctor == ctor_name) else { return Ok(None); };
        let Some((fields_start, fields_end)) = validate_iota_ctor_args(num_params, rule.nfields, m_args.len()) else { return Ok(None); };
        let rhs_inst = self.instantiate_rec_rhs(rec_decl, rule.rhs, rec_us, nd)?;
        let out = self.exprs.mk_apps(rhs_inst, &args[..pm_end])?;
        let out = self.exprs.mk_apps(out, &m_args[fields_start..fields_end])?;
        Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?))
    }

    fn try_reduce_quot(&mut self, qkind: QuotKind, args: &[KExprId], depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let core_qkind = match qkind {
            QuotKind::Type => CoreQuotKind::Type, QuotKind::Ctor => CoreQuotKind::Ctor,
            QuotKind::Lift => CoreQuotKind::Lift, QuotKind::Ind => CoreQuotKind::Ind,
        };
        let Some(QuotReductionLayout { f_idx: _, major_idx, tail_start: _ }) = guard_quot_reduction(core_qkind, args.len(), true, 3) else {
            return Ok(None);
        };
        let major = self.whnf(args[major_idx], depth.saturating_add(1))?;
        let (m_head, m_args) = self.exprs.decompose_app(major);
        let is_quot_ctor = match *self.exprs.get(m_head) {
            KExpr::Const { name, us: _ } => self.dag.get_decl(name).is_some_and(|d| matches!(d.detail, ExportDeclDetail::Quot { quot_kind: QuotKind::Ctor })),
            _ => false,
        };
        let Some(QuotReductionLayout { f_idx, major_idx: _, tail_start }) = guard_quot_reduction(core_qkind, args.len(), is_quot_ctor, m_args.len()) else {
            return Ok(None);
        };
        let out = self.exprs.alloc(KExpr::App(args[f_idx], m_args[2]))?;
        Ok(Some(self.exprs.mk_apps(out, &args[tail_start..])?))
    }

    fn try_reduce_proj(&mut self, type_name: u32, idx: u64, struct_expr: KExprId, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let s = self.whnf(struct_expr, depth.saturating_add(1))?;
        let (head, args) = self.exprs.decompose_app(s);
        let KExpr::Const { name: ctor_name, us: _ } = *self.exprs.get(head) else { return Ok(None); };
        let Some(ctor_decl) = self.dag.get_decl(ctor_name) else { return Ok(None); };
        let ExportDeclDetail::Ctor { induct, cidx: _, num_params, num_fields } = ctor_decl.detail else { return Ok(None); };
        Ok(guard_proj_reduction(induct, type_name, idx, num_params, num_fields, args.len()).map(|pos| args[pos]))
    }

    #[inline]
    fn step_whnf(&mut self, depth: usize, input: WhnfStepInput) -> Result<WhnfStepAction, NoStdKernelError> {
        let (next_budget, action) = whnf_driver_step(self.budget_state(), depth, input)
            .map_err(|err| self.map_driver_step_err(err))?;
        self.steps = next_budget.steps;
        Ok(action)
    }

    /// Single WHNF-core reduction step for `KExpr::App`; returns `(expr, should_continue)`.
    fn whnf_core_app(&mut self, e: KExprId, depth: usize) -> Result<(KExprId, bool), NoStdKernelError> {
        let nd = depth.saturating_add(1);
        let (head, args) = self.exprs.decompose_app(e);
        let head_w = self.whnf_core(head, nd)?;
        let head_is_lam = matches!(self.exprs.get(head_w), KExpr::Lam { name: _, ty: _, body: _ });
        let (mut lam_chain, mut lam_body) = (0usize, head_w);
        if head_is_lam {
            let max_beta_batch = if self.eval_mode.uses_memos_and_fastpaths() { args.len() } else { args.len().min(1) };
            while lam_chain < max_beta_batch {
                if let KExpr::Lam { name: _, ty: _, body } = *self.exprs.get(lam_body) {
                    lam_body = body;
                    lam_chain = lam_chain.saturating_add(1);
                } else { break; }
            }
        }
        let const_head = match self.exprs.get(head_w).clone() {
            KExpr::Const { name, us } => Some((name, us)),
            _ => None,
        };
        let (head_is_rec, head_is_quot, head_is_def_no_us) = match const_head {
            Some((name, ref us)) => match self.dag.get_decl(name).map(|d| &d.detail) {
                Some(ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }) => (true, false, false),
                Some(ExportDeclDetail::Quot { quot_kind: _ }) => (false, true, false),
                Some(ExportDeclDetail::Def { hints: _ }) if us.is_empty() => (false, false, true),
                _ => (false, false, false),
            },
            None => (false, false, false),
        };
        let action = self.step_whnf(depth, WhnfStepInput::App {
            head_is_lam, lam_chain_len: lam_chain, args_len: args.len(),
            head_is_rec, head_is_quot, head_is_def_no_us, head_changed: head_w != head,
        })?;
        let reduced = match action {
            WhnfStepAction::ReduceBetaBatch { applied } => {
                let inst = self.instantiate_rev(lam_body, &args[..applied], 0, nd)?;
                return Ok((self.exprs.mk_apps(inst, &args[applied..])?, true));
            }
            WhnfStepAction::TryReduceRec => match const_head {
                Some((name, us)) => match self.dag.get_decl(name) {
                    Some(decl) => self.try_reduce_rec(decl, &us, &args, nd)?,
                    None => None,
                },
                None => None,
            },
            WhnfStepAction::TryReduceQuot => match const_head.and_then(|(n, _)| self.dag.get_decl(n)) {
                Some(decl) => match decl.detail {
                    ExportDeclDetail::Quot { quot_kind } => self.try_reduce_quot(quot_kind, &args, nd)?,
                    _ => None,
                },
                None => None,
            },
            WhnfStepAction::TryReduceNatBuiltin if self.eval_mode.uses_memos_and_fastpaths() => match const_head {
                Some((name, _)) => self.try_reduce_nat_builtin(name, &args, nd)?,
                None => None,
            },
            WhnfStepAction::TryReduceNatBuiltin => None,
            WhnfStepAction::RebuildAppWithNewHead => return Ok((self.exprs.mk_apps(head_w, &args)?, false)),
            WhnfStepAction::ReturnCurrent | WhnfStepAction::ReduceZetaFVar | WhnfStepAction::ReduceZetaLet
            | WhnfStepAction::ReduceProj | WhnfStepAction::UnfoldDef => return Ok((e, false)),
        };
        if let Some(r) = reduced { return Ok((r, true)); }
        Ok((if head_w != head { self.exprs.mk_apps(head_w, &args)? } else { e }, false))
    }

    /// Core WHNF reduction (β, ζ, ι, Quot, Proj, Nat builtins) WITHOUT top-level δ-unfolding,
    /// driven by Verus-verified `lean_kernel_driver_core::whnf_driver_step` (`r[KDRV-E2E-01]`).
    fn whnf_core(&mut self, mut e: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        loop {
            match self.exprs.get(e).clone() {
                KExpr::BVar(_) | KExpr::Sort(_) | KExpr::Lit(_) | KExpr::Const { name: _, us: _ }
                | KExpr::Lam { name: _, ty: _, body: _ } | KExpr::ForallE { name: _, ty: _, body: _ } => {
                    let _ = self.step_whnf(depth, WhnfStepInput::WeakHeadValue)?;
                    return Ok(e);
                }
                KExpr::FVar(id) => {
                    let local_val = self.lookup_local(id).and_then(|ld| ld.val);
                    let action = self.step_whnf(depth, WhnfStepInput::FVar { has_local_val: local_val.is_some() })?;
                    if matches!(action, WhnfStepAction::ReduceZetaFVar) {
                        if let Some(v) = local_val { e = v; continue; }
                    }
                    return Ok(e);
                }
                KExpr::LetE { name: _, ty: _, val, body } => {
                    let _ = self.step_whnf(depth, WhnfStepInput::LetE)?;
                    e = self.instantiate1(body, val)?;
                }
                KExpr::Proj { type_name, idx, struct_expr } => {
                    let reduced = self.try_reduce_proj(type_name, idx, struct_expr, depth.saturating_add(1))?;
                    let action = self.step_whnf(depth, WhnfStepInput::Proj { reduced: reduced.is_some() })?;
                    if matches!(action, WhnfStepAction::ReduceProj) {
                        if let Some(r) = reduced { e = r; continue; }
                    }
                    return Ok(e);
                }
                KExpr::App(_, _) => {
                    let (next, cont) = self.whnf_core_app(e, depth)?;
                    if !cont { return Ok(next); }
                    e = next;
                }
            }
        }
    }

    fn try_unfold_def(&mut self, e: KExprId, context: DeltaUnfoldContext, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        let (head, args) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us } = self.exprs.get(head).clone() else { return Ok(None); };
        let Some(decl) = self.dag.get_decl(name) else { return Ok(None); };
        let (is_def_kind, has_value, expected_lps, actual_us) = (
            decl.kind == ExportDeclKind::Def, decl.value_expr.is_some(), decl.level_params.len(), us.len(),
        );
        let should_unfold = if O::IS_NOOP {
            guard_delta_unfold(is_def_kind, has_value, expected_lps, actual_us)
        } else {
            let disp = self.dag.names().display(name);
            guard_delta_unfold_observed(&mut self.observer, &disp, context, is_def_kind, has_value, expected_lps, actual_us)
        }.map_err(|_| NoStdKernelError::new(
            E_KERNEL_UNIVERSE_ARITY_MISMATCH,
            format!("def `{}` expects {} universe args, got {}", self.dag.names().display(name), expected_lps, actual_us),
        ))?;
        if !should_unfold { return Ok(None); }
        let Some(val_export_id) = decl.value_expr else { return Ok(None); };
        let nd = depth.saturating_add(1);
        let val_k = self.import_expr(val_export_id, nd)?;
        let val_inst = self.inst_expr_levels(val_k, &decl.level_params, &us, nd)?;
        Ok(Some(self.exprs.mk_apps(val_inst, &args)?))
    }

    /// Full WHNF reduction including δ-unfolding of `Def`s (with fuel-monotone closed-term memoization).
    fn whnf(&mut self, orig: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let (next_steps, next_depth) = check_whnf_step_budget_and_depth(self.steps, self.limits.max_steps, depth, self.limits.max_depth)
            .map_err(|err| match err {
                WhnfCoreError::DepthExceeded => NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, format!("kernel logical depth exceeded ({})", self.limits.max_depth)),
                _ => NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, format!("kernel step fuel exhausted ({})", self.limits.max_steps)),
            })?;
        self.steps = next_steps;
        if let Some(cached) = self.lookup_closed_memo(orig, MemoCacheKind::ClosedWhnf) { return Ok(cached); }
        let (orig_lbr, orig_has_fv) = (self.exprs.loose_bvar_range(orig), self.exprs.has_fvar(orig));
        if self.eval_mode.uses_memos_and_fastpaths() && orig_lbr == 0 {
            if let Some(&cached) = self.decl_whnf_cache.get(&orig) { return Ok(cached); }
        }
        let mut e = orig;
        loop {
            e = self.whnf_core(e, next_depth)?;
            match self.try_unfold_def(e, DeltaUnfoldContext::Whnf, next_depth)? {
                Some(unfolded) => e = unfolded,
                None => break,
            }
        }
        if self.eval_mode.uses_memos_and_fastpaths() {
            if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(orig_lbr, orig_has_fv, DriverMemoVerdict::VerifiedExpr(e.0)) {
                self.closed_whnf_cache.insert(orig, KExprId(id));
            } else if orig_lbr == 0 && self.decl_whnf_cache.len() < 65_536 {
                self.decl_whnf_cache.insert(orig, e);
            }
        }
        Ok(e)
    }

    // ========================================================================
    // Bi-Directional Type Inference (`infer_type_core`)
    // ========================================================================

    fn ensure_sort(&mut self, ty: KExprId, depth: usize) -> Result<KLevelId, NoStdKernelError> {
        let nd = depth.saturating_add(1);
        let s = self.infer_type_core(ty, true, nd)?;
        let sw = self.whnf(s, nd)?;
        match *self.exprs.get(sw) {
            KExpr::Sort(u) => Ok(u),
            _ => kfail(E_KERNEL_NOT_A_TYPE, "expression expected to be a type (Sort u)"),
        }
    }

    fn is_prop_type(&mut self, ty: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let nd = depth.saturating_add(1);
        let sort_ty = self.infer_type_core(ty, false, nd)?;
        let sw = self.whnf(sort_ty, nd)?;
        match *self.exprs.get(sw) { KExpr::Sort(u) => self.levels.is_zero(u), _ => Ok(false) }
    }

    fn check_prop_proj_field(&mut self, struct_is_prop: bool, field_ty: KExprId, type_name: u32, depth: usize, err_msg: impl FnOnce(String) -> String) -> Result<(), NoStdKernelError> {
        let is_prop = if struct_is_prop { self.is_prop_type(field_ty, depth)? } else { true };
        check_proj_prop_field_guard(struct_is_prop, is_prop)
            .map_err(|_| NoStdKernelError::new(E_KERNEL_ILLEGAL_PROP_ELIM, err_msg(self.dag.names().display(type_name))))
    }

    fn infer_proj_type(&mut self, type_name: u32, idx: u64, struct_expr: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let nd = depth.saturating_add(1);
        let s_ty = self.infer_type_core(struct_expr, check, nd)?;
        let s_ty_whnf = self.whnf(s_ty, nd)?;
        let (head, ty_args) = self.exprs.decompose_app(s_ty_whnf);
        let KExpr::Const { name: ind_name, us: ind_us } = self.exprs.get(head).clone() else {
            return kfail(E_KERNEL_INVALID_PROJ, "Proj target does not have an inductive type");
        };
        let ind_decl = self.dag.get_decl(ind_name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_PROJ, "Proj inductive missing"))?;
        let ExportDeclDetail::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive: _, num_nested } = ind_decl.detail else {
            return kfail(E_KERNEL_INVALID_PROJ, "Proj typeName is not an inductive type");
        };
        if ctors.is_empty() {
            return kfail(E_KERNEL_INVALID_PROJ, "Proj requires a non-recursive, non-mutual, non-nested 1-constructor non-indexed structure");
        }
        let ctor_decl = self.dag.get_decl(ctors[0]).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_PROJ, "Proj constructor missing"))?;
        let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields } = ctor_decl.detail else {
            return kfail(E_KERNEL_INVALID_PROJ, "Proj constructor has wrong decl kind");
        };
        check_proj_header_typing(ProjTypingInput {
            ind_matches_type_name: ind_name == type_name, is_rec, num_indices, ctors_len: ctors.len(),
            all_len: all.len(), num_nested, ty_args_len: ty_args.len(), num_params, proj_idx: idx, num_fields,
            ind_us_len: ind_us.len(), ctor_lps_len: ctor_decl.level_params.len(),
        }).map_err(|err| match err {
            IndCoreError::LevelArityMismatch => NoStdKernelError::new(
                E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                format!("Proj constructor `{}` expects {} universe args, got {}", self.dag.names().display(ctor_decl.name), ctor_decl.level_params.len(), ind_us.len()),
            ),
            _ => NoStdKernelError::new(E_KERNEL_INVALID_PROJ, "Proj requires a valid non-recursive, non-mutual, non-nested 1-constructor non-indexed structure"),
        })?;
        let ctor_ty_raw = self.import_expr(ctor_decl.type_expr, nd)?;
        let mut cur_ty = self.inst_expr_levels(ctor_ty_raw, &ctor_decl.level_params, &ind_us, nd)?;
        for &parg in &ty_args {
            cur_ty = self.whnf(cur_ty, nd)?;
            let KExpr::ForallE { name: _, ty: _, body } = *self.exprs.get(cur_ty) else {
                return kfail(E_KERNEL_INVALID_PROJ, "malformed structure constructor parameter telescope");
            };
            cur_ty = self.instantiate1(body, parg)?;
        }
        let struct_is_prop = self.is_prop_type(s_ty_whnf, nd)?;
        for prev_i in 0..idx {
            cur_ty = self.whnf(cur_ty, nd)?;
            let KExpr::ForallE { name: _, ty: prev_ty, body } = *self.exprs.get(cur_ty) else {
                return kfail(E_KERNEL_INVALID_PROJ, "malformed structure constructor field telescope");
            };
            self.check_prop_proj_field(struct_is_prop, prev_ty, type_name, nd, |tn| {
                format!("illegal projection from Prop structure `{tn}` across non-Prop prior field {prev_i}")
            })?;
            let prev_proj = self.exprs.alloc(KExpr::Proj { type_name, idx: prev_i, struct_expr })?;
            cur_ty = self.instantiate1(body, prev_proj)?;
        }
        cur_ty = self.whnf(cur_ty, nd)?;
        let KExpr::ForallE { name: _, ty: field_ty, body: _ } = *self.exprs.get(cur_ty) else {
            return kfail(E_KERNEL_INVALID_PROJ, "malformed structure field type");
        };
        self.check_prop_proj_field(struct_is_prop, field_ty, type_name, nd, |tn| {
            format!("illegal projection of non-Prop field {idx} from Prop structure `{tn}`")
        })?;
        Ok(field_ty)
    }

    fn infer_type_core(&mut self, e: KExprId, check: bool, depth: usize) -> Result<KExprId, NoStdKernelError> {
        let memo_kind = if check { MemoCacheKind::CheckedType } else { MemoCacheKind::InferredType };
        let (e_lbr, e_has_fv) = (self.exprs.loose_bvar_range(e), self.exprs.has_fvar(e));
        let cached_opt = self.lookup_closed_memo(e, memo_kind);
        let cache_key = ClosedTermCacheKey { env_epoch: self.env_epoch, univ_context_hash: 0, expr_id: e.0, kind: memo_kind };
        let (next_budget, enter_action) = infer_type_driver_step(
            self.budget_state(), depth,
            InferStepInput::Enter {
                has_cached_hit: cached_opt.is_some(), cached_expr_id: cached_opt.map_or(0, |c| c.0),
                entry_key: cache_key, query_key: cache_key, query_loose_bvar_range: e_lbr,
                query_has_fvar: e_has_fv, allow_base_overlay: true, base_env_epoch: self.base_env_epoch,
            },
        ).map_err(|err| self.map_driver_step_err(err))?;
        self.steps = next_budget.steps;
        if let InferStepAction::ReturnCached(id) = enter_action { return Ok(KExprId(id)); }
        if self.eval_mode.uses_memos_and_fastpaths() && e_lbr == 0 {
            let local_hit = if check { self.decl_checked_type_cache.get(&e).copied() }
                else { self.decl_inferred_type_cache.get(&e).or_else(|| self.decl_checked_type_cache.get(&e)).copied() };
            if let Some(cached) = local_hit { return Ok(cached); }
        }
        let nd = depth.saturating_add(1);
        let result = match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => return kfail(E_KERNEL_UNBOUND_BVAR, format!("unbound BVar({idx}) encountered during type inference")),
            KExpr::FVar(id) => self.lookup_local(id).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, format!("unknown local FVar({id})")))?.ty,
            KExpr::Sort(u) => {
                let next_delta = check_sort_typing_level_bound(u.0, self.levels.base_len(), self.levels.nodes.len(), self.levels.max_nodes).map_err(map_level_core_err)?;
                let su = self.levels.succ(u)?;
                if self.levels.nodes.len() > next_delta { return kfail(E_KERNEL_ALLOC_EXCEEDED, "universe level arena exceeded verified Sort successor bound"); }
                let sort_ty = VerifiedSortTyping::verify(u, su).map_err(map_level_core_err)?;
                self.exprs.alloc(KExpr::Sort(sort_ty.type_level()))?
            }
            KExpr::Lit(KLiteral::Nat(s)) => {
                let present = self.nm_nat.is_some_and(|n| self.dag.get_decl(n).is_some());
                let pinned = present && self.is_pinned_lean435_nat();
                check_nat_literal_typing(s.as_bytes(), present, pinned).map_err(|err| match err {
                    IndCoreError::InvalidNatLit => NoStdKernelError::new(E_KERNEL_INVALID_NAT_LIT, format!("non-canonical or invalid natVal literal `{s}`")),
                    _ if !present => NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "Nat literal used without `Nat` declaration in export DAG"),
                    _ => NoStdKernelError::new(E_KERNEL_INVALID_IND, "Nat literal typing requires pinned Lean 4.35 `Nat` inductive (Type 0 with Nat.zero/Nat.succ)"),
                })?;
                let nm = self.nm_nat.ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "Nat literal used without `Nat` declaration in export DAG"))?;
                self.alloc_const0(nm)?
            }
            KExpr::Lit(KLiteral::Str(_)) => {
                let present = self.nm_string.is_some_and(|n| self.dag.get_decl(n).is_some());
                let pinned = present && self.is_pinned_lean435_string();
                check_string_literal_typing(present, pinned).map_err(|_| if !present {
                    NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "String literal used without `String` declaration in export DAG")
                } else {
                    NoStdKernelError::new(E_KERNEL_INVALID_IND, "String literal typing requires pinned Lean 4.35 `String` inductive (Type 0)")
                })?;
                let nm = self.nm_string.ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "String literal used without `String` declaration in export DAG"))?;
                self.alloc_const0(nm)?
            }
            KExpr::Const { name, us } => {
                let decl = self.dag.get_decl(name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("reference to undeclared constant `{}`", self.dag.names().display(name))))?;
                check_const_universe_arity(decl.level_params.len(), us.len()).map_err(|_| NoStdKernelError::new(
                    E_KERNEL_LEVEL_ARITY_MISMATCH,
                    format!("constant `{}` expects {} universe args, got {}", self.dag.names().display(name), decl.level_params.len(), us.len()),
                ))?;
                let ty_k = self.import_expr(decl.type_expr, nd)?;
                self.inst_expr_levels(ty_k, &decl.level_params, &us, nd)?
            }
            KExpr::App(f, a) => {
                let f_ty = self.infer_type_core(f, check, nd)?;
                let f_ty_whnf = self.whnf(f_ty, nd)?;
                let KExpr::ForallE { name: _, ty: dom, body: cod } = *self.exprs.get(f_ty_whnf) else {
                    let _ = check_app_typing(false, check, false);
                    return kfail(E_KERNEL_NOT_A_FUNCTION, "application head does not have a function (ForallE) type");
                };
                let arg_ok = if check {
                    let a_ty = self.infer_type_core(a, true, nd)?;
                    self.is_def_eq_core(a_ty, dom, nd)?
                } else { true };
                check_app_typing(true, check, arg_ok).map_err(|_| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, "application argument type does not match function domain"))?;
                self.instantiate1(cod, a)?
            }
            KExpr::Lam { name, ty, body } => {
                if check { let _ = self.ensure_sort(ty, nd)?; }
                let (fv_id, fv_expr) = self.push_local(ty, None)?;
                let opened = self.instantiate1(body, fv_expr)?;
                let body_ty_res = self.infer_type_core(opened, check, nd);
                self.lctx.pop();
                let abs_body_ty = self.abstract_fvar(body_ty_res?, fv_id, 0, nd)?;
                self.exprs.alloc(KExpr::ForallE { name, ty, body: abs_body_ty })?
            }
            KExpr::ForallE { name: _, ty, body } => {
                let u_ty = self.infer_type_core(ty, check, nd)?;
                let u_whnf = self.whnf(u_ty, nd)?;
                let u_opt = match *self.exprs.get(u_whnf) { KExpr::Sort(u) => Some(u), _ => None };
                check_pi_typing(u_opt.is_some(), true).map_err(|_| NoStdKernelError::new(E_KERNEL_NOT_A_TYPE, "ForallE domain is not a Sort"))?;
                let Some(u) = u_opt else { return kfail(E_KERNEL_NOT_A_TYPE, "ForallE domain is not a Sort"); };
                let (_, fv_expr) = self.push_local(ty, None)?;
                let opened = self.instantiate1(body, fv_expr)?;
                let v_res = self.infer_type_core(opened, check, nd);
                self.lctx.pop();
                let v_whnf = self.whnf(v_res?, nd)?;
                let v_opt = match *self.exprs.get(v_whnf) { KExpr::Sort(v) => Some(v), _ => None };
                check_pi_typing(true, v_opt.is_some()).map_err(|_| NoStdKernelError::new(E_KERNEL_NOT_A_TYPE, "ForallE codomain is not a Sort"))?;
                let Some(v) = v_opt else { return kfail(E_KERNEL_NOT_A_TYPE, "ForallE codomain is not a Sort"); };
                let im = self.levels.mk_imax(u, v)?;
                let (dom_is_prop, cod_is_prop, res_is_prop) = (self.levels.is_zero(u)?, self.levels.is_zero(v)?, self.levels.is_zero(im)?);
                let res_matches_imax = self.levels.is_leq(v, im, 0, 0)? && (!self.levels.is_definitely_nonzero(v, 0) || self.levels.is_leq(u, im, 0, 0)?);
                let pi_sort = VerifiedPiSortTyping::verify(dom_is_prop, cod_is_prop, res_is_prop, res_matches_imax, im).map_err(map_level_core_err)?;
                self.exprs.alloc(KExpr::Sort(pi_sort.sort_level()))?
            }
            KExpr::LetE { name: _, ty, val, body } => {
                if check {
                    let _ = self.ensure_sort(ty, nd)?;
                    let val_ty = self.infer_type_core(val, true, nd)?;
                    let eq = self.is_def_eq_core(val_ty, ty, nd)?;
                    check_let_typing(true, true, eq).map_err(|_| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, "LetE value type disagrees with declared type"))?;
                }
                let (fv_id, fv_expr) = self.push_local(ty, Some(val))?;
                let opened = self.instantiate1(body, fv_expr)?;
                let body_ty_res = self.infer_type_core(opened, check, nd);
                self.lctx.pop();
                let abs = self.abstract_fvar(body_ty_res?, fv_id, 0, nd)?;
                self.instantiate1(abs, val)?
            }
            KExpr::Proj { type_name, idx, struct_expr } => self.infer_proj_type(type_name, idx, struct_expr, check, depth)?,
        };
        if self.eval_mode.uses_memos_and_fastpaths() {
            if let DriverMemoInsertDecision::CacheExpr(id) = decide_memo_insert(e_lbr, e_has_fv, DriverMemoVerdict::VerifiedExpr(result.0)) {
                let cached_id = KExprId(id);
                self.inferred_type_cache.insert(e, cached_id);
                if check { self.checked_type_cache.insert(e, cached_id); }
            } else if e_lbr == 0 {
                if self.decl_inferred_type_cache.len() < 65_536 { self.decl_inferred_type_cache.insert(e, result); }
                if check && self.decl_checked_type_cache.len() < 65_536 { self.decl_checked_type_cache.insert(e, result); }
            }
        }
        Ok(result)
    }

    // ========================================================================
    // Definitional Equality (`is_def_eq_core`)
    // ========================================================================

    fn level_list_eq(&mut self, us1: &[KLevelId], us2: &[KLevelId]) -> Result<bool, NoStdKernelError> {
        if us1.len() != us2.len() { return Ok(false); }
        for (&u1, &u2) in us1.iter().zip(us2.iter()) { if !self.levels.is_eq(u1, u2)? { return Ok(false); } }
        Ok(true)
    }

    fn def_unfold_hint(&self, e: KExprId) -> Option<CoreReducibilityHint> {
        let (head, _) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us: _ } = *self.exprs.get(head) else { return None; };
        match self.dag.get_decl(name)?.detail {
            ExportDeclDetail::Def { hints } => Some(match hints {
                ReducibilityHint::Abbrev => CoreReducibilityHint::Abbrev,
                ReducibilityHint::Regular(h) => CoreReducibilityHint::Regular(h),
                ReducibilityHint::Opaque => CoreReducibilityHint::Opaque,
            }),
            _ => None,
        }
    }

    fn is_def_eq_args(&mut self, a1: &[KExprId], a2: &[KExprId], depth: usize) -> Result<bool, NoStdKernelError> {
        if a1.len() != a2.len() { return Ok(false); }
        for (&x, &y) in a1.iter().zip(a2.iter()) { if !self.is_def_eq_core(x, y, depth.saturating_add(1))? { return Ok(false); } }
        Ok(true)
    }

    #[inline]
    fn step_def_eq(&mut self, depth: usize, input: DefEqStepInput) -> Result<DefEqStepAction, NoStdKernelError> {
        let (next_budget, action) = is_def_eq_driver_step(self.budget_state(), depth, self.levels.base_slice(), &self.levels.nodes, input)
            .map_err(|err| self.map_driver_step_err(err))?;
        self.steps = next_budget.steps;
        Ok(action)
    }

    #[inline]
    fn check_def_eq_fuel(&mut self, t: KExprId, s: KExprId, t_arity: usize, s_arity: usize, heads_eq: bool) -> Result<bool, NoStdKernelError> {
        let (next_steps, matched) = check_def_eq_fuel_and_structural_match(self.steps, self.limits.max_steps, t.0, s.0, t_arity, s_arity, heads_eq)
            .map_err(|_| NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, format!("kernel step fuel exhausted ({})", self.limits.max_steps)))?;
        self.steps = next_steps;
        Ok(matched)
    }

    fn try_unfold_whnf(&mut self, e: KExprId, ctx: DeltaUnfoldContext, depth: usize) -> Result<Option<KExprId>, NoStdKernelError> {
        match self.try_unfold_def(e, ctx, depth)? {
            Some(u) => Ok(Some(self.whnf_core(u, depth)?)),
            None => Ok(None),
        }
    }

    fn try_proof_irrel(&mut self, t: KExprId, s: KExprId, depth: usize) -> Result<Option<bool>, NoStdKernelError> {
        let is_sort_or_pi = |e: &KExpr| matches!(e, KExpr::Sort(_) | KExpr::ForallE { name: _, ty: _, body: _ });
        let (lhs_sort_or_pi, rhs_sort_or_pi) = (is_sort_or_pi(self.exprs.get(t)), is_sort_or_pi(self.exprs.get(s)));
        if lhs_sort_or_pi || rhs_sort_or_pi { return Ok(None); }
        let nd = depth.saturating_add(1);
        let t_ty = self.infer_type_core(t, false, nd)?;
        let sort_ty = self.infer_type_core(t_ty, false, nd)?;
        let sw = self.whnf(sort_ty, nd)?;
        let KExpr::Sort(u) = *self.exprs.get(sw) else { return Ok(None); };
        match self.step_def_eq(depth, DefEqStepInput::FastCheck {
            lhs_id: t.0, rhs_id: s.0, lhs_is_sort_or_pi: lhs_sort_or_pi, rhs_is_sort_or_pi: rhs_sort_or_pi,
            has_inferred_sort: true, sort_level: u.0, level_fuel: 256,
        })? {
            DefEqStepAction::ReturnBool(b) => Ok(Some(b)),
            DefEqStepAction::ApplyProofIrrelCheckTypes => {
                let s_ty = self.infer_type_core(s, false, nd)?;
                Ok(Some(self.is_def_eq_core(t_ty, s_ty, nd)?))
            }
            DefEqStepAction::ContinueStructural | DefEqStepAction::ExpandLeftNatLit | DefEqStepAction::ExpandRightNatLit
            | DefEqStepAction::CompareBinderPair | DefEqStepAction::ApplyFunEtaLeft | DefEqStepAction::ApplyFunEtaRight
            | DefEqStepAction::UnfoldLeftDelta | DefEqStepAction::UnfoldRightDelta
            | DefEqStepAction::RetryAfterFullWhnf | DefEqStepAction::FallbackNeutralOrStructEta => Ok(None),
        }
    }

    fn try_eta_struct(&mut self, ctor_side: KExprId, other_side: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let (head, args) = self.exprs.decompose_app(ctor_side);
        let KExpr::Const { name: ctor_name, us: _ } = *self.exprs.get(head) else { return Ok(false); };
        let Some(ctor_decl) = self.dag.get_decl(ctor_name) else { return Ok(false); };
        let ExportDeclDetail::Ctor { induct, cidx: _, num_params, num_fields } = ctor_decl.detail else { return Ok(false); };
        let Some(ind_decl) = self.dag.get_decl(induct) else { return Ok(false); };
        let ExportDeclDetail::Ind { num_params: _, num_indices, ref all, ref ctors, is_rec, is_reflexive: _, num_nested } = ind_decl.detail else { return Ok(false); };
        let is_struct_target = is_valid_struct_proj_target(is_rec, num_indices, ctors.len(), all.len(), num_nested);
        if guard_struct_eta_def_eq(is_struct_target, args.len(), num_params, num_fields, true).is_none() { return Ok(false); }
        let nd = depth.saturating_add(1);
        let (ty1, ty2) = (self.infer_type_core(ctor_side, false, nd)?, self.infer_type_core(other_side, false, nd)?);
        let tys_eq = self.is_def_eq_core(ty1, ty2, nd)?;
        let Some(params_start) = guard_struct_eta_def_eq(is_struct_target, args.len(), num_params, num_fields, tys_eq) else { return Ok(false); };
        for i in 0..num_fields {
            let proj = self.exprs.alloc(KExpr::Proj { type_name: induct, idx: i, struct_expr: other_side })?;
            if !self.is_def_eq_core(args[params_start.saturating_add(i as usize)], proj, nd)? { return Ok(false); }
        }
        Ok(true)
    }

    fn is_def_eq_core(&mut self, t_in: KExprId, s_in: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let pair = if t_in <= s_in { (t_in, s_in) } else { (s_in, t_in) };
        if self.eval_mode.uses_memos_and_fastpaths() && self.decl_def_eq_true_cache.contains(&pair) { return Ok(true); }
        let eq = self.is_def_eq_core_uncached(t_in, s_in, depth)?;
        if eq && self.eval_mode.uses_memos_and_fastpaths() && self.decl_def_eq_true_cache.len() < 65_536
            && self.exprs.loose_bvar_range(t_in) == 0 && self.exprs.loose_bvar_range(s_in) == 0 {
            self.decl_def_eq_true_cache.insert(pair);
        }
        Ok(eq)
    }

    fn is_def_eq_core_uncached(&mut self, t_in: KExprId, s_in: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let nd = depth.saturating_add(1);
        if let DefEqStepAction::ReturnBool(b) = self.step_def_eq(depth, DefEqStepInput::FastCheck {
            lhs_id: t_in.0, rhs_id: s_in.0, lhs_is_sort_or_pi: false, rhs_is_sort_or_pi: false,
            has_inferred_sort: false, sort_level: 0, level_fuel: 256,
        })? { return Ok(b); }
        if let Some(irrel) = self.try_proof_irrel(t_in, s_in, nd)? { return Ok(irrel); }
        let (mut t, mut s) = (self.whnf_core(t_in, nd)?, self.whnf_core(s_in, nd)?);

        loop {
            if self.check_def_eq_fuel(t, s, 0, 0, false)? { return Ok(true); }
            if let Some(irrel) = self.try_proof_irrel(t, s, nd)? { return Ok(irrel); }

            match (self.exprs.get(t).clone(), self.exprs.get(s).clone()) {
                (KExpr::Sort(u1), KExpr::Sort(u2)) => return self.levels.is_eq(u1, u2),
                (KExpr::Lit(l1), KExpr::Lit(l2)) => return Ok(l1 == l2),
                (KExpr::Lit(KLiteral::Nat(_)), _) => if let Some(et) = self.expand_nat_lit_step(t)? { t = et; continue; },
                (_, KExpr::Lit(KLiteral::Nat(_))) => if let Some(es) = self.expand_nat_lit_step(s)? { s = es; continue; },
                (KExpr::Lam { name: _, ty: ty1, body: b1 }, KExpr::Lam { name: _, ty: ty2, body: b2 })
                | (KExpr::ForallE { name: _, ty: ty1, body: b1 }, KExpr::ForallE { name: _, ty: ty2, body: b2 }) => {
                    if !self.is_def_eq_core(ty1, ty2, nd)? { return Ok(false); }
                    return self.with_saved_lctx(|c| {
                        let (_, fv) = c.push_local(ty1, None)?;
                        let (ob1, ob2) = (c.instantiate1(b1, fv)?, c.instantiate1(b2, fv)?);
                        c.is_def_eq_core(ob1, ob2, nd)
                    });
                }
                (KExpr::Lam { name: _, ty, body }, _) | (_, KExpr::Lam { name: _, ty, body }) => {
                    let lam_on_left = matches!(self.exprs.get(t), KExpr::Lam { name: _, ty: _, body: _ });
                    let other = if lam_on_left { s } else { t };
                    let other_ty = self.infer_type_core(other, false, nd)?;
                    let other_ty_w = self.whnf(other_ty, nd)?;
                    let KExpr::ForallE { name: _, ty: other_dom, body: _ } = *self.exprs.get(other_ty_w) else { return Ok(false); };
                    let dom_ok = if lam_on_left { self.is_def_eq_core(ty, other_dom, nd)? } else { self.is_def_eq_core(other_dom, ty, nd)? };
                    if !dom_ok { return Ok(false); }
                    return self.with_saved_lctx(|c| {
                        let (_, fv) = c.push_local(ty, None)?;
                        let (ob, other_app) = (c.instantiate1(body, fv)?, c.exprs.alloc(KExpr::App(other, fv))?);
                        if lam_on_left { c.is_def_eq_core(ob, other_app, nd) } else { c.is_def_eq_core(other_app, ob, nd) }
                    });
                }
                _ => {}
            }

            let (left_hint, right_hint) = (self.def_unfold_hint(t), self.def_unfold_hint(s));
            let ((th, targs), (sh, sargs)) = (self.exprs.decompose_app(t), self.exprs.decompose_app(s));
            let (mut same_const_head_and_arity, mut levels_and_args_eq) = (false, false);
            if (self.eval_mode.uses_memos_and_fastpaths() || left_hint.is_none()) && targs.len() == sargs.len() {
                if let (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) = (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
                    if n1 == n2 {
                        same_const_head_and_arity = true;
                        levels_and_args_eq = self.level_list_eq(&u1, &u2)? && self.is_def_eq_args(&targs, &sargs, nd)?;
                    }
                }
            }
            match self.step_def_eq(depth, DefEqStepInput::LazyDelta { same_const_head_and_arity, levels_and_args_eq, left_hint, right_hint })? {
                DefEqStepAction::ReturnBool(b) => return Ok(b),
                DefEqStepAction::UnfoldLeftDelta => if let Some(ut) = self.try_unfold_whnf(t, DeltaUnfoldContext::DefEqLeft, nd)? { t = ut; continue; },
                DefEqStepAction::UnfoldRightDelta => if let Some(us_e) = self.try_unfold_whnf(s, DeltaUnfoldContext::DefEqRight, nd)? { s = us_e; continue; },
                DefEqStepAction::FallbackNeutralOrStructEta | DefEqStepAction::ApplyProofIrrelCheckTypes
                | DefEqStepAction::ContinueStructural | DefEqStepAction::ExpandLeftNatLit
                | DefEqStepAction::ExpandRightNatLit | DefEqStepAction::CompareBinderPair
                | DefEqStepAction::ApplyFunEtaLeft | DefEqStepAction::ApplyFunEtaRight
                | DefEqStepAction::RetryAfterFullWhnf => {}
            }
            break;
        }

        let (tw, sw) = (self.whnf(t, nd)?, self.whnf(s, nd)?);
        if matches!(self.step_def_eq(depth, DefEqStepInput::FullWhnfRetry { lhs_changed: tw != t, rhs_changed: sw != s })?, DefEqStepAction::RetryAfterFullWhnf) {
            return self.is_def_eq_core(tw, sw, nd);
        }

        let ((th, targs), (sh, sargs)) = (self.exprs.decompose_app(t), self.exprs.decompose_app(s));
        let heads_eq = targs.len() == sargs.len() && match (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
            (KExpr::FVar(a), KExpr::FVar(b)) | (KExpr::BVar(a), KExpr::BVar(b)) => a == b,
            (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => n1 == n2 && self.level_list_eq(&u1, &u2)?,
            (KExpr::Proj { type_name: tn1, idx: i1, struct_expr: e1 }, KExpr::Proj { type_name: tn2, idx: i2, struct_expr: e2 }) => {
                tn1 == tn2 && i1 == i2 && self.is_def_eq_core(e1, e2, nd)?
            }
            _ => false,
        };
        if self.check_def_eq_fuel(t, s, targs.len(), sargs.len(), heads_eq)? && self.is_def_eq_args(&targs, &sargs, nd)? {
            return Ok(true);
        }
        Ok(self.try_eta_struct(t, s, nd)? || self.try_eta_struct(s, t, nd)?)
    }

    // ========================================================================
    // Declaration Checking (Quot, Ind, Ctor, Rec & Standard CIC Decls)
    // ========================================================================

    fn with_saved_lctx<T, F: FnOnce(&mut Self) -> Result<T, NoStdKernelError>>(&mut self, f: F) -> Result<T, NoStdKernelError> {
        let saved = self.lctx.len();
        let res = f(self);
        self.lctx.truncate(saved);
        res
    }

    fn expr_alpha_eq(&mut self, a: KExprId, b: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if a == b { return Ok(true); }
        let nd = depth.saturating_add(1);
        match (self.exprs.get(a).clone(), self.exprs.get(b).clone()) {
            (KExpr::BVar(i1), KExpr::BVar(i2)) | (KExpr::FVar(i1), KExpr::FVar(i2)) => Ok(i1 == i2),
            (KExpr::Sort(u1), KExpr::Sort(u2)) => self.levels.is_eq(u1, u2),
            (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => Ok(n1 == n2 && self.level_list_eq(&u1, &u2)?),
            (KExpr::App(f1, a1), KExpr::App(f2, a2)) => Ok(self.expr_alpha_eq(f1, f2, nd)? && self.expr_alpha_eq(a1, a2, nd)?),
            (KExpr::Lam { name: _, ty: t1, body: b1 }, KExpr::Lam { name: _, ty: t2, body: b2 })
            | (KExpr::ForallE { name: _, ty: t1, body: b1 }, KExpr::ForallE { name: _, ty: t2, body: b2 }) => {
                Ok(self.expr_alpha_eq(t1, t2, nd)? && self.expr_alpha_eq(b1, b2, nd)?)
            }
            (KExpr::LetE { name: _, ty: t1, val: v1, body: b1 }, KExpr::LetE { name: _, ty: t2, val: v2, body: b2 }) => {
                Ok(self.expr_alpha_eq(t1, t2, nd)? && self.expr_alpha_eq(v1, v2, nd)? && self.expr_alpha_eq(b1, b2, nd)?)
            }
            (KExpr::Lit(l1), KExpr::Lit(l2)) => Ok(l1 == l2),
            (KExpr::Proj { type_name: tn1, idx: i1, struct_expr: s1 }, KExpr::Proj { type_name: tn2, idx: i2, struct_expr: s2 }) => {
                Ok(tn1 == tn2 && i1 == i2 && self.expr_alpha_eq(s1, s2, nd)?)
            }
            _ => Ok(false),
        }
    }

    fn expr_mentions_inner(&mut self, root: KExprId, targets: &BTreeSet<u32>, ind_all: Option<&[u32]>, depth: usize) -> Result<bool, NoStdKernelError> {
        let mut visited = BTreeSet::new();
        let mut worklist = vec![(root, depth)];
        while let Some((e, d)) = worklist.pop() {
            self.check_depth(d)?;
            if !visited.insert(e) { continue; }
            self.consume_step()?;
            let nd = d.saturating_add(1);
            match self.exprs.get(e) {
                KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Lit(_) => {}
                KExpr::Const { name, us: _ } => {
                    if targets.contains(name) { return Ok(true); }
                    if let Some(block_all) = ind_all {
                        if let Some(ExportDecl { detail: ExportDeclDetail::Rec { all: r_all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = self.dag.get_decl(*name) {
                            if r_all.iter().any(|r| block_all.contains(r)) { return Ok(true); }
                        }
                    }
                }
                KExpr::App(f, a) => { worklist.push((*a, nd)); worklist.push((*f, nd)); }
                KExpr::Lam { name: _, ty, body } | KExpr::ForallE { name: _, ty, body } => { worklist.push((*body, nd)); worklist.push((*ty, nd)); }
                KExpr::LetE { name: _, ty, val, body } => { worklist.push((*body, nd)); worklist.push((*val, nd)); worklist.push((*ty, nd)); }
                KExpr::Proj { type_name, idx: _, struct_expr } => {
                    if targets.contains(type_name) { return Ok(true); }
                    worklist.push((*struct_expr, nd));
                }
            }
        }
        Ok(false)
    }

    fn expr_mentions_any(&mut self, root: KExprId, targets: &BTreeSet<u32>, depth: usize) -> Result<bool, NoStdKernelError> {
        self.expr_mentions_inner(root, targets, None, depth)
    }

    fn expr_mentions_any_or_block_rec(&mut self, root: KExprId, targets: &BTreeSet<u32>, ind_all: &[u32], depth: usize) -> Result<bool, NoStdKernelError> {
        self.expr_mentions_inner(root, targets, Some(ind_all), depth)
    }

    fn mk_binders(&mut self, binders: &[(u32, KExprId, KExprId)], mut body: KExprId, is_lam: bool) -> Result<KExprId, NoStdKernelError> {
        for &(fv_id, _, dom_ty) in binders.iter().rev() {
            let abs = self.abstract_fvar(body, fv_id, 0, 0)?;
            body = self.exprs.alloc(if is_lam {
                KExpr::Lam { name: 0, ty: dom_ty, body: abs }
            } else {
                KExpr::ForallE { name: 0, ty: dom_ty, body: abs }
            })?;
        }
        Ok(body)
    }

    fn mk_forall_binders(&mut self, binders: &[(u32, KExprId, KExprId)], body: KExprId) -> Result<KExprId, NoStdKernelError> {
        self.mk_binders(binders, body, false)
    }

    fn mk_lam_binders(&mut self, binders: &[(u32, KExprId, KExprId)], body: KExprId) -> Result<KExprId, NoStdKernelError> {
        self.mk_binders(binders, body, true)
    }

    fn mk_forall(&mut self, ty: KExprId, body: KExprId) -> Result<KExprId, NoStdKernelError> {
        self.exprs.alloc(KExpr::ForallE { name: 0, ty, body })
    }

    fn mk_foralls(&mut self, tys: &[KExprId], mut body: KExprId) -> Result<KExprId, NoStdKernelError> {
        for &ty in tys.iter().rev() { body = self.mk_forall(ty, body)?; }
        Ok(body)
    }

    fn run_decl_driver(&mut self, decl: &ExportDecl, payload: DeclCheckPayload<'_>) -> Result<VerifiedDeclSummary, DriverCoreError> {
        let (next_budget, summary) = check_decl_driver(
            self.budget_state(), self.levels.base_slice(), &self.levels.nodes,
            DeclCheckInput {
                decl_name: decl.name, level_params_unique: true,
                level_params_len: decl.level_params.len(), expr_level_params_valid: true, payload,
            },
        )?;
        self.steps = next_budget.steps;
        Ok(summary)
    }

    fn check_levels_match_params(&mut self, us: &[KLevelId], lps: &[u32]) -> Result<bool, NoStdKernelError> {
        if us.len() != lps.len() { return Ok(false); }
        for (&u, &lp) in us.iter().zip(lps.iter()) {
            let expected = self.levels.alloc(KLevel::Param(lp))?;
            if !self.levels.is_eq(u, expected)? { return Ok(false); }
        }
        Ok(true)
    }

    fn check_param_telescope_match(
        &mut self,
        mut cur: KExprId,
        params: &[IndParamBinder],
        check_sort: bool,
        err_code: &'static str,
        short_msg: &str,
        mismatch_msg: &str,
    ) -> Result<KExprId, NoStdKernelError> {
        for &(_, p_fv, p_dom) in params {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else {
                return kfail(err_code, short_msg);
            };
            if check_sort { let _ = self.ensure_sort(dom, 0)?; }
            if !self.is_def_eq_core(dom, p_dom, 0)? { return kfail(err_code, mismatch_msg); }
            cur = self.instantiate1(body, p_fv)?;
        }
        Ok(cur)
    }

    fn check_quot_decl(&mut self, decl: &ExportDecl, quot_kind: QuotKind, ty_k: KExprId) -> Result<(), NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_QUOT, msg);
        let expected_name = quot_kind.expected_name();
        let name_ok = self.dag.names().matches_dotted_str(decl.name, expected_name);
        check_quot_decl_header_and_arity(quot_kind.tag(), name_ok, decl.level_params.len(), decl.value_expr.is_some())
            .map_err(|_| inv(format!("forged or non-standard quot declaration `{}` (kind={quot_kind:?}, expected `{expected_name}`, levelParams={})", self.dag.names().display(decl.name), decl.level_params.len())))?;
        let _ = self.ensure_sort(ty_k, 0)?;

        let zero_lvl = self.levels.zero();
        let prop = self.exprs.alloc(KExpr::Sort(zero_lvl))?;
        let u_lvl = self.levels.alloc(KLevel::Param(decl.level_params[0]))?;
        let sort_u = self.exprs.alloc(KExpr::Sort(u_lvl))?;
        let [b0, b1, b2, b3, b4] = [
            self.exprs.alloc(KExpr::BVar(0))?, self.exprs.alloc(KExpr::BVar(1))?,
            self.exprs.alloc(KExpr::BVar(2))?, self.exprs.alloc(KExpr::BVar(3))?,
            self.exprs.alloc(KExpr::BVar(4))?,
        ];
        let r_ty = self.mk_foralls(&[b0, b1], prop)?;
        let require_quot_decl = |checker: &Self, name: &str, expected_qk: QuotKind| -> Result<u32, NoStdKernelError> {
            let qnm = checker.dag.names().lookup_dotted(name).ok_or_else(|| inv(format!("`{name}` declaration missing from DAG")))?;
            let qdecl = checker.dag.get_decl(qnm).ok_or_else(|| inv(format!("`{name}` declaration missing from DAG")))?;
            if !matches!(qdecl.detail, ExportDeclDetail::Quot { quot_kind: qk } if qk == expected_qk) {
                return Err(inv(format!("`{name}` is not a QuotKind::{expected_qk:?} declaration")));
            }
            Ok(qnm)
        };

        let expected_ty = match quot_kind {
            QuotKind::Type => self.mk_foralls(&[sort_u, r_ty], sort_u)?,
            QuotKind::Ctor => {
                let quot_nm = require_quot_decl(self, "Quot", QuotKind::Type)?;
                let quot_c = self.exprs.alloc(KExpr::Const { name: quot_nm, us: vec![u_lvl] })?;
                let ret = self.exprs.mk_apps(quot_c, &[b2, b1])?;
                self.mk_foralls(&[sort_u, r_ty, b1], ret)?
            }
            QuotKind::Lift => {
                let quot_nm = require_quot_decl(self, "Quot", QuotKind::Type)?;
                let eq_nm = self.dag.names().lookup_dotted("Eq").ok_or_else(|| inv("`Eq` declaration missing from DAG for `Quot.lift`".to_string()))?;
                let eq_decl = self.dag.get_decl(eq_nm).ok_or_else(|| inv("`Eq` declaration missing from DAG for `Quot.lift`".to_string()))?;
                let ExportDeclDetail::Ind { num_params: eq_np, num_indices: eq_ni, all: ref eq_all, ctors: ref eq_ctors, is_rec: eq_is_rec, is_reflexive: eq_is_reflexive, num_nested: eq_nested } = eq_decl.detail else {
                    return Err(inv("`Eq` in `Quot.lift` is not an inductive type".to_string()));
                };
                let eq_refl_nm = validate_quot_eq_single_ctor(eq_ctors).map_err(|_| inv("`Eq` in `Quot.lift` must have exactly 1 constructor".to_string()))?;
                let eq_refl_decl = self.dag.get_decl(eq_refl_nm).ok_or_else(|| inv("`Eq.refl` declaration missing from DAG for `Quot.lift`".to_string()))?;
                let eq_refl_meta_ok = self.dag.names().matches_dotted_str(eq_refl_nm, "Eq.refl")
                    && eq_refl_decl.value_expr.is_none() && eq_refl_decl.level_params.len() == 1
                    && matches!(eq_refl_decl.detail, ExportDeclDetail::Ctor { induct, cidx: 0, num_params: 2, num_fields: 0 } if induct == eq_nm);
                if eq_decl.value_expr.is_some() || eq_decl.level_params.len() != 1 || eq_np != 2 || eq_ni != 1
                    || eq_all.len() != 1 || eq_all[0] != eq_nm || eq_is_rec || eq_is_reflexive || eq_nested != 0 || !eq_refl_meta_ok
                {
                    return Err(inv("`Eq` in `Quot.lift` does not match canonical Lean 4 `Eq` inductive".to_string()));
                }
                let eq_ty_k = self.import_expr(eq_decl.type_expr, 0)?;
                let u_eq = self.levels.alloc(KLevel::Param(eq_decl.level_params[0]))?;
                let sort_u_eq = self.exprs.alloc(KExpr::Sort(u_eq))?;
                let exp_eq_ty = self.mk_foralls(&[sort_u_eq, b0, b1], prop)?;
                if !self.expr_alpha_eq(eq_ty_k, exp_eq_ty, 0)? {
                    return Err(inv("`Eq` in `Quot.lift` does not match canonical Lean 4 `Eq` type signature".to_string()));
                }
                let refl_ty_k = self.import_expr(eq_refl_decl.type_expr, 0)?;
                let u_refl = self.levels.alloc(KLevel::Param(eq_refl_decl.level_params[0]))?;
                let sort_u_refl = self.exprs.alloc(KExpr::Sort(u_refl))?;
                let eq_refl_head = self.exprs.alloc(KExpr::Const { name: eq_nm, us: vec![u_refl] })?;
                let eq_refl_app = self.exprs.mk_apps(eq_refl_head, &[b1, b0, b0])?;
                let exp_refl_ty = self.mk_foralls(&[sort_u_refl, b0], eq_refl_app)?;
                if !self.expr_alpha_eq(refl_ty_k, exp_refl_ty, 0)? {
                    return Err(inv("`Eq.refl` in `Quot.lift` does not match canonical Lean 4 `Eq.refl` type signature".to_string()));
                }
                let v_lvl = self.levels.alloc(KLevel::Param(decl.level_params[1]))?;
                let sort_v = self.exprs.alloc(KExpr::Sort(v_lvl))?;
                let quot_c = self.exprs.alloc(KExpr::Const { name: quot_nm, us: vec![u_lvl] })?;
                let eq_c = self.exprs.alloc(KExpr::Const { name: eq_nm, us: vec![v_lvl] })?;
                let f_ty = self.mk_forall(b2, b1)?;
                let r_ab = self.exprs.mk_apps(b4, &[b1, b0])?;
                let (fa, fb) = (self.exprs.alloc(KExpr::App(b3, b2))?, self.exprs.alloc(KExpr::App(b3, b1))?);
                let eq_fa_fb = self.exprs.mk_apps(eq_c, &[b4, fa, fb])?;
                let h_ty = self.mk_foralls(&[b3, b4, r_ab], eq_fa_fb)?;
                let q_ty = self.exprs.mk_apps(quot_c, &[b4, b3])?;
                self.mk_foralls(&[sort_u, r_ty, sort_v, f_ty, h_ty, q_ty], b3)?
            }
            QuotKind::Ind => {
                let quot_nm = require_quot_decl(self, "Quot", QuotKind::Type)?;
                let qmk_nm = require_quot_decl(self, "Quot.mk", QuotKind::Ctor)?;
                let quot_c = self.exprs.alloc(KExpr::Const { name: quot_nm, us: vec![u_lvl] })?;
                let qmk_c = self.exprs.alloc(KExpr::Const { name: qmk_nm, us: vec![u_lvl] })?;
                let q_10 = self.exprs.mk_apps(quot_c, &[b1, b0])?;
                let beta_ty = self.mk_forall(q_10, prop)?;
                let qmk_app = self.exprs.mk_apps(qmk_c, &[b3, b2, b0])?;
                let beta_qmk = self.exprs.alloc(KExpr::App(b1, qmk_app))?;
                let mk_ty = self.mk_forall(b2, beta_qmk)?;
                let q_32 = self.exprs.mk_apps(quot_c, &[b3, b2])?;
                let beta_q = self.exprs.alloc(KExpr::App(b2, b0))?;
                self.mk_foralls(&[sort_u, r_ty, beta_ty, mk_ty, q_32], beta_q)?
            }
        };
        if !self.expr_alpha_eq(ty_k, expected_ty, 0)? {
            return Err(inv(format!("quot declaration `{}` type does not match canonical Lean 4 `{expected_name}` type", self.dag.names().display(decl.name))));
        }
        Ok(())
    }

    fn open_n_forall_binders_inner(
        &mut self,
        mut cur: KExprId,
        count: usize,
        ensure_sorts: bool,
        err_code: &'static str,
        err_msg: &str,
    ) -> Result<(Vec<(u32, KExprId, KExprId)>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let mut binders = Vec::with_capacity(count);
        let mut fvs = Vec::with_capacity(count);
        for _ in 0..count {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return kfail(err_code, err_msg); };
            if ensure_sorts { let _ = self.ensure_sort(dom, 0)?; }
            let (fv_id, fv_expr) = self.push_local(dom, None)?;
            binders.push((fv_id, fv_expr, dom));
            fvs.push(fv_expr);
            cur = self.instantiate1(body, fv_expr)?;
        }
        Ok((binders, fvs, cur))
    }

    fn open_n_forall_binders(&mut self, cur: KExprId, count: usize, err_msg: &'static str) -> Result<(Vec<(u32, KExprId, KExprId)>, Vec<KExprId>, KExprId), NoStdKernelError> {
        self.open_n_forall_binders_inner(cur, count, false, E_KERNEL_INVALID_REC, err_msg)
    }

    fn open_all_forall_binders(&mut self, mut cur: KExprId) -> Result<(Vec<(u32, KExprId, KExprId)>, Vec<KExprId>, KExprId), NoStdKernelError> {
        let (mut binders, mut fvs) = (Vec::new(), Vec::new());
        loop {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: dom, body } = *self.exprs.get(cur) else { return Ok((binders, fvs, cur)); };
            let (fv_id, fv_expr) = self.push_local(dom, None)?;
            binders.push((fv_id, fv_expr, dom));
            fvs.push(fv_expr);
            cur = self.instantiate1(body, fv_expr)?;
        }
    }

    fn peel_param_binders(&mut self, mut cur: KExprId, param_fvs: &[KExprId], err_msg: &'static str) -> Result<KExprId, NoStdKernelError> {
        for &p_fv in param_fvs {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE { name: _, ty: _, body } = *self.exprs.get(cur) else { return kfail(E_KERNEL_INVALID_REC, err_msg); };
            cur = self.instantiate1(body, p_fv)?;
        }
        Ok(cur)
    }

    /// Open `ind_decl.type_expr` by peeling `num_params` parameters (pushed onto `self.lctx`)
    /// and `num_indices` indices (temporarily pushed and popped) to recover the inductive's
    /// parameter binders and result universe level `Sort u`.
    fn open_ind_params_and_level(&mut self, ind_decl: &ExportDecl, err_code: &'static str) -> Result<(Vec<IndParamBinder>, KLevelId), NoStdKernelError> {
        let ExportDeclDetail::Ind { num_params, num_indices, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } = ind_decl.detail else {
            return kfail(err_code, format!("`{}` is not an inductive declaration", self.dag.names().display(ind_decl.name)));
        };
        let np = usize::try_from(num_params).map_err(|_| NoStdKernelError::new(err_code, "inductive num_params exceeds usize"))?;
        let ni = usize::try_from(num_indices).map_err(|_| NoStdKernelError::new(err_code, "inductive num_indices exceeds usize"))?;
        if np.saturating_add(ni) > self.limits.max_depth {
            return kfail(err_code, "inductive parameter + index arity exceeds depth limit");
        }
        let disp = self.dag.names().display(ind_decl.name);
        let root = self.import_expr(ind_decl.type_expr, 0)?;
        let (params, _, cur) = self.open_n_forall_binders_inner(root, np, true, err_code, &format!("inductive `{disp}` type has fewer than {np} parameter binders"))?;
        let ind_level = self.with_saved_lctx(|c| {
            let (_, _, mut tail) = c.open_n_forall_binders_inner(cur, ni, true, err_code, &format!("inductive `{disp}` type has fewer than {ni} index binders"))?;
            tail = c.whnf(tail, 0)?;
            match *c.exprs.get(tail) {
                KExpr::Sort(u) => Ok(u),
                _ => kfail(err_code, format!("inductive `{disp}` type does not end in a Sort after {np} params + {ni} indices")),
            }
        })?;
        Ok((params, ind_level))
    }

    fn check_ind_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_IND, msg);
        let ExportDeclDetail::Ind { num_params, num_indices: _, ref all, ref ctors, is_rec, is_reflexive: _, num_nested } = decl.detail else {
            return Err(inv("expected Ind detail".to_string()));
        };
        let is_delta = self.is_delta_decl_id(decl.name);
        let is_pinned_nested = num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(decl.name);
        validate_ind_all_mutual_scc(decl.name, all, decl.value_expr.is_some(), num_nested, is_rec, is_delta, is_pinned_nested)
            .map_err(|err| match err {
                IndCoreError::UnpinnedNestedInductive => inv(format!("unsupported nested inductive `{}` (num_nested={num_nested})", self.dag.names().display(decl.name))),
                _ => inv(format!("inductive `{}` failed Verus validate_ind_all_mutual_scc ({err:?})", self.dag.names().display(decl.name))),
            })?;
        let mut block_names = BTreeSet::new();
        let mut sibling_is_rec_all_match = true;
        for &sib in all {
            block_names.insert(sib);
            let sdecl = self.dag.get_decl(sib).ok_or_else(|| inv(format!("inductive `{}` references unknown mutual sibling `{}`", self.dag.names().display(decl.name), self.dag.names().display(sib))))?;
            let ExportDeclDetail::Ind { num_params: s_np, num_indices: _, all: ref s_all, ctors: ref s_ctors, is_rec: s_is_rec, is_reflexive: _, num_nested: s_nested } = sdecl.detail else {
                return Err(inv(format!("inductive `{}` sibling `{}` is not an Ind", self.dag.names().display(decl.name), self.dag.names().display(sib))));
            };
            let sib_pinned_nested = s_nested != 0 && self.dag.is_pinned_lean435_nested_decl(sib);
            let sib_nested_ok = verify_nested_inductive_admission(s_nested, s_is_rec, self.is_delta_decl_id(sib), sib_pinned_nested, sib_pinned_nested).is_ok();
            sibling_is_rec_all_match &= s_is_rec == is_rec;
            if sdecl.level_params != decl.level_params || s_np != num_params || s_all != all || s_nested != num_nested || !sib_nested_ok {
                return Err(inv(format!("inductive `{}` mutual sibling `{}` disagrees on levelParams/numParams/all/isRec", self.dag.names().display(decl.name), self.dag.names().display(sib))));
            }
            block_names.extend(s_ctors.iter().copied());
            if let Some(sib_members) = self.dag.inductive_siblings(sib) { block_names.extend(sib_members.iter().copied()); }
        }
        if self.expr_mentions_any_or_block_rec(ty_k, &block_names, all, 0)? {
            return Err(inv(format!("inductive `{}` type illegally references its own inductive block (Ind/Ctor/Rec)", self.dag.names().display(decl.name))));
        }
        let _ = self.ensure_sort(ty_k, 0)?;

        self.with_saved_lctx(|checker| {
            let (params, ind_level) = checker.open_ind_params_and_level(decl, E_KERNEL_INVALID_IND)?;
            for &sib in all {
                if sib == decl.name { continue; }
                let sdecl = checker.dag.get_decl(sib).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_IND, "mutual sibling disappeared"))?;
                let ExportDeclDetail::Ind { num_params: _, num_indices: s_ni, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } = sdecl.detail else {
                    return kfail(E_KERNEL_INVALID_IND, "mutual sibling not Ind");
                };
                let s_ni_u = usize::try_from(s_ni).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_IND, "sibling num_indices overflow"))?;
                checker.with_saved_lctx(|c2| {
                    let sroot = c2.import_expr(sdecl.type_expr, 0)?;
                    let scur = c2.check_param_telescope_match(sroot, &params, false, E_KERNEL_INVALID_IND, "mutual sibling has fewer parameter binders", "mutual sibling parameter type disagrees")?;
                    let (_, _, mut tail) = c2.open_n_forall_binders_inner(scur, s_ni_u, false, E_KERNEL_INVALID_IND, "mutual sibling index telescope malformed")?;
                    tail = c2.whnf(tail, 0)?;
                    match *c2.exprs.get(tail) {
                        KExpr::Sort(su) if c2.levels.is_eq(su, ind_level)? => Ok(()),
                        KExpr::Sort(_) => kfail(E_KERNEL_INVALID_IND, "mutual inductive siblings disagree on result universe level"),
                        _ => kfail(E_KERNEL_INVALID_IND, "mutual inductive sibling does not end in Sort"),
                    }
                })?;
            }
            Ok(())
        })?;

        let mut seen_ctors = BTreeSet::new();
        for (expected_cidx, &ctor_nm) in ctors.iter().enumerate() {
            if !seen_ctors.insert(ctor_nm) {
                return Err(inv(format!("inductive `{}` lists duplicate constructor `{}`", self.dag.names().display(decl.name), self.dag.names().display(ctor_nm))));
            }
            let cdecl = self.dag.get_decl(ctor_nm).ok_or_else(|| inv(format!("inductive `{}` references missing constructor `{}`", self.dag.names().display(decl.name), self.dag.names().display(ctor_nm))))?;
            let ExportDeclDetail::Ctor { induct, cidx, num_params: c_np, num_fields: _ } = cdecl.detail else {
                return Err(inv(format!("inductive `{}` constructor `{}` is not a Ctor declaration", self.dag.names().display(decl.name), self.dag.names().display(ctor_nm))));
            };
            if induct != decl.name || cidx != expected_cidx as u64 || c_np != num_params || cdecl.level_params != decl.level_params {
                return Err(inv(format!("inductive `{}` constructor `{}` metadata disagrees (induct/cidx/numParams/levelParams)", self.dag.names().display(decl.name), self.dag.names().display(ctor_nm))));
            }
        }
        let mut has_rec_field = false;
        if sibling_is_rec_all_match && is_rec && num_nested == 0 {
            let ind_all_set: BTreeSet<u32> = all.iter().copied().collect();
            'scan_rec: for &sib in all {
                let Some(ExportDecl { detail: ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: ref s_ctors, is_rec: _, is_reflexive: _, num_nested: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = self.dag.get_decl(sib) else { continue };
                for &ctor_nm in s_ctors {
                    let Some(cdecl) = self.dag.get_decl(ctor_nm) else { continue };
                    let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: c_np, num_fields: c_nf } = cdecl.detail else { continue };
                    let found = self.with_saved_lctx(|checker| {
                        let (np_u, nf_u) = (usize::try_from(c_np).unwrap_or(0).min(checker.limits.max_depth), usize::try_from(c_nf).unwrap_or(0).min(checker.limits.max_depth));
                        let cur = checker.import_expr(cdecl.type_expr, 0)?;
                        let Ok((_, _, cur)) = checker.open_n_forall_binders(cur, np_u, "ctor params") else { return Ok(false); };
                        let Ok((fields, _, _)) = checker.open_n_forall_binders(cur, nf_u, "ctor fields") else { return Ok(false); };
                        for &(_, _, fty) in &fields {
                            let w_fty = checker.whnf(fty, 0)?;
                            if checker.expr_mentions_any(w_fty, &ind_all_set, 0)? { return Ok(true); }
                        }
                        Ok(false)
                    })?;
                    if found { has_rec_field = true; break 'scan_rec; }
                }
            }
        }
        let verified_ind_rec = VerifiedIndRecMetadata::verify(is_rec, sibling_is_rec_all_match, num_nested != 0, has_rec_field)
            .map_err(|err| inv(format!("inductive `{}` failed Verus check_ind_is_rec_and_siblings_exact ({err:?})", self.dag.names().display(decl.name))))?;
        self.run_decl_driver(decl, DeclCheckPayload::Ind {
            self_name: decl.name, all, has_value_expr: decl.value_expr.is_some(), num_nested,
            is_rec: verified_ind_rec.is_rec(), is_delta_decl: is_delta, is_pinned_nested, ty_is_sort: true,
        }).map_err(|err| self.map_driver_step_err(err))
    }

    fn check_strictly_positive(&mut self, field_ty: KExprId, ind_block: &BTreeSet<u32>, param_fvs: &[KExprId], ind_lps: &[u32], depth: usize) -> Result<bool, NoStdKernelError> {
        self.check_budget(depth)?;
        if !self.expr_mentions_any(field_ty, ind_block, 0)? {
            return Ok(check_strictly_positive_step(StrictPosOccurrence::NoIndMention).unwrap_or(false));
        }
        let nd = depth.saturating_add(1);
        let w = self.whnf(field_ty, nd)?;
        if !self.expr_mentions_any(w, ind_block, 0)? {
            return Ok(check_strictly_positive_step(StrictPosOccurrence::NoIndMention).unwrap_or(false));
        }
        if let KExpr::ForallE { name: _, ty: dom, body } = self.exprs.get(w).clone() {
            let dom_mentions_ind = self.expr_mentions_any(dom, ind_block, 0)?;
            let _ = check_strictly_positive_step(StrictPosOccurrence::ForallArrow { dom_mentions_ind })
                .map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, "non-strictly-positive occurrence of inductive type to the left of an arrow"))?;
            let (_, fv) = self.push_local(dom, None)?;
            let opened = self.instantiate1(body, fv)?;
            let res = self.check_strictly_positive(opened, ind_block, param_fvs, ind_lps, nd);
            self.lctx.pop();
            return res;
        }
        let (head, args) = self.exprs.decompose_app(w);
        let KExpr::Const { name: ind_nm, us } = self.exprs.get(head).clone() else {
            let _ = check_strictly_positive_step(StrictPosOccurrence::AppliedHead {
                head_is_const: false, head_in_ind_all: false, us_len: 0, ind_lps_len: ind_lps.len(),
                all_us_eq_params: false, args_len: args.len(), target_num_params: 0, target_num_indices: 0,
                param_fvs_len: param_fvs.len(), all_params_def_eq: false, any_index_mentions_ind: false,
            });
            return kfail(E_KERNEL_INVALID_CTOR, "non-strictly-positive recursive occurrence of inductive type in constructor field");
        };
        let head_in_ind_all = ind_block.contains(&ind_nm);
        if !head_in_ind_all {
            return kfail(E_KERNEL_INVALID_CTOR, format!("unsupported nested or non-positive inductive occurrence under `{}`", self.dag.names().display(ind_nm)));
        }
        let target_ind = self.dag.get_decl(ind_nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, "missing mutual inductive"))?;
        let ExportDeclDetail::Ind { num_params: t_np, num_indices: t_ni, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } = target_ind.detail else {
            return kfail(E_KERNEL_INVALID_CTOR, "target recursive head is not an inductive");
        };
        let all_us_eq_params = self.check_levels_match_params(&us, ind_lps)?;
        let mut all_params_def_eq = args.len() >= param_fvs.len() && (param_fvs.len() as u64) == t_np;
        if all_params_def_eq {
            for (i, &p_fv) in param_fvs.iter().enumerate() {
                if !self.is_def_eq_core(args[i], p_fv, nd)? { all_params_def_eq = false; break; }
            }
        }
        let mut any_index_mentions_ind = false;
        if args.len() >= param_fvs.len() {
            for &idx_arg in &args[param_fvs.len()..] {
                if self.expr_mentions_any(idx_arg, ind_block, 0)? { any_index_mentions_ind = true; break; }
            }
        }
        check_strictly_positive_step(StrictPosOccurrence::AppliedHead {
            head_is_const: true, head_in_ind_all, us_len: us.len(), ind_lps_len: ind_lps.len(),
            all_us_eq_params, args_len: args.len(), target_num_params: t_np, target_num_indices: t_ni,
            param_fvs_len: param_fvs.len(), all_params_def_eq, any_index_mentions_ind,
        }).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, "recursive inductive application failed Verus strict-positivity check"))
    }

    fn check_ctor_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, msg);
        let ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } = decl.detail else {
            return Err(inv("expected Ctor detail".to_string()));
        };
        let ind_decl = self.dag.get_decl(induct).ok_or_else(|| inv(format!("ctor `{}` references unknown inductive `{}`", self.dag.names().display(decl.name), self.dag.names().display(induct))))?;
        let ExportDeclDetail::Ind { num_params: ind_np, num_indices: ind_ni, all: ref ind_all, ctors: ref ind_ctors, is_rec: ind_is_rec, is_reflexive: _, num_nested } = ind_decl.detail else {
            return Err(inv(format!("ctor `{}` parent `{}` is not an inductive declaration", self.dag.names().display(decl.name), self.dag.names().display(induct))));
        };
        let ctor_pinned_nested = num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(decl.name);
        let ind_pinned_nested = num_nested != 0 && self.dag.is_pinned_lean435_nested_decl(induct);
        let is_delta = self.is_delta_decl_id(decl.name);
        let (nf, is_pinned_nested) = validate_ctor_telescope_and_metadata(
            decl.value_expr.is_some(), decl.name, cidx, num_params, num_fields, &decl.level_params,
            ind_np, ind_ctors, &ind_decl.level_params, ind_is_rec, self.limits.max_depth, num_nested,
            is_delta, ctor_pinned_nested, ind_pinned_nested,
        ).map_err(|err| match err {
            IndCoreError::UnpinnedNestedInductive => inv(format!("ctor `{}` belongs to unsupported nested inductive `{}`", self.dag.names().display(decl.name), self.dag.names().display(induct))),
            _ => inv(format!("ctor `{}` failed Verus validate_ctor_telescope_and_metadata ({err:?})", self.dag.names().display(decl.name))),
        })?;

        let ind_block: BTreeSet<u32> = ind_all.iter().copied().collect();
        let mut forbidden_ctor_rec = BTreeSet::new();
        forbidden_ctor_rec.insert(decl.name);
        for &sib in ind_all {
            if let Some(ExportDecl { detail: ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: ref s_ctors, is_rec: _, is_reflexive: _, num_nested: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = self.dag.get_decl(sib) {
                forbidden_ctor_rec.extend(s_ctors.iter().copied());
            }
            if let Some(sib_members) = self.dag.inductive_siblings(sib) {
                for &m in sib_members { if !ind_block.contains(&m) { forbidden_ctor_rec.insert(m); } }
            }
        }
        if self.expr_mentions_any_or_block_rec(ty_k, &forbidden_ctor_rec, ind_all, 0)? {
            return Err(inv(format!("ctor `{}` type illegally references unverified sibling ctor or recursor of its own inductive block", self.dag.names().display(decl.name))));
        }
        let _ = self.ensure_sort(ty_k, 0)?;

        self.with_saved_lctx(|checker| {
            let (ind_params, ind_level) = checker.open_ind_params_and_level(ind_decl, E_KERNEL_INVALID_CTOR)?;
            let ind_is_prop = checker.levels.is_zero(ind_level)?;
            let param_fvs: Vec<KExprId> = ind_params.iter().map(|&(_, fv, _)| fv).collect();
            let c_disp = checker.dag.names().display(decl.name);
            let i_disp = checker.dag.names().display(induct);
            let mut cur = checker.check_param_telescope_match(
                ty_k, &ind_params, true, E_KERNEL_INVALID_CTOR,
                &format!("ctor `{c_disp}` has fewer than {} parameter binders", ind_params.len()),
                &format!("ctor `{c_disp}` parameter type disagrees with inductive `{i_disp}`"),
            )?;

            for field_idx in 0..nf {
                cur = checker.whnf(cur, 0)?;
                let KExpr::ForallE { name: _, ty: field_ty, body } = *checker.exprs.get(cur) else {
                    return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` has fewer than {nf} field binders (stopped at {field_idx})"));
                };
                let field_sort = checker.ensure_sort(field_ty, 0)?;
                if !ind_is_prop && !checker.levels.is_leq(field_sort, ind_level, 0, 0)? {
                    return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` field {field_idx} universe exceeds inductive universe level"));
                }
                let field_is_rec = if is_pinned_nested { true } else {
                    checker.check_strictly_positive(field_ty, &ind_block, &param_fvs, &ind_decl.level_params, 0)?
                };
                if field_is_rec && !ind_is_rec {
                    return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` has recursive field {field_idx}, but parent inductive `{i_disp}` declares isRec=false"));
                }
                let (_, fv_expr) = checker.push_local(field_ty, None)?;
                cur = checker.instantiate1(body, fv_expr)?;
            }

            let ret = checker.whnf(cur, 0)?;
            let (ret_head, ret_args) = checker.exprs.decompose_app(ret);
            let KExpr::Const { name: ret_nm, us: ret_us } = checker.exprs.get(ret_head).clone() else {
                return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` return type is not headed by inductive `{i_disp}`"));
            };
            if ret_nm != induct {
                return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` returns `{}` instead of parent inductive `{i_disp}`", checker.dag.names().display(ret_nm)));
            }
            if !checker.check_levels_match_params(&ret_us, &ind_decl.level_params)? {
                return kfail(E_KERNEL_INVALID_CTOR, "ctor return type universe args disagree with inductive levelParams");
            }
            let expected_ret_args = param_fvs.len().saturating_add(ind_ni as usize);
            if ret_args.len() != expected_ret_args {
                return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` return type has {} args, expected {expected_ret_args}", ret_args.len()));
            }
            for (i, &p_fv) in param_fvs.iter().enumerate() {
                if !checker.is_def_eq_core(ret_args[i], p_fv, 0)? {
                    return kfail(E_KERNEL_INVALID_CTOR, format!("ctor `{c_disp}` return parameter {i} disagrees with inductive parameter binder"));
                }
            }
            for &idx_arg in &ret_args[param_fvs.len()..] {
                if checker.expr_mentions_any(idx_arg, &ind_block, 0)? {
                    return kfail(E_KERNEL_INVALID_CTOR, "ctor return index illegally mentions inductive block");
                }
            }
            Ok(())
        })?;
        self.run_decl_driver(decl, DeclCheckPayload::Ctor {
            has_value_expr: decl.value_expr.is_some(), ctor_name: decl.name, cidx,
            ctor_num_params: num_params, ctor_num_fields: num_fields, ctor_lps: &decl.level_params,
            ind_num_params: ind_np, ind_ctors, ind_lps: &ind_decl.level_params, ind_is_rec,
            max_depth: self.limits.max_depth, num_nested, is_delta_decl: is_delta,
            ctor_pinned_nested, ind_pinned_nested, ty_is_sort: true, strict_positivity_ok: true,
        }).map_err(|err| self.map_driver_step_err(err))
    }

    fn ind_supports_subsingleton_elim(&mut self, ind_decl: &ExportDecl) -> Result<bool, NoStdKernelError> {
        let ExportDeclDetail::Ind { num_params: _, num_indices: _, ref all, ref ctors, is_rec: _, is_reflexive: _, num_nested } = ind_decl.detail else { return Ok(false); };
        if all.len() != 1 || num_nested != 0 { return Ok(false); }
        if ctors.is_empty() { return Ok(true); }
        if ctors.len() > 1 { return Ok(false); }
        let Some(ctor_decl) = self.dag.get_decl(ctors[0]) else { return Ok(false); };
        let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields } = ctor_decl.detail else { return Ok(false); };
        if num_fields == 0 { return Ok(true); }
        self.with_saved_lctx(|checker| {
            let (ind_params, _) = checker.open_ind_params_and_level(ind_decl, E_KERNEL_INVALID_REC)?;
            let param_fvs: Vec<KExprId> = ind_params.iter().map(|&(_, fv, _)| fv).collect();
            let croot = checker.import_expr(ctor_decl.type_expr, 0)?;
            let Ok(cur) = checker.peel_param_binders(croot, &param_fvs, "subsingleton param") else { return Ok(false); };
            let nf = usize::try_from(num_fields).unwrap_or(usize::MAX);
            let Ok((fields, _, cur)) = checker.open_n_forall_binders(cur, nf, "subsingleton fields") else { return Ok(false); };
            let ret = checker.whnf(cur, 0)?;
            let (_, ret_args) = checker.exprs.decompose_app(ret);
            let ret_indices = ret_args.get(ind_params.len()..).unwrap_or(&[]);
            for &(fv_id, _, f_ty) in &fields {
                if checker.is_prop_type(f_ty, 0)? { continue; }
                if !ret_indices.iter().any(|&arg| matches!(*checker.exprs.get(arg), KExpr::FVar(id) if id == fv_id)) {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    fn get_rec_ctor_fields(&self, ctor_nm: u32, missing_msg: &'static str) -> Result<(&'a ExportDecl, usize), NoStdKernelError> {
        let cdecl = self.dag.get_decl(ctor_nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, missing_msg))?;
        let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields } = cdecl.detail else {
            return kfail(E_KERNEL_INVALID_REC, "ctor decl not Ctor");
        };
        let nf = usize::try_from(num_fields).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, "ctor num_fields overflow"))?;
        Ok((cdecl, nf))
    }

    fn with_rec_field_ih<F>(&mut self, f_ty: KExprId, fv_expr: KExprId, param_len: usize, build: F) -> Result<KExprId, NoStdKernelError>
    where
        F: FnOnce(&mut Self, &[(u32, KExprId, KExprId)], u32, &[KExprId], KExprId) -> Result<KExprId, NoStdKernelError>,
    {
        self.with_saved_lctx(|c3| {
            let (extra_binders, extra_fvs, fcur) = c3.open_all_forall_binders(f_ty)?;
            let (fhead, fargs) = c3.exprs.decompose_app(fcur);
            let KExpr::Const { name: rec_ind_nm, us: _ } = *c3.exprs.get(fhead) else {
                return kfail(E_KERNEL_INVALID_REC, "non-inductive recursive field in recursor synthesis");
            };
            let rec_indices = fargs.get(param_len..).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "recursive field missing parameter args"))?;
            let applied_f = c3.exprs.mk_apps(fv_expr, &extra_fvs)?;
            build(c3, &extra_binders, rec_ind_nm, rec_indices, applied_f)
        })
    }

    fn check_rec_decl(&mut self, decl: &ExportDecl, ty_k: KExprId, allowed_lps: &BTreeSet<u32>) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_REC, msg);
        if decl.value_expr.is_some() {
            return Err(inv(format!("recursor `{}` unexpectedly carries a value expression", self.dag.names().display(decl.name))));
        }
        let ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } = decl.detail else {
            return Err(inv("expected Rec detail".to_string()));
        };
        if all.is_empty() {
            return Err(inv(format!("recursor `{}` has empty `all` list", self.dag.names().display(decl.name))));
        }
        let rec_pinned_nested = self.dag.is_pinned_lean435_nested_decl(decl.name);
        let parent_pinned_nested = self.dag.is_pinned_lean435_nested_decl(all[0]);
        if rec_pinned_nested && parent_pinned_nested
            && verify_nested_inductive_admission(1, true, self.is_delta_decl_id(decl.name), rec_pinned_nested, parent_pinned_nested).is_ok()
        {
            let _ = self.ensure_sort(ty_k, 0)?;
            for rule in rules {
                self.validate_expr_level_params(rule.rhs, allowed_lps)?;
                let rhs_k = self.import_expr(rule.rhs, 0)?;
                let _ = self.infer_type_core(rhs_k, true, 0)?;
            }
            self.check_budget(0)?;
            return Ok(VerifiedDeclSummary {
                name: decl.name, kind: DriverDeclKind::Rec, permitted_axiom_bit: 0,
                is_monomorphic: decl.level_params.is_empty(), type_is_strict_prop: false,
                value_matches_type: false, kind_obligations_verified: true,
            });
        }

        let rec_name_str = self.dag.names().display(decl.name);
        let target_idx = all.iter().position(|&ind_nm| rec_name_str == format!("{}.rec", self.dag.names().display(ind_nm)))
            .ok_or_else(|| inv(format!("recursor `{rec_name_str}` does not match `<ind>.rec` for any inductive in `all`")))?;
        let target_ind_nm = all[target_idx];
        let target_ind_decl = self.dag.get_decl(target_ind_nm)
            .ok_or_else(|| inv(format!("recursor `{rec_name_str}` references missing inductive `{}`", self.dag.names().display(target_ind_nm))))?;
        let ExportDeclDetail::Ind { num_params: ind_np, num_indices: ind_ni, all: ref ind_all, ctors: ref target_ctors, is_rec: _, is_reflexive: _, num_nested } = target_ind_decl.detail else {
            return Err(inv(format!("recursor `{rec_name_str}` target `{}` is not an Ind", self.dag.names().display(target_ind_nm))));
        };
        if num_nested != 0 || ind_all != all {
            return Err(inv(format!("recursor `{rec_name_str}` disagrees with inductive `all` or uses unsupported nested inductive")));
        }

        let mut total_minors: u64 = 0;
        for &sib_nm in all {
            let sdecl = self.dag.get_decl(sib_nm).ok_or_else(|| inv(format!("recursor `{rec_name_str}` references missing sibling inductive `{}`", self.dag.names().display(sib_nm))))?;
            let ExportDeclDetail::Ind { num_params: s_np, num_indices: _, all: _, ctors: ref s_ctors, is_rec: _, is_reflexive: _, num_nested: s_nested } = sdecl.detail else {
                return Err(inv(format!("recursor `{rec_name_str}` sibling `{}` is not an Ind", self.dag.names().display(sib_nm))));
            };
            if s_np != ind_np || s_nested != 0 {
                return Err(inv(format!("recursor `{rec_name_str}` sibling `{}` metadata mismatch", self.dag.names().display(sib_nm))));
            }
            total_minors = total_minors.saturating_add(s_ctors.len() as u64);
        }

        let ind_level = self.with_saved_lctx(|checker| Ok(checker.open_ind_params_and_level(target_ind_decl, E_KERNEL_INVALID_REC)?.1))?;
        let ind_is_prop = self.levels.is_zero(ind_level)?;
        let ind_def_nonzero = self.levels.is_definitely_nonzero(ind_level, 0);
        let subsingleton_ok = self.ind_supports_subsingleton_elim(target_ind_decl)?;
        let can_large_elim = ind_def_nonzero || subsingleton_ok;
        let k_single_ctor_zero_fields = target_ctors.len() == 1
            && self.dag.get_decl(target_ctors[0]).is_some_and(|cd| matches!(cd.detail, ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: 0 }));
        let verified_k = VerifiedRecKFlag::verify(ind_is_prop, all.len(), target_ctors.len(), k_single_ctor_zero_fields, k)
            .map_err(|err| inv(format!("recursor `{rec_name_str}` k-reduction flag ({k}) failed Verus check_rec_k_flag_exact ({err:?})")))?;
        let rec_telescope_inp = RecTelescopeInput {
            has_value_expr: decl.value_expr.is_some(), all_len: all.len(), num_params, ind_num_params: ind_np,
            num_indices, ind_num_indices: ind_ni, num_motives, num_minors, total_minors,
            rules_len: rules.len(), target_ctors_len: target_ctors.len(),
            ind_is_prop, can_large_elim, k_flag: verified_k.k_flag(), k_single_ctor_zero_fields,
        };
        let elim_mode = validate_rec_telescope_and_elim(rec_telescope_inp, &decl.level_params, &target_ind_decl.level_params)
            .map_err(|err| match err {
                IndCoreError::IllegalPropElim => NoStdKernelError::new(E_KERNEL_ILLEGAL_PROP_ELIM, format!("recursor `{rec_name_str}` illegally eliminates non-subsingleton Prop inductive into Sort u")),
                _ => inv(format!("recursor `{rec_name_str}` failed Verus validate_rec_telescope_and_elim ({err:?})")),
            })?;
        let verified_large_elim = VerifiedLargeElimProof::verify(!ind_def_nonzero, matches!(elim_mode, RecElimMode::PropOnly), all.len(), target_ctors.len(), subsingleton_ok)
            .map_err(|_| NoStdKernelError::new(E_KERNEL_ILLEGAL_PROP_ELIM, format!("recursor `{rec_name_str}` failed Verus check_prop_large_elim_sound")))?;
        let elim_level = if verified_large_elim.elim_into_prop() { self.levels.zero() } else { self.levels.alloc(KLevel::Param(decl.level_params[0]))? };

        for (idx, (&expected_ctor, rule)) in target_ctors.iter().zip(rules.iter()).enumerate() {
            let ExportRecRule { ctor, nfields, rhs: _ } = *rule;
            if ctor != expected_ctor {
                return Err(inv(format!("recursor `{rec_name_str}` rule {idx} ctor `{}` != expected `{}`", self.dag.names().display(ctor), self.dag.names().display(expected_ctor))));
            }
            let (_, nf) = self.get_rec_ctor_fields(ctor, "recursor rule references unknown or non-Ctor ctor")?;
            if nfields != nf as u64 {
                return Err(inv(format!("recursor `{rec_name_str}` rule `{}` nfields ({nfields}) != ctor num_fields ({nf})", self.dag.names().display(ctor))));
            }
        }
        let _ = self.ensure_sort(ty_k, 0)?;

        let ind_lps_k: Vec<KLevelId> = target_ind_decl.level_params.iter().map(|&lp| self.levels.alloc(KLevel::Param(lp))).collect::<Result<_, _>>()?;
        let rec_lps_k: Vec<KLevelId> = decl.level_params.iter().map(|&lp| self.levels.alloc(KLevel::Param(lp))).collect::<Result<_, _>>()?;
        let ind_block: BTreeSet<u32> = all.iter().copied().collect();

        let (expected_rec_ty, expected_rule_rhss) = self.with_saved_lctx(|checker| {
            let (param_binders, _) = checker.open_ind_params_and_level(target_ind_decl, E_KERNEL_INVALID_REC)?;
            let param_fvs: Vec<KExprId> = param_binders.iter().map(|&(_, fv, _)| fv).collect();

            let (mut motive_binders, mut motive_fvs) = (Vec::with_capacity(all.len()), Vec::with_capacity(all.len()));
            let elim_sort = checker.exprs.alloc(KExpr::Sort(elim_level))?;
            for &sib_nm in all {
                let sdecl = checker.dag.get_decl(sib_nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "missing sibling inductive"))?;
                let ExportDeclDetail::Ind { num_params: _, num_indices: s_ni, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } = sdecl.detail else {
                    return kfail(E_KERNEL_INVALID_REC, "sibling not Ind");
                };
                let motive_ty = checker.with_saved_lctx(|c2| {
                    let scur = c2.import_expr(sdecl.type_expr, 0)?;
                    let scur = c2.peel_param_binders(scur, &param_fvs, "malformed sibling parameter telescope")?;
                    let s_ni_u = usize::try_from(s_ni).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, "num_indices overflow"))?;
                    let (mut all_m_binders, idx_fvs, _) = c2.open_n_forall_binders(scur, s_ni_u, "malformed sibling index telescope")?;
                    let sib_c = c2.exprs.alloc(KExpr::Const { name: sib_nm, us: ind_lps_k.clone() })?;
                    let sib_p = c2.exprs.mk_apps(sib_c, &param_fvs)?;
                    let major_ty = c2.exprs.mk_apps(sib_p, &idx_fvs)?;
                    let (m_fv_id, _) = c2.push_local(major_ty, None)?;
                    all_m_binders.push((m_fv_id, major_ty, major_ty));
                    c2.mk_forall_binders(&all_m_binders, elim_sort)
                })?;
                let (fv_id, fv_expr) = checker.push_local(motive_ty, None)?;
                motive_binders.push((fv_id, fv_expr, motive_ty));
                motive_fvs.push(fv_expr);
            }

            let (mut minor_binders, mut minor_fvs) = (Vec::new(), Vec::new());
            let mut target_rule_specs: Vec<(KExprId, u32)> = Vec::with_capacity(target_ctors.len());
            for (sib_idx, &sib_nm) in all.iter().enumerate() {
                let sdecl = checker.dag.get_decl(sib_nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "missing sibling inductive"))?;
                let ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: ref s_ctors, is_rec: _, is_reflexive: _, num_nested: _ } = sdecl.detail else {
                    return kfail(E_KERNEL_INVALID_REC, "sibling not Ind");
                };
                for &ctor_nm in s_ctors {
                    let (cdecl, nf) = checker.get_rec_ctor_fields(ctor_nm, "missing ctor in minor synth")?;
                    let minor_ty = checker.with_saved_lctx(|c2| {
                        let ccur = c2.import_expr(cdecl.type_expr, 0)?;
                        let ccur = c2.peel_param_binders(ccur, &param_fvs, "ctor param telescope malformed")?;
                        let (field_binders, field_fvs, ccur) = c2.open_n_forall_binders(ccur, nf, "ctor field telescope malformed")?;
                        let mut ih_tys = Vec::new();
                        for &(_, fv_expr, f_ty) in &field_binders {
                            if c2.expr_mentions_any(f_ty, &ind_block, 0)? {
                                ih_tys.push(c2.with_rec_field_ih(f_ty, fv_expr, param_fvs.len(), |c3, extra_binders, rec_ind_nm, rec_indices, applied_f| {
                                    let rec_m_idx = all.iter().position(|&a| a == rec_ind_nm)
                                        .ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "recursive field head outside inductive block"))?;
                                    let ih_body = c3.exprs.mk_apps(motive_fvs[rec_m_idx], rec_indices)?;
                                    let ih_body = c3.exprs.alloc(KExpr::App(ih_body, applied_f))?;
                                    c3.mk_forall_binders(extra_binders, ih_body)
                                })?);
                            }
                        }
                        let ret = c2.whnf(ccur, 0)?;
                        let (_, ret_args) = c2.exprs.decompose_app(ret);
                        let ret_indices = ret_args.get(param_fvs.len()..).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, "ctor return type missing params"))?;
                        let ctor_c = c2.exprs.alloc(KExpr::Const { name: ctor_nm, us: ind_lps_k.clone() })?;
                        let ctor_p = c2.exprs.mk_apps(ctor_c, &param_fvs)?;
                        let ctor_app = c2.exprs.mk_apps(ctor_p, &field_fvs)?;
                        let minor_ret = c2.exprs.mk_apps(motive_fvs[sib_idx], ret_indices)?;
                        let minor_ret = c2.exprs.alloc(KExpr::App(minor_ret, ctor_app))?;
                        let mut ih_binders = Vec::with_capacity(ih_tys.len());
                        for ih_ty in ih_tys {
                            let (ih_id, ih_fv) = c2.push_local(ih_ty, None)?;
                            ih_binders.push((ih_id, ih_fv, ih_ty));
                        }
                        let with_ihs = c2.mk_forall_binders(&ih_binders, minor_ret)?;
                        c2.mk_forall_binders(&field_binders, with_ihs)
                    })?;
                    let (fv_id, fv_expr) = checker.push_local(minor_ty, None)?;
                    minor_binders.push((fv_id, fv_expr, minor_ty));
                    minor_fvs.push(fv_expr);
                    if sib_idx == target_idx { target_rule_specs.push((fv_expr, ctor_nm)); }
                }
            }

            let target_suffix = checker.with_saved_lctx(|c2| {
                let tcur = c2.import_expr(target_ind_decl.type_expr, 0)?;
                let tcur = c2.peel_param_binders(tcur, &param_fvs, "target ind param telescope malformed")?;
                let ni_u = usize::try_from(ind_ni).map_err(|_| NoStdKernelError::new(E_KERNEL_INVALID_REC, "target num_indices overflow"))?;
                let (mut all_tail, idx_fvs, _) = c2.open_n_forall_binders(tcur, ni_u, "target ind index telescope malformed")?;
                let ind_c = c2.exprs.alloc(KExpr::Const { name: target_ind_nm, us: ind_lps_k.clone() })?;
                let ind_p = c2.exprs.mk_apps(ind_c, &param_fvs)?;
                let major_ty = c2.exprs.mk_apps(ind_p, &idx_fvs)?;
                let (maj_id, maj_fv) = c2.push_local(major_ty, None)?;
                let ret = c2.exprs.mk_apps(motive_fvs[target_idx], &idx_fvs)?;
                let ret = c2.exprs.alloc(KExpr::App(ret, maj_fv))?;
                all_tail.push((maj_id, maj_fv, major_ty));
                c2.mk_forall_binders(&all_tail, ret)
            })?;

            let mut prefix_binders = Vec::with_capacity(param_binders.len().saturating_add(motive_binders.len()).saturating_add(minor_binders.len()));
            prefix_binders.extend_from_slice(&param_binders);
            prefix_binders.extend_from_slice(&motive_binders);
            prefix_binders.extend_from_slice(&minor_binders);
            let expected_rec_ty = checker.mk_forall_binders(&prefix_binders, target_suffix)?;

            let mut expected_rhss = Vec::with_capacity(target_rule_specs.len());
            for &(minor_fv, ctor_nm) in &target_rule_specs {
                let (cdecl, nf) = checker.get_rec_ctor_fields(ctor_nm, "missing ctor in rhs synth")?;
                let rule_inner = checker.with_saved_lctx(|c2| {
                    let ccur = c2.import_expr(cdecl.type_expr, 0)?;
                    let ccur = c2.peel_param_binders(ccur, &param_fvs, "ctor param telescope malformed in rhs synth")?;
                    let (field_binders, field_fvs, _) = c2.open_n_forall_binders(ccur, nf, "ctor field telescope malformed in rhs synth")?;
                    let mut ih_terms = Vec::new();
                    for &(_, fv_expr, f_ty) in &field_binders {
                        if c2.expr_mentions_any(f_ty, &ind_block, 0)? {
                            ih_terms.push(c2.with_rec_field_ih(f_ty, fv_expr, param_fvs.len(), |c3, extra_binders, rec_ind_nm, rec_indices, applied_f| {
                                let rec_const_nm = if rec_ind_nm == target_ind_nm { decl.name } else {
                                    let sib_rec_str = format!("{}.rec", c3.dag.names().display(rec_ind_nm));
                                    c3.dag.names().lookup_dotted(&sib_rec_str)
                                        .ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_REC, format!("missing mutual recursor `{sib_rec_str}` in export DAG")))?
                                };
                                let mut rec_call = c3.exprs.alloc(KExpr::Const { name: rec_const_nm, us: rec_lps_k.clone() })?;
                                for slice in [&param_fvs[..], &motive_fvs[..], &minor_fvs[..], rec_indices] {
                                    rec_call = c3.exprs.mk_apps(rec_call, slice)?;
                                }
                                rec_call = c3.exprs.alloc(KExpr::App(rec_call, applied_f))?;
                                c3.mk_lam_binders(extra_binders, rec_call)
                            })?);
                        }
                    }
                    let body_app = c2.exprs.mk_apps(minor_fv, &field_fvs)?;
                    let body_app = c2.exprs.mk_apps(body_app, &ih_terms)?;
                    c2.mk_lam_binders(&field_binders, body_app)
                })?;
                expected_rhss.push(checker.mk_lam_binders(&prefix_binders, rule_inner)?);
            }
            Ok((expected_rec_ty, expected_rhss))
        })?;

        if !self.is_def_eq_core(ty_k, expected_rec_ty, 0)? {
            return Err(inv(format!("recursor `{rec_name_str}` type does not match canonical synthesized recursor type")));
        }

        let pm_count = num_params.saturating_add(num_motives).saturating_add(num_minors) as usize;
        for (rule, &expected_rhs) in rules.iter().zip(expected_rule_rhss.iter()) {
            self.validate_expr_level_params(rule.rhs, allowed_lps)?;
            let rhs_k = self.import_expr(rule.rhs, 0)?;
            let _ = self.infer_type_core(rhs_k, true, 0)?;
            if !self.is_def_eq_core(rhs_k, expected_rhs, 0)? {
                return Err(inv(format!("recursor `{rec_name_str}` rule `{}` rhs disagrees with canonical iota-reduction equation", self.dag.names().display(rule.ctor))));
            }
            let total_lams = pm_count.saturating_add(rule.nfields as usize);
            let body_eq = self.with_saved_lctx(|checker| {
                let (mut cur_a, mut cur_e) = (rhs_k, expected_rhs);
                for _ in 0..total_lams {
                    let (&KExpr::Lam { name: _, ty: t1, body: b1 }, &KExpr::Lam { name: _, ty: t2, body: b2 }) =
                        (checker.exprs.get(cur_a), checker.exprs.get(cur_e)) else { return Ok(false); };
                    if !checker.is_def_eq_core(t1, t2, 0)? { return Ok(false); }
                    let (_, fv) = checker.push_local(t1, None)?;
                    cur_a = checker.instantiate1(b1, fv)?;
                    cur_e = checker.instantiate1(b2, fv)?;
                }
                checker.expr_alpha_eq(cur_a, cur_e, 0)
            })?;
            if !body_eq {
                return Err(inv(format!("recursor `{rec_name_str}` rule `{}` rhs body is not structurally equal to canonical minor application", self.dag.names().display(rule.ctor))));
            }
        }
        self.run_decl_driver(decl, DeclCheckPayload::Rec {
            inp: rec_telescope_inp, rec_lps: &decl.level_params, ind_lps: &target_ind_decl.level_params,
            ty_is_sort: true, rules_verified: true,
        }).map_err(|err| self.map_driver_step_err(err))
    }

    fn check_decl(&mut self, decl: &ExportDecl) -> Result<VerifiedDeclSummary, NoStdKernelError> {
        self.decl_checked_type_cache.clear();
        self.decl_inferred_type_cache.clear();
        self.decl_whnf_cache.clear();
        self.decl_def_eq_true_cache.clear();
        let lp_count = check_export_dag_level_param_count_and_unique(&decl.level_params, self.limits.max_depth.max(MAX_NOSTD_EXPR_DEPTH))
            .map_err(|_| NoStdKernelError::new(E_KERNEL_UNBOUND_LEVEL_PARAM, format!("duplicate or excessive universe level parameters in declaration `{}`", self.dag.names().display(decl.name))))?;
        let allowed_lps: BTreeSet<u32> = decl.level_params[..lp_count].iter().copied().collect();
        self.validate_expr_level_params(decl.type_expr, &allowed_lps)?;
        if let Some(val_id) = decl.value_expr { self.validate_expr_level_params(val_id, &allowed_lps)?; }
        let ty_k = self.import_expr(decl.type_expr, 0)?;

        match &decl.detail {
            ExportDeclDetail::Axiom => {
                let denial = self.axiom_denial_code();
                let ax_name = self.dag.names().display(decl.name);
                let actual_digest = self.dag.compute_transitive_decl_digest_by_id(decl.name).map_err(|e| NoStdKernelError::new(denial, e.message))?;
                let _ = self.ensure_sort(ty_k, 0)?;
                let pinned_opt = NOSTD_PINNED_PERMITTED_AXIOM_PINS.iter().find(|&&(allowed, _)| allowed == ax_name);
                let digest_matches = pinned_opt.is_some_and(|&(_, hex)| decode_hex32_strict(hex).is_ok_and(|pin| pin == actual_digest));
                let verified_ax = VerifiedPinnedAxiom::verify(ax_name, actual_digest, pinned_opt.is_some(), digest_matches).map_err(|err| match err {
                    ExportDagParseCoreError::InvalidRecordEnvelope => NoStdKernelError::new(denial, format!("reachable forbidden axiom `{}`", self.dag.names().display(decl.name))),
                    _ => NoStdKernelError::new(denial, format!("forged permitted axiom `{}`: transitive Merkle digest disagrees with pinned Lean 4.35 axiom", self.dag.names().display(decl.name))),
                })?;
                self.run_decl_driver(decl, DeclCheckPayload::Axiom {
                    ax_name_bytes: verified_ax.name().as_bytes(), actual_digest: verified_ax.digest(), ty_is_sort: true,
                }).map_err(|err| match err {
                    DriverCoreError::ForgedAxiomDigest => NoStdKernelError::new(denial, format!("forged permitted axiom `{}`: transitive Merkle digest disagrees with pinned Lean 4.35 axiom", verified_ax.name())),
                    DriverCoreError::ForbiddenAxiom => NoStdKernelError::new(denial, format!("reachable forbidden axiom `{}`", verified_ax.name())),
                    other => self.map_driver_step_err(other),
                })
            }
            ExportDeclDetail::Thm => {
                let ty_level = self.ensure_sort(ty_k, 0)?;
                if !self.levels.is_zero(ty_level)? {
                    return kfail(E_KERNEL_THEOREM_NOT_PROP, format!("theorem `{}` type does not live in Prop (Sort 0)", self.dag.names().display(decl.name)));
                }
                let val_id = decl.value_expr.ok_or_else(|| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, format!("theorem `{}` missing proof term", self.dag.names().display(decl.name))))?;
                let val_k = self.import_expr(val_id, 0)?;
                let val_ty = self.infer_type_core(val_k, true, 0)?;
                let eq = self.is_def_eq_core(val_ty, ty_k, 0)?;
                self.run_decl_driver(decl, DeclCheckPayload::Thm {
                    ty_is_sort: true, ty_sort_level: ty_level.0, level_fuel: 256, has_value_expr: true, val_ty_def_eq_ty: eq,
                }).map_err(|err| match err {
                    DriverCoreError::TheoremNotProp => NoStdKernelError::new(E_KERNEL_THEOREM_NOT_PROP, format!("theorem `{}` type does not live in Prop (Sort 0)", self.dag.names().display(decl.name))),
                    DriverCoreError::TypeMismatch => NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, format!("theorem `{}` proof term type does not match theorem statement", self.dag.names().display(decl.name))),
                    other => self.map_driver_step_err(other),
                })
            }
            ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Opaque => {
                let is_opaque = matches!(decl.detail, ExportDeclDetail::Opaque);
                let _ = self.ensure_sort(ty_k, 0)?;
                let val_id = decl.value_expr.ok_or_else(|| NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, format!("def `{}` missing value term", self.dag.names().display(decl.name))))?;
                let val_k = self.import_expr(val_id, 0)?;
                let val_ty = self.infer_type_core(val_k, true, 0)?;
                let eq = self.is_def_eq_core(val_ty, ty_k, 0)?;
                let payload = if is_opaque {
                    DeclCheckPayload::Opaque { ty_is_sort: true, has_value_expr: true, val_ty_def_eq_ty: eq }
                } else {
                    DeclCheckPayload::Def { ty_is_sort: true, has_value_expr: true, val_ty_def_eq_ty: eq }
                };
                self.run_decl_driver(decl, payload).map_err(|err| match err {
                    DriverCoreError::TypeMismatch => NoStdKernelError::new(E_KERNEL_TYPE_MISMATCH, format!("def `{}` value type does not match declared type", self.dag.names().display(decl.name))),
                    other => self.map_driver_step_err(other),
                })
            }
            ExportDeclDetail::Quot { quot_kind } => {
                self.check_quot_decl(decl, *quot_kind, ty_k)?;
                let driver_qk = match *quot_kind {
                    QuotKind::Type => DriverQuotKind::Type, QuotKind::Ctor => DriverQuotKind::Ctor,
                    QuotKind::Lift => DriverQuotKind::Lift, QuotKind::Ind => DriverQuotKind::Ind,
                };
                self.run_decl_driver(decl, DeclCheckPayload::Quot {
                    quot_kind: driver_qk, has_value_expr: decl.value_expr.is_some(),
                    quot_eq_single_ctor_valid: true, ty_is_sort: true, quot_shape_valid: true,
                }).map_err(|err| self.map_driver_step_err(err))
            }
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => self.check_ind_decl(decl, ty_k),
            ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: _ } => self.check_ctor_decl(decl, ty_k),
            ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => self.check_rec_decl(decl, ty_k, &allowed_lps),
        }
    }
}

// ============================================================================
// 4. Reachable Closure Acyclicity & Topological Ordering
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState { Unvisited, Visiting, Visited }

pub(super) fn collect_decl_detail_deps<E: AstEnvView + ?Sized>(env: &E, decl: &ExportDecl, raw_deps: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> {
    let map_err = |e: crate::option_b_dag::OptionBNoStdError| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, e.message);
    collect_expr_deps_in_env(env, decl.type_expr, true, raw_deps).map_err(map_err)?;
    if let Some(v) = decl.value_expr { collect_expr_deps_in_env(env, v, true, raw_deps).map_err(map_err)?; }
    match &decl.detail {
        ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: _ } => {
            raw_deps.extend(all.iter().copied());
            raw_deps.extend(ctors.iter().copied());
        }
        ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => { raw_deps.insert(*induct); }
        ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => {
            raw_deps.extend(all.iter().copied());
            for r in rules {
                raw_deps.insert(r.ctor);
                collect_expr_deps_in_env(env, r.rhs, true, raw_deps).map_err(map_err)?;
            }
        }
        ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm
        | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => {}
    }
    Ok(())
}

pub(super) fn run_topo_dfs<F, D>(
    roots: &[u32],
    rep_of: &BTreeMap<u32, u32>,
    block_members: &BTreeMap<u32, Vec<u32>>,
    max_decls: usize,
    mut collect_deps: F,
    display_name: D,
) -> Result<Vec<Vec<u32>>, NoStdKernelError>
where
    F: FnMut(u32) -> Result<Vec<u32>, NoStdKernelError>,
    D: Fn(u32) -> String,
{
    struct Frame { rep: u32, deps: Vec<u32>, next_idx: usize }
    let (mut state, mut topo_blocks, mut total_decls) = (BTreeMap::new(), Vec::new(), 0usize);
    for &root_name in roots {
        let root_rep = *rep_of.get(&root_name).unwrap_or(&root_name);
        if state.get(&root_rep).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited { continue; }
        let root_deps = collect_deps(root_rep)?;
        state.insert(root_rep, VisitState::Visiting);
        let mut stack = vec![Frame { rep: root_rep, deps: root_deps, next_idx: 0 }];
        while let Some(frame) = stack.last_mut() {
            if frame.next_idx < frame.deps.len() {
                let next_rep = frame.deps[frame.next_idx];
                frame.next_idx = frame.next_idx.saturating_add(1);
                match state.get(&next_rep).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue,
                    VisitState::Visiting => return kfail(E_KERNEL_CYCLIC_DECL, format!("cyclic declaration dependency involving `{}` detected", display_name(next_rep))),
                    VisitState::Unvisited => {
                        let ndeps = collect_deps(next_rep)?;
                        state.insert(next_rep, VisitState::Visiting);
                        stack.push(Frame { rep: next_rep, deps: ndeps, next_idx: 0 });
                    }
                }
            } else {
                let done_rep = frame.rep;
                stack.pop();
                state.insert(done_rep, VisitState::Visited);
                let members = block_members.get(&done_rep).cloned().unwrap_or_else(|| vec![done_rep]);
                total_decls = total_decls.saturating_add(members.len());
                if total_decls > max_decls {
                    return kfail(E_KERNEL_DECL_LIMIT_EXCEEDED, format!("reachable declarations ({total_decls}) exceed limit ({max_decls})"));
                }
                topo_blocks.push(members);
            }
        }
    }
    Ok(topo_blocks)
}

fn build_reachable_topo_order(dag: &ExportDag, root_name: u32, limits: &KernelCheckLimits) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    build_reachable_topo_order_multi(dag, &[root_name], limits)
}

fn build_reachable_topo_order_multi(dag: &ExportDag, root_names: &[u32], limits: &KernelCheckLimits) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    if root_names.is_empty() { return kfail(E_KERNEL_UNKNOWN_CONST, "at least one root declaration is required"); }
    for &root_name in root_names {
        if dag.get_decl(root_name).is_none() {
            return kfail(E_KERNEL_UNKNOWN_CONST, format!("target root `{}` absent from export DAG", dag.names().display(root_name)));
        }
    }
    let mut rep_of: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_members: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut ind_block_by_primary: BTreeMap<u32, (Vec<u32>, Vec<u32>)> = BTreeMap::new();

    for &nm in dag.decl_order() {
        let Some(ExportDecl { detail: ExportDeclDetail::Ind { num_params: _, num_indices: _, ref all, ref ctors, is_rec: _, is_reflexive: _, num_nested: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = dag.get_decl(nm) else { continue };
        let Some(&primary) = all.first() else { continue };
        if !all.contains(&nm) || !all.iter().all(|&sib| dag.get_decl(sib).is_some_and(|sd| matches!(&sd.detail, ExportDeclDetail::Ind { num_params: _, num_indices: _, all: sib_all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } if sib_all == all))) {
            continue;
        }
        let (block_all, members) = ind_block_by_primary.entry(primary).or_insert_with(|| (all.clone(), Vec::new()));
        if block_all != all {
            return kfail(E_KERNEL_INVALID_IND, format!("inductive `{}` has inconsistent `all` list for SCC primary `{}`", dag.names().display(nm), dag.names().display(primary)));
        }
        for &a in all { if !members.contains(&a) { members.push(a); } }
        for &c in ctors {
            let ok = dag.get_decl(c).is_some_and(|cd| matches!(cd.detail, ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } if induct == nm));
            if ok && !members.contains(&c) { members.push(c); }
        }
    }
    for &nm in dag.decl_order() {
        let Some(ExportDecl { detail: ExportDeclDetail::Rec { ref all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ }, name: _, kind: _, level_params: _, type_expr: _, value_expr: _ }) = dag.get_decl(nm) else { continue };
        if let Some(&primary) = all.first() {
            if let Some((block_all, members)) = ind_block_by_primary.get_mut(&primary) {
                if block_all == all && !members.contains(&nm) { members.push(nm); }
            }
        }
    }
    for (primary, (block_all, mut members)) in ind_block_by_primary {
        members.sort_by_key(|&m| match dag.get_decl(m).map(|d| d.kind) {
            Some(ExportDeclKind::Ind) => 0u8, Some(ExportDeclKind::Ctor) => 1u8, Some(ExportDeclKind::Rec) => 2u8, _ => 3u8,
        });
        for &m in &members {
            let mdecl = dag.get_decl(m).ok_or_else(|| NoStdKernelError::new(E_KERNEL_INVALID_IND, format!("inductive SCC member `{}` missing from DAG", dag.names().display(m))))?;
            let member_ok = match &mdecl.detail {
                ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ }
                | ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => all == &block_all,
                ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => block_all.contains(induct),
                ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => false,
            };
            if !member_ok {
                return kfail(E_KERNEL_INVALID_IND, format!("declaration `{}` violates inductive SCC invariant for `{}`", dag.names().display(m), dag.names().display(primary)));
            }
            if rep_of.insert(m, primary).is_some() {
                return kfail(E_KERNEL_INVALID_IND, format!("declaration `{}` assigned to multiple inductive SCCs", dag.names().display(m)));
            }
        }
        block_members.insert(primary, members);
    }
    for &nm in dag.decl_order() {
        if !rep_of.contains_key(&nm) {
            rep_of.insert(nm, nm);
            block_members.insert(nm, vec![nm]);
        }
    }

    let collect_block_deps = |rep: u32| -> Result<Vec<u32>, NoStdKernelError> {
        let members = block_members.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind_block = members.iter().any(|&m| dag.get_decl(m).is_some_and(|d| matches!(d.kind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec)));
        let mut raw_deps = BTreeSet::new();
        for &m in &members {
            let decl = dag.get_decl(m).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("declaration `{}` missing from export DAG", dag.names().display(m))))?;
            collect_decl_detail_deps(dag, decl, &mut raw_deps)?;
        }
        let (mut dep_reps, mut seen_reps) = (Vec::with_capacity(raw_deps.len()), BTreeSet::new());
        for dep in raw_deps {
            if dag.get_decl(dep).is_none() {
                return kfail(E_KERNEL_UNKNOWN_CONST, format!("reachable declaration `{}` references undeclared constant `{}`", dag.names().display(rep), dag.names().display(dep)));
            }
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep {
                if !is_ind_block {
                    return kfail(E_KERNEL_CYCLIC_DECL, format!("self-cyclic declaration `{}` detected in export DAG", dag.names().display(rep)));
                }
                continue;
            }
            if seen_reps.insert(drep) { dep_reps.push(drep); }
        }
        Ok(dep_reps)
    };
    run_topo_dfs(root_names, &rep_of, &block_members, limits.max_decls, collect_block_deps, |id| dag.names().display(id))
}

fn tally_decl_kind(kind: ExportDeclKind, disp: impl FnOnce() -> String, theorems: &mut usize, defs: &mut usize, axioms: &mut BTreeSet<String>) {
    match kind {
        ExportDeclKind::Thm => *theorems = theorems.saturating_add(1),
        ExportDeclKind::Def | ExportDeclKind::Opaque => *defs = defs.saturating_add(1),
        ExportDeclKind::Axiom => { axioms.insert(disp()); }
        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec | ExportDeclKind::Quot => {}
    }
}

fn ordered_permitted_axioms(axioms_set: &BTreeSet<String>) -> Vec<String> {
    NOSTD_PERMITTED_AXIOMS.iter().filter(|&&a| axioms_set.contains(a)).map(|&a| a.to_string()).collect()
}

pub fn check_export_dag_kernel(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits) -> Result<NoStdKernelReport, NoStdKernelError> {
    check_export_dag_kernel_with_mode(dag, target_root, limits, KernelEvalMode::Standard)
}

pub fn check_export_dag_kernel_with_mode(dag: &ExportDag, target_root: &str, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<NoStdKernelReport, NoStdKernelError> {
    let mut noop = NoOpUnfoldObserver;
    check_export_dag_kernel_with_observer(dag, target_root, limits, eval_mode, &mut noop)
}

pub fn check_export_dag_kernel_with_observer<O: UnfoldObserver>(
    dag: &ExportDag,
    target_root: &str,
    limits: &KernelCheckLimits,
    eval_mode: KernelEvalMode,
    observer: &mut O,
) -> Result<NoStdKernelReport, NoStdKernelError> {
    validate_limits(limits)?;
    let root_name = dag.names().lookup_dotted(target_root)
        .ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("target root `{target_root}` absent from export DAG")))?;
    let topo_blocks = build_reachable_topo_order(dag, root_name, limits)?;
    let mut checker = KernelChecker::new_with_mode_and_observer(dag, *limits, eval_mode, observer);
    let (mut checked_decls, mut checked_theorems, mut checked_defs) = (0usize, 0usize, 0usize);
    let mut axioms_set = BTreeSet::new();

    for block in &topo_blocks {
        for &nm in block {
            let decl = dag.get_decl(nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("declaration `{}` missing", dag.names().display(nm))))?;
            checker.check_decl(decl).map_err(|mut err| {
                err.message = format!("in decl `{}` ({}): {}", dag.names().display(nm), decl.kind.as_str(), err.message);
                err
            })?;
            checked_decls = checked_decls.saturating_add(1);
            tally_decl_kind(decl.kind, || dag.names().display(nm), &mut checked_theorems, &mut checked_defs, &mut axioms_set);
        }
    }
    Ok(NoStdKernelReport {
        target_root: target_root.to_string(), checked_decls, checked_theorems, checked_defs,
        axioms_used: ordered_permitted_axioms(&axioms_set), steps_used: checker.steps,
        expr_nodes_allocated: checker.exprs.len(),
    })
}

// ============================================================================
// 5. Pre-Verified Base Checkpoint & Binary Merkle-Delta Replay (`NLD1`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseCheckpointRoots<'a> {
    AllDeclsInDag,
    ReachableFrom(&'a [&'a str]),
}

/// Sealed, immutable, pre-verified base kernel environment checkpoint.
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
pub struct BaseEnvCheckpoint {
    closure_blake3: [u8; 32],
    base_decl_names: BTreeSet<String>,
    verified_base_decl_ids: BTreeSet<u32>,
    sorted_base_decl_ids: Vec<u32>,
    base_permitted_axiom_mask: u8,
    base_axiom_masks: BTreeMap<u32, u8>,
    extra_base_names: BTreeMap<String, u32>,
    base_dag: ExportDag,
    levels: FrozenLevelArena,
    exprs: FrozenExprArena,
    export_level_map: BTreeMap<u64, KLevelId>,
    export_expr_map: BTreeMap<u64, KExprId>,
    checked_type_cache: BTreeMap<KExprId, KExprId>,
    inferred_type_cache: BTreeMap<KExprId, KExprId>,
    closed_whnf_cache: BTreeMap<KExprId, KExprId>,
    nat_pin_ok: bool,
    string_pin_ok: bool,
    nat_op_pin_ok: [bool; 8],
    axioms_used: Vec<String>,
    checked_theorems: usize,
    checked_defs: usize,
    steps_used: u64,
}

impl BaseEnvCheckpoint {
    pub const fn closure_blake3(&self) -> [u8; 32] { self.closure_blake3 }
    pub fn base_decl_count(&self) -> usize { self.base_decl_names.len() }
    pub fn base_decl_names(&self) -> &BTreeSet<String> { &self.base_decl_names }
    pub fn axioms_used(&self) -> &[String] { &self.axioms_used }
    pub const fn checked_theorems(&self) -> usize { self.checked_theorems }
    pub const fn checked_defs(&self) -> usize { self.checked_defs }
    pub const fn steps_used(&self) -> u64 { self.steps_used }
    pub fn expr_nodes_allocated(&self) -> usize { self.exprs.nodes.len() }

    fn lookup_name_by_display(&self, display: &str) -> Option<u32> {
        if display.is_empty() { return Some(0); }
        self.base_dag.names().lookup_dotted(display).or_else(|| self.extra_base_names.get(display).copied())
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
        Self { target_root: None, expected_statement: None, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: KernelCheckLimits::default_nostd() }
    }

    pub fn for_target_root(target_root: impl Into<String>) -> Self {
        Self { target_root: Some(target_root.into()), expected_statement: None, max_wire_bytes: MAX_DELTA_WIRE_BYTES, limits: KernelCheckLimits::default_nostd() }
    }
}

/// Sealed `#![no_std]` CIC binary Merkle-delta verification report.
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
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

impl BinaryDeltaKernelReport {
    pub fn target_axioms_used(&self) -> Option<&[String]> { self.target_axioms_used.as_deref() }
    pub const fn meaning_closure_blake3(&self) -> Option<[u8; 32]> { self.meaning_closure_blake3 }
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.base_closure_blake3 }
    pub const fn delta_payload_blake3(&self) -> [u8; 32] { self.delta_payload_blake3 }
    pub fn target_root(&self) -> Option<&str> { self.target_root.as_deref() }
    pub const fn base_decl_count(&self) -> usize { self.base_decl_count }
    pub const fn delta_checked_decls(&self) -> usize { self.delta_checked_decls }
    pub const fn delta_checked_theorems(&self) -> usize { self.delta_checked_theorems }
    pub const fn delta_checked_defs(&self) -> usize { self.delta_checked_defs }
    pub fn axioms_used(&self) -> &[String] { &self.axioms_used }
    pub const fn steps_used(&self) -> u64 { self.steps_used }
    pub const fn delta_expr_nodes_allocated(&self) -> usize { self.delta_expr_nodes_allocated }
    pub const fn total_expr_nodes_in_env(&self) -> usize { self.total_expr_nodes_in_env }
    pub const fn delta_wire_bytes(&self) -> usize { self.delta_wire_bytes }
}

fn validate_limits(limits: &KernelCheckLimits) -> Result<(), NoStdKernelError> {
    let KernelCheckLimits { max_steps, max_depth, max_expr_nodes, max_decls } = *limits;
    validate_driver_limits(DriverLimits { max_steps, max_depth, max_expr_nodes, max_decls })
        .map_err(|_| NoStdKernelError::new(E_KERNEL_FUEL_EXHAUSTED, "all KernelCheckLimits budgets must be strictly positive"))
}

fn check_no_delta_bit(val: u64, bit: u64, what: &str) -> Result<(), NoStdKernelError> {
    if (val & bit) != 0 { return kfail(E_KERNEL_ALLOC_EXCEEDED, format!("{what} collided with delta tag bit")); }
    Ok(())
}

pub fn checkpoint_base_env(base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_export_bytes: usize, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_env_with_mode(base_ndjson, roots, max_export_bytes, limits, KernelEvalMode::Standard)
}

pub fn checkpoint_base_env_with_mode(base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_export_bytes: usize, limits: &KernelCheckLimits, eval_mode: KernelEvalMode) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    let base_dag = ExportDag::parse_ndjson(base_ndjson, max_export_bytes).map_err(|e| NoStdKernelError::new(e.code, e.message))?;
    checkpoint_base_dag_with_mode(base_dag, roots, limits, eval_mode)
}

pub fn checkpoint_base_dag(base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    checkpoint_base_dag_with_mode(base_dag, roots, limits, KernelEvalMode::Standard)
}

pub fn checkpoint_base_dag_with_mode(
    base_dag: ExportDag,
    roots: BaseCheckpointRoots<'_>,
    limits: &KernelCheckLimits,
    eval_mode: KernelEvalMode,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    validate_limits(limits)?;
    let root_ids: Vec<u32> = match roots {
        BaseCheckpointRoots::AllDeclsInDag => {
            if base_dag.decl_order().is_empty() { return kfail(E_KERNEL_UNKNOWN_CONST, "base export DAG contains zero declarations"); }
            base_dag.decl_order().to_vec()
        }
        BaseCheckpointRoots::ReachableFrom(root_strs) => {
            if root_strs.is_empty() { return kfail(E_KERNEL_UNKNOWN_CONST, "BaseCheckpointRoots::ReachableFrom requires at least one root"); }
            root_strs.iter().map(|&rs| base_dag.names().lookup_dotted(rs).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("base checkpoint root `{rs}` absent from export DAG")))).collect::<Result<_, _>>()?
        }
    };
    let topo_blocks = build_reachable_topo_order_multi(&base_dag, &root_ids, limits)?;
    let (mut verified_base_decl_ids, mut base_decl_names, mut extra_base_names, mut axioms_set) =
        (BTreeSet::new(), BTreeSet::new(), BTreeMap::new(), BTreeSet::new());
    let (mut checked_theorems, mut checked_defs) = (0usize, 0usize);

    let (levels, exprs, export_level_map, export_expr_map, checked_type_cache, inferred_type_cache, closed_whnf_cache, nat_pin_ok, string_pin_ok, nat_op_pin_ok, steps_used) = {
        let mut checker = KernelChecker::new_with_mode_and_observer(&base_dag, *limits, eval_mode, NoOpUnfoldObserver);
        for block in &topo_blocks {
            for &nm in block {
                check_no_delta_bit(nm as u64, DELTA_NAME_BIT as u64, "base declaration name ID")?;
                let decl = base_dag.get_decl(nm).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("base declaration `{}` missing", base_dag.names().display(nm))))?;
                check_no_delta_bit(decl.type_expr, DELTA_ID_BIT, "base expression ID")?;
                if let Some(v) = decl.value_expr { check_no_delta_bit(v, DELTA_ID_BIT, "base expression ID")?; }
                checker.check_decl(decl).map_err(|mut err| {
                    err.message = format!("in base decl `{}` ({}): {}", base_dag.names().display(nm), decl.kind.as_str(), err.message);
                    err
                })?;
                verified_base_decl_ids.insert(nm);
                let disp = base_dag.names().display(nm);
                if base_dag.names().lookup_dotted(&disp).is_none() { extra_base_names.insert(disp.clone(), nm); }
                for &lp in &decl.level_params {
                    check_no_delta_bit(lp as u64, DELTA_NAME_BIT as u64, "base levelParam name ID")?;
                    let lp_disp = base_dag.names().display(lp);
                    if base_dag.names().lookup_dotted(&lp_disp).is_none() { extra_base_names.insert(lp_disp, lp); }
                }
                tally_decl_kind(decl.kind, || disp.clone(), &mut checked_theorems, &mut checked_defs, &mut axioms_set);
                base_decl_names.insert(disp);
            }
        }
        for &eid in checker.export_level_map.keys() { check_no_delta_bit(eid, DELTA_ID_BIT, "base level export ID")?; }
        for &eid in checker.export_expr_map.keys() { check_no_delta_bit(eid, DELTA_ID_BIT, "base expr export ID")?; }

        let nat_pin = checker.nm_nat.is_some_and(|n| verified_base_decl_ids.contains(&n)) && checker.is_pinned_lean435_nat();
        let string_pin = checker.nm_string.is_some_and(|s| verified_base_decl_ids.contains(&s)) && checker.is_pinned_lean435_string();
        let mut op_pins = [false; 8];
        if nat_pin {
            for op in NatBuiltinOp::ALL {
                let in_verified = base_dag.names().lookup_dotted(op.decl_name()).is_some_and(|id| verified_base_decl_ids.contains(&id));
                op_pins[op as usize] = in_verified && checker.is_pinned_lean435_nat_op(op);
            }
        }
        (
            checker.levels.freeze(), checker.exprs.freeze(), checker.export_level_map, checker.export_expr_map,
            checker.checked_type_cache, checker.inferred_type_cache, checker.closed_whnf_cache,
            nat_pin, string_pin, op_pins, checker.steps,
        )
    };

    let closure_blake3 = compute_base_closure_blake3(&base_dag, &base_decl_names).map_err(|e| NoStdKernelError::new(e.code, e.message))?;
    let axioms_used = ordered_permitted_axioms(&axioms_set);
    let base_permitted_axiom_mask = axioms_used.iter().fold(0u8, |m, a| m | permitted_axiom_bit(a).unwrap_or(0));
    let sorted_base_decl_ids: Vec<u32> = verified_base_decl_ids.iter().copied().collect();
    let base_axiom_masks = compute_base_axiom_masks(&base_dag, &verified_base_decl_ids)?;

    Ok(BaseEnvCheckpoint {
        closure_blake3, base_decl_names, verified_base_decl_ids, sorted_base_decl_ids,
        base_permitted_axiom_mask, base_axiom_masks, extra_base_names, base_dag,
        levels, exprs, export_level_map, export_expr_map,
        checked_type_cache, inferred_type_cache, closed_whnf_cache,
        nat_pin_ok, string_pin_ok, nat_op_pin_ok, axioms_used,
        checked_theorems, checked_defs, steps_used,
    })
}

fn permitted_axiom_bit(name: &str) -> Option<u8> {
    match name {
        "propext" => Some(AXIOM_BIT_PROPEXT),
        "Classical.choice" => Some(AXIOM_BIT_CLASSICAL_CHOICE),
        "Quot.sound" => Some(AXIOM_BIT_QUOT_SOUND),
        _ => None,
    }
}

fn base_decl_direct_deps(dag: &ExportDag, decl: &ExportDecl) -> Result<BTreeSet<u32>, NoStdKernelError> {
    let (mut deps, mut seen) = (BTreeSet::new(), BTreeSet::new());
    let mut stack = vec![decl.type_expr];
    if let Some(v) = decl.value_expr { stack.push(v); }
    while let Some(id) = stack.pop() {
        if !seen.insert(id) { continue; }
        match dag.get_expr(id) {
            Some(ExportExpr::Const { name, us: _ }) => { deps.insert(*name); }
            Some(ExportExpr::App { fn_expr, arg_expr }) => { stack.push(*fn_expr); stack.push(*arg_expr); }
            Some(ExportExpr::Lam { binder_name: _, binder_info: _, ty, body }
                | ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body }) => { stack.push(*ty); stack.push(*body); }
            Some(ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ }) => { stack.push(*ty); stack.push(*val); stack.push(*body); }
            Some(ExportExpr::Proj { type_name: _, idx: _, struct_expr }) => stack.push(*struct_expr),
            Some(ExportExpr::MData { inner }) => stack.push(*inner),
            Some(ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_)) => {}
            None => return kfail(E_KERNEL_UNKNOWN_CONST, format!("dangling base expression id 0x{id:x}")),
        }
    }
    Ok(deps)
}

fn compute_base_axiom_masks(dag: &ExportDag, verified: &BTreeSet<u32>) -> Result<BTreeMap<u32, u8>, NoStdKernelError> {
    let (mut masks, mut deps_cache): (BTreeMap<u32, u8>, BTreeMap<u32, Vec<u32>>) = (BTreeMap::new(), BTreeMap::new());
    for &root in verified {
        if masks.contains_key(&root) { continue; }
        let (mut stack, mut on_stack) = (vec![(root, 0usize)], BTreeSet::new());
        on_stack.insert(root);
        while let Some(&(d, idx)) = stack.last() {
            if let alloc::collections::btree_map::Entry::Vacant(slot) = deps_cache.entry(d) {
                let decl = dag.get_decl(d).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "verified base declaration missing"))?;
                slot.insert(base_decl_direct_deps(dag, decl)?.into_iter().filter(|dep| *dep != d && verified.contains(dep)).collect());
            }
            match deps_cache.get(&d).and_then(|deps| deps.get(idx)).copied() {
                Some(dep) => {
                    if let Some(top) = stack.last_mut() { top.1 = idx.saturating_add(1); }
                    if !masks.contains_key(&dep) && !on_stack.contains(&dep) {
                        on_stack.insert(dep);
                        stack.push((dep, 0));
                    }
                }
                None => {
                    stack.pop();
                    on_stack.remove(&d);
                    let decl = dag.get_decl(d).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "verified base declaration missing"))?;
                    let mut mask = 0u8;
                    if decl.kind == ExportDeclKind::Axiom {
                        let name = dag.names().display(d);
                        mask |= permitted_axiom_bit(&name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_FORBIDDEN_AXIOM, format!("base declares non-permitted axiom `{name}`")))?;
                    }
                    let mut complete = true;
                    for dep in deps_cache.get(&d).map(Vec::as_slice).unwrap_or(&[]) {
                        match masks.get(dep) { Some(m) => mask |= *m, None => complete = false }
                    }
                    if complete || stack.is_empty() { masks.insert(d, mask); }
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for &d in verified {
            let mut mask = masks.get(&d).copied().unwrap_or(0);
            for dep in deps_cache.get(&d).map(Vec::as_slice).unwrap_or(&[]) { mask |= masks.get(dep).copied().unwrap_or(0); }
            if masks.get(&d) != Some(&mask) { masks.insert(d, mask); changed = true; }
        }
        if !changed { break; }
    }
    Ok(masks)
}

mod code_binding;
mod delta_verify;
pub use code_binding::{
    DeltaCodeBinding, DELTA_MEANING_CLOSURE_DOMAIN, E_DELTA_CODE_BINDING_MISMATCH,
    E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH,
};
pub use delta_verify::{
    derive_delta_meaning_closure_blake3, verify_binary_delta_export,
    verify_binary_delta_export_with_code_binding, verify_binary_delta_export_with_mode,
    verify_binary_delta_export_with_observer, verify_delta_against_base_checkpoint,
};

impl crate::ports::NoStdLeanKernel {
    pub fn checkpoint_base_env(&self, base_ndjson: &[u8], roots: BaseCheckpointRoots<'_>, max_export_bytes: usize, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
        checkpoint_base_env_with_mode(base_ndjson, roots, max_export_bytes, limits, self.eval_mode())
    }
    pub fn checkpoint_base_dag(&self, base_dag: ExportDag, roots: BaseCheckpointRoots<'_>, limits: &KernelCheckLimits) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
        checkpoint_base_dag_with_mode(base_dag, roots, limits, self.eval_mode())
    }
    pub fn verify_binary_delta_export(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_mode(base_checkpoint, delta_bytes, policy, self.eval_mode())
    }
    pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, observer: &mut O) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_observer(base_checkpoint, delta_bytes, policy, self.eval_mode(), observer)
    }
    pub fn verify_binary_delta_export_with_code_binding(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, binding: &DeltaCodeBinding, exact_code: &[u8]) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_code_binding(base_checkpoint, delta_bytes, policy, self.eval_mode(), binding, exact_code)
    }
    pub fn verify_delta_against_base_checkpoint(&self, base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export_with_mode(base_checkpoint, delta_bytes, policy, self.eval_mode())
    }
}

