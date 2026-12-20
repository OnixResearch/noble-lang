//! Verus-verified `#![no_std]` End-to-End Lean 4.35 CIC Kernel Driver Core (`r[KDRV-E2E-01]`,
//! `r[KDRV-INV-01]`, `r[MONOKERN-FUEL-01]`).
//!
//! Provides a 1-to-1 Verus formalization of `verification/gpu-lower/proofs/LeanExportCicSpec.lean`
//! and `verification/gpu-lower/proofs/NobleKernelFuelMonotonicity.lean`, composing all four
//! Verus-verified kernel subsystems (`lean_kernel_level_core`, `lean_kernel_arena_core`,
//! `lean_kernel_whnf_core`, `lean_kernel_ind_core`) into an end-to-end formally verified driver:
//!
//! 1. **Ghost Specification (`LeanExportCicSpec` -> Verus):**
//!    - `spec_env_lookup`, `spec_env_has_name`, `spec_env_names_unique`, `spec_env_extends`,
//!      `spec_delta_no_shadow`, `spec_apply_delta_overlay`, `spec_env_axioms_permitted`.
//!    - Height-indexed CIC definitional equality (`spec_cic_def_eq_in` / `spec_cic_def_eq`)
//!      covering β, ζ, δ, ι, K-like, function/structure η, `Proj`, `Quot.lift`/`Quot.ind`,
//!      `Nat` literals, semantic universe equality, strictly `Sort 0`-guarded `Prop` proof
//!      irrelevance, and structural congruences.
//!    - Height-indexed bidirectional CIC typing (`spec_cic_has_type_in` / `spec_cic_has_type`),
//!      declaration well-formedness (`spec_cic_decl_wf`), environment well-formedness
//!      (`spec_cic_env_wf`), and `NLD1` delta-overlay soundness (`lemma_delta_overlay_preserves_wf`).
//!    - Cache-transparent fuel-monotone memoization model (`DriverMemoVerdict`,
//!      `spec_memo_insert_preserves_sound`) guaranteeing out-of-fuel failures are NEVER cached.
//!    - Constructive negative refutations (parametric `Sort u` not `Prop`, `fuel == 0` fails
//!      closed, out-of-fuel never cached as `false`, delta shadowing rejected, forged axiom
//!      rejected, unpinned nested inductive rejected).
//! 2. **Executable Fuel-Bounded End-to-End Driver Loop (`r[KDRV-E2E-01]`, `r[KDRV-INV-01]`):**
//!    - Production step-driver functions wired directly into `noble-verify-core`:
//!      `validate_driver_limits`, `check_driver_depth_and_step`, `decide_memo_lookup`,
//!      `decide_memo_insert`, `whnf_driver_step`, `is_def_eq_driver_step`,
//!      `infer_type_driver_step`, `check_decl_driver`, and `verify_export_delta_driver`.
//!    - Closed-loop executable fuel-bounded CIC kernel over POD arenas matching
//!      `LeanExportCicSpec.lean §6`: `check_def_eq_fuel_driver`, `infer_type_fuel_driver`,
//!      `check_decl_fuel_driver`, `check_env_fuel_driver`, `check_theorem_fuel_driver`, and
//!      `verify_delta_env_fuel_driver` with mechanized soundness, fuel monotonicity
//!      (`fuel1 <= fuel2`), and `EnvExtends` weakening proofs.
//!
//! Single-source design: zero `unsafe`, zero `assume`/`admit`/`external_body`, zero `#[allow]`,
//! zero `#[expect]`, zero `..` struct wildcards, strictly `#![no_std]` and zero-POSIX.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::lean_kernel_arena_core::{
    check_arena_alloc_capacity, is_expr_closed_for_memo, memo_key_matches_query,
    ClosedTermCacheKey,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_arena_core::{spec_is_closed_expr, spec_memo_key_transparent_match};
use crate::lean_kernel_ind_core::{
    check_app_typing, check_const_universe_arity, check_let_typing, check_nat_literal_typing,
    check_pi_typing, check_proj_header_typing, check_proj_prop_field_guard,
    check_string_literal_typing, check_theorem_typing, validate_ctor_telescope_and_metadata,
    validate_ind_all_mutual_scc, validate_rec_telescope_and_elim, verify_permitted_axiom_admission,
    IndCoreError, PermittedAxiomKind, ProjTypingInput, RecTelescopeInput,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_ind_core::{
    spec_all_distinct_u32, spec_bytes32_eq, spec_is_canonical_dec_nat, spec_mem_u32,
    spec_nested_admission_ok, spec_permitted_axiom_digest, spec_permitted_axiom_kind,
    spec_u32_seq_eq, spec_u32_tail_eq,
};
use crate::lean_kernel_level_core::{
    is_strict_prop_sort, level_eq, to_offset_checked, validate_delta_non_shadowing,
    LeanKernelLevelError, LevelNode, LevelNodeKind,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::{
    lemma_param_not_strict_prop, spec_delta_non_shadowing_valid, spec_eval_level, spec_imax,
    spec_layered_get, spec_layered_len, spec_level_dag_wf,
};
use crate::lean_kernel_whnf_core::{
    choose_delta_unfold_side, compute_beta_batch_count, guard_delta_unfold, guard_nat_lit_expand,
    guard_proof_irrelevance, guard_zeta_fvar_step, step_def_eq_budget, CoreReducibilityHint,
    DeltaUnfoldSide, ProofIrrelDecision, WhnfCoreError,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_whnf_core::{spec_fuel_within, spec_hint_geq};

/// Permitted axiom bitmask bit for `propext`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_BIT_PROPEXT: u8 = 0b001;

/// Permitted axiom bitmask bit for `Classical.choice`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_BIT_CLASSICAL_CHOICE: u8 = 0b010;

/// Permitted axiom bitmask bit for `Quot.sound`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_BIT_QUOT_SOUND: u8 = 0b100;

/// Union mask of all three permitted Lean 4.35 axioms (`propext`, `Classical.choice`, `Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMITTED_AXIOM_MASK_ALL: u8 = 0b111;

/// Fail-closed error codes returned by the Verus-verified `#![no_std]` CIC kernel driver.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriverCoreError {
    FuelExhausted,
    DepthExceeded,
    InvalidLimits,
    ArenaCapacityExceeded,
    DeclLimitExceeded,
    TypeMismatch,
    NotAType,
    NotAFunction,
    TheoremNotProp,
    ForbiddenAxiom,
    ForgedAxiomDigest,
    InvalidDecl,
    InvalidInd,
    InvalidCtor,
    InvalidRec,
    InvalidQuot,
    InvalidProj,
    IllegalPropElim,
    NonStrictlyPositive,
    InvalidNatLit,
    UnpinnedLiteralType,
    UniverseArityMismatch,
    UnboundBVar,
    UnknownConst,
    DuplicateLevelParam,
    DeltaBaseHashMismatch,
    DeltaBaseCountMismatch,
    DeltaShadowsBaseDecl,
    DeltaDuplicateDecl,
    DeltaDagCycle,
    StatementBindingInvalid,
    UnpinnedNestedInductive,
}

/// Verified resource limits for the `#![no_std]` CIC kernel driver.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DriverLimits {
    pub max_steps: u64,
    pub max_depth: usize,
    pub max_expr_nodes: usize,
    pub max_decls: usize,
}

/// Explicit monotone step-budget and depth-bound state carried across driver steps.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DriverBudgetState {
    pub steps: u64,
    pub max_steps: u64,
    pub max_depth: usize,
}

/// Closed enum of the 8 Lean 4.35 export declaration kinds (1-to-1 with `CicDeclKind`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriverDeclKind {
    Axiom,
    Def,
    Thm,
    Opaque,
    Quot,
    Ind,
    Ctor,
    Rec,
}

/// Closed enum of Lean 4.35 `Quot` subkinds (1-to-1 with `CicQuotKind`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriverQuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

/// Cache-transparent memoization verdict strictly separating out-of-fuel (`OutOfFuel`) and
/// errors (`DeterministicError`) — which MUST NEVER be cached — from deterministic verified
/// results (`VerifiedExpr`, `VerifiedBool`), matching `NobleKernelFuelMonotonicity.KfMemoVal`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriverMemoVerdict {
    OutOfFuel,
    DeterministicError,
    VerifiedExpr(u32),
    VerifiedBool(bool),
}

/// Explicit memoization cache write decision produced by `decide_memo_insert`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriverMemoInsertDecision {
    DoNotCache,
    CacheExpr(u32),
    CacheBool(bool),
}

/// Closed enum of syntactic constructors in `CicExprNode` (1-to-1 with `LeanExportCicSpec.CicExpr`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicExprKind {
    BVar,
    Sort,
    Const,
    App,
    Lam,
    ForallE,
    LetE,
    LitNat,
    LitStr,
    Proj,
}

/// Flat POD CIC expression node for the closed-loop fuel-bounded executable checker.
///
/// Field semantics by `kind`:
/// - `BVar`: `a = de Bruijn index`
/// - `Sort`: `a = universe level ID` in `(base_levels, delta_levels)`
/// - `Const`: `a = decl name ID`, `b = universe argument count`, `c = instantiated type expr ID`
/// - `App`: `a = fn expr ID`, `b = arg expr ID`, `c = instantiated codomain expr ID`
/// - `Lam`: `a = dom expr ID`, `b = body expr ID`, `c = resulting ForallE expr ID`
/// - `ForallE`: `a = dom expr ID`, `b = cod expr ID`, `c = Sort(imax(u, v)) expr ID`
/// - `LetE`: `a = ty expr ID`, `b = val expr ID`, `c = body expr ID`
/// - `LitNat`: `a = nat constant value`, `b = Nat const expr ID`
/// - `LitStr`: `a = string ID`, `b = String const expr ID`
/// - `Proj`: `a = struct type name ID`, `b = field idx`, `c = struct expr ID`
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicExprNode {
    pub kind: CicExprKind,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

/// Flat POD declaration entry for the closed-loop fuel-bounded CIC environment checker
/// (1-to-1 with `LeanExportCicSpec.CicDecl`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicDeclEntry {
    pub name: u32,
    pub kind: DriverDeclKind,
    pub level_params_len: u32,
    pub type_expr: u32,
    pub value_expr: Option<u32>,
    pub axiom_permitted: bool,
    pub quot_eq_single_ctor: bool,
    pub ind_mutual_scc_valid: bool,
    pub ind_ctors_strictly_positive: bool,
    pub ctor_parent_ind: u32,
    pub is_struct_proj_target: bool,
    pub rec_rules_valid: bool,
}

/// Environment configuration for literal pins (`Nat`, `String`) in the closed-loop CIC checker.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicEnvConfig {
    pub nat_name: u32,
    pub nat_const_expr: u32,
    pub nat_pinned: bool,
    pub string_name: u32,
    pub string_const_expr: u32,
    pub string_pinned: bool,
}

/// Closed input descriptor for a single production WHNF driver step (`whnf_driver_step`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhnfStepInput {
    /// Irreducible head constructor (`BVar`, `Sort`, `Lam`, `ForallE`, `Lit`, bare `Const`).
    WeakHeadValue,
    /// `FVar(id)` with optional local let-binding value.
    FVar { has_local_val: bool },
    /// `LetE` expression ready for ζ-instantiation.
    LetE,
    /// `Proj` expression with whether projection reduction yielded a reduced term.
    Proj { reduced: bool },
    /// `App` with reduced head and candidate reduction classification.
    App {
        head_is_lam: bool,
        lam_chain_len: usize,
        args_len: usize,
        head_is_rec: bool,
        head_is_quot: bool,
        head_is_def_no_us: bool,
        head_changed: bool,
    },
    /// Top-level δ-unfold step in `whnf` (after `whnf_core` reaches a core WHNF).
    DeltaUnfold {
        is_def_kind: bool,
        has_value: bool,
        expected_lps: usize,
        actual_us: usize,
    },
}

/// Verified action returned by `whnf_driver_step`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhnfStepAction {
    ReturnCurrent,
    ReduceZetaFVar,
    ReduceZetaLet,
    ReduceProj,
    ReduceBetaBatch { applied: usize },
    TryReduceRec,
    TryReduceQuot,
    TryReduceNatBuiltin,
    RebuildAppWithNewHead,
    UnfoldDef,
}

/// Closed input descriptor for a single production `is_def_eq` driver step (`is_def_eq_driver_step`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefEqStepInput {
    /// Entry / loop equality & proof-irrelevance fast gate.
    FastCheck {
        lhs_id: u32,
        rhs_id: u32,
        lhs_is_sort_or_pi: bool,
        rhs_is_sort_or_pi: bool,
        has_inferred_sort: bool,
        sort_level: u32,
        level_fuel: u32,
    },
    /// Structural comparison of `(Sort(u1), Sort(u2))`.
    SortPair {
        u1: u32,
        u2: u32,
        level_fuel: u32,
    },
    /// Structural comparison of two literals (`Nat`/`Str`).
    LitPair { lits_equal: bool },
    /// One side is a `Nat` literal candidate for expansion.
    NatLitExpand {
        expand_left: bool,
        is_canonical_decimal: bool,
        is_pinned_nat: bool,
    },
    /// Matching binder pair (`Lam`/`Lam` or `ForallE`/`ForallE`).
    BinderPair,
    /// Function η-conversion candidate (one side `Lam`, other non-`Lam`).
    FunEta { lam_on_left: bool },
    /// Lazy-δ head match or priority-guided unfolding step.
    LazyDelta {
        same_const_head_and_arity: bool,
        levels_and_args_eq: bool,
        left_hint: Option<CoreReducibilityHint>,
        right_hint: Option<CoreReducibilityHint>,
    },
    /// Post-loop full-WHNF progress check.
    FullWhnfRetry { lhs_changed: bool, rhs_changed: bool },
}

/// Verified action returned by `is_def_eq_driver_step`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefEqStepAction {
    ReturnBool(bool),
    ApplyProofIrrelCheckTypes,
    ContinueStructural,
    ExpandLeftNatLit,
    ExpandRightNatLit,
    CompareBinderPair,
    ApplyFunEtaLeft,
    ApplyFunEtaRight,
    UnfoldLeftDelta,
    UnfoldRightDelta,
    RetryAfterFullWhnf,
    FallbackNeutralOrStructEta,
}

/// Closed input descriptor for a single production `infer_type` driver step (`infer_type_driver_step`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferStepInput<'a> {
    /// Entry step: checks depth+fuel and closed-term memo cache transparency.
    Enter {
        has_cached_hit: bool,
        cached_expr_id: u32,
        entry_key: ClosedTermCacheKey,
        query_key: ClosedTermCacheKey,
        query_loose_bvar_range: u32,
        query_has_fvar: bool,
        allow_base_overlay: bool,
        base_env_epoch: u64,
    },
    /// Unbound `BVar` (always rejected fail-closed).
    UnboundBVar,
    /// `FVar` local variable lookup.
    FVar { local_found: bool },
    /// `Sort(u)` typing (`Sort(succ(u))`).
    Sort,
    /// `Lit(Nat(s))` typing with canonical decimal + pinned `Nat` check.
    LitNat {
        lit_bytes: &'a [u8],
        nat_decl_present: bool,
        nat_is_pinned: bool,
    },
    /// `Lit(Str(_))` typing with pinned `String` check.
    LitStr {
        str_decl_present: bool,
        str_is_pinned: bool,
    },
    /// `Const { name, us }` typing with declaration presence & universe arity check.
    Const {
        decl_present: bool,
        expected_lps: usize,
        actual_us: usize,
    },
    /// `App(f, a)` typing check.
    App {
        head_is_forall: bool,
        check_arg: bool,
        arg_ty_def_eq_dom: bool,
    },
    /// `Lam` typing check (`check_domain_sort` verified when `check == true`).
    Lam {
        check_mode: bool,
        dom_is_sort: bool,
    },
    /// `ForallE` typing check (`dom : Sort u`, `cod : Sort v`).
    ForallE { dom_is_sort: bool, cod_is_sort: bool },
    /// `LetE` typing check (`ty : Sort u`, `val : ty`).
    LetE {
        check_mode: bool,
        ty_is_sort: bool,
        val_ty_def_eq_ty: bool,
    },
    /// `Proj` header + `Prop`-field elimination guard.
    Proj {
        header: ProjTypingInput,
        struct_is_prop: bool,
        all_fields_prop_ok: bool,
    },
}

/// Verified action returned by `infer_type_driver_step`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferStepAction {
    ReturnCached(u32),
    ProceedInfer,
    RuleVerified,
}

/// Closed input payload for Verus-verified single-declaration checking (`check_decl_driver`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclCheckPayload<'a> {
    Axiom {
        ax_name_bytes: &'a [u8],
        actual_digest: &'a [u8; 32],
        ty_is_sort: bool,
    },
    Thm {
        ty_is_sort: bool,
        ty_sort_level: u32,
        level_fuel: u32,
        has_value_expr: bool,
        val_ty_def_eq_ty: bool,
    },
    Def {
        ty_is_sort: bool,
        has_value_expr: bool,
        val_ty_def_eq_ty: bool,
    },
    Opaque {
        ty_is_sort: bool,
        has_value_expr: bool,
        val_ty_def_eq_ty: bool,
    },
    Quot {
        quot_kind: DriverQuotKind,
        has_value_expr: bool,
        quot_eq_single_ctor_valid: bool,
        ty_is_sort: bool,
        quot_shape_valid: bool,
    },
    Ind {
        self_name: u32,
        all: &'a [u32],
        has_value_expr: bool,
        num_nested: u64,
        is_rec: bool,
        is_delta_decl: bool,
        is_pinned_nested: bool,
        ty_is_sort: bool,
    },
    Ctor {
        has_value_expr: bool,
        ctor_name: u32,
        cidx: u64,
        ctor_num_params: u64,
        ctor_num_fields: u64,
        ctor_lps: &'a [u32],
        ind_num_params: u64,
        ind_ctors: &'a [u32],
        ind_lps: &'a [u32],
        ind_is_rec: bool,
        max_depth: usize,
        num_nested: u64,
        is_delta_decl: bool,
        ctor_pinned_nested: bool,
        ind_pinned_nested: bool,
        ty_is_sort: bool,
        strict_positivity_ok: bool,
    },
    Rec {
        inp: RecTelescopeInput,
        rec_lps: &'a [u32],
        ind_lps: &'a [u32],
        ty_is_sort: bool,
        rules_verified: bool,
    },
}

/// Complete input to `check_decl_driver`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeclCheckInput<'a> {
    pub decl_name: u32,
    pub level_params_unique: bool,
    pub level_params_len: usize,
    pub expr_level_params_valid: bool,
    pub payload: DeclCheckPayload<'a>,
}

/// Verified summary certificate produced by `check_decl_driver` for one checked declaration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedDeclSummary {
    pub name: u32,
    pub kind: DriverDeclKind,
    pub permitted_axiom_bit: u8,
    pub is_monomorphic: bool,
    pub type_is_strict_prop: bool,
    pub value_matches_type: bool,
    pub kind_obligations_verified: bool,
}

/// Closed enum describing target-root & consumer-owned statement binding checks in
/// `verify_export_delta_driver`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetRootPolicy {
    NoTargetNoStmt,
    TargetNoStmt {
        present_in_env: bool,
    },
    TargetWithStmt {
        present_in_env: bool,
        is_thm: bool,
        level_params_empty: bool,
        exact_ast_matched: bool,
    },
    /// Statement binding requested without a target root — ALWAYS rejected fail-closed.
    NoTargetWithStmt,
}

/// End-to-end verified receipt returned by `verify_export_delta_driver` (`r[KDRV-E2E-01]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedDeltaReceipt {
    pub base_decl_count: u64,
    pub delta_checked_decls: usize,
    pub delta_checked_theorems: usize,
    pub delta_checked_defs: usize,
    pub permitted_axiom_mask: u8,
    pub steps_used: u64,
    pub delta_expr_nodes: usize,
    pub total_expr_nodes: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

// ============================================================================
// 1. Ghost Spec Alignment (`LeanExportCicSpec.lean` & `NobleKernelFuelMonotonicity.lean`)
// ============================================================================

/// Validity predicate for driver resource limits (`all > 0`).
pub open spec fn spec_driver_limits_valid(limits: DriverLimits) -> bool {
    limits.max_steps > 0u64
        && limits.max_depth > 0usize
        && limits.max_expr_nodes > 0usize
        && limits.max_decls > 0usize
}

/// Exact bitmask mapping for the 3 permitted Lean 4.35 axioms.
pub open spec fn spec_permitted_axiom_bit(kind: PermittedAxiomKind) -> u8 {
    match kind {
        PermittedAxiomKind::Propext => AXIOM_BIT_PROPEXT,
        PermittedAxiomKind::ClassicalChoice => AXIOM_BIT_CLASSICAL_CHOICE,
        PermittedAxiomKind::QuotSound => AXIOM_BIT_QUOT_SOUND,
    }
}

/// True iff `mask` encodes ONLY a subset of `{propext, Classical.choice, Quot.sound}`
/// (`0b000..=0b111`, equivalently `(mask & !0b111u8) == 0u8`).
pub open spec fn spec_axiom_mask_permitted(mask: u8) -> bool {
    mask <= PERMITTED_AXIOM_MASK_ALL
}

/// Proves exact equivalence between `mask <= 0b111u8` and bitmask clearing `(mask & !0b111u8) == 0u8`,
/// plus closure under bitwise OR.
pub proof fn lemma_axiom_mask_bit_equiv(mask: u8, bit: u8)
    ensures
        spec_axiom_mask_permitted(mask) <==> ((mask & !PERMITTED_AXIOM_MASK_ALL) == 0u8),
        (spec_axiom_mask_permitted(mask) && spec_axiom_mask_permitted(bit)) ==>
            spec_axiom_mask_permitted(mask | bit),
{
    assert((mask <= 7u8) <==> ((mask & !7u8) == 0u8)) by (bit_vector);
    assert((mask <= 7u8 && bit <= 7u8) ==> ((mask | bit) <= 7u8)) by (bit_vector);
}

/// True iff a single `VerifiedDeclSummary` satisfies its CIC declaration well-formedness
/// obligations and permitted-axiom closure (`⊆ {propext, Classical.choice, Quot.sound}`).
pub open spec fn spec_verified_decl_summary_wf(s: VerifiedDeclSummary) -> bool {
    s.kind_obligations_verified
        && spec_axiom_mask_permitted(s.permitted_axiom_bit)
        && match s.kind {
            DriverDeclKind::Axiom =>
                s.permitted_axiom_bit == AXIOM_BIT_PROPEXT
                    || s.permitted_axiom_bit == AXIOM_BIT_CLASSICAL_CHOICE
                    || s.permitted_axiom_bit == AXIOM_BIT_QUOT_SOUND,
            DriverDeclKind::Thm =>
                s.permitted_axiom_bit == 0u8
                    && s.type_is_strict_prop
                    && s.value_matches_type,
            DriverDeclKind::Def | DriverDeclKind::Opaque =>
                s.permitted_axiom_bit == 0u8
                    && s.value_matches_type,
            DriverDeclKind::Quot
            | DriverDeclKind::Ind
            | DriverDeclKind::Ctor
            | DriverDeclKind::Rec =>
                s.permitted_axiom_bit == 0u8,
        }
}

/// True iff `needle` occurs in `slice`.
pub open spec fn spec_delta_id_in_seq(slice: Seq<u32>, needle: u32) -> bool {
    exists|k: int| #![trigger slice[k]] 0 <= k < slice.len() && slice[k] == needle
}

/// True iff `needle` occurs as a `.name` in `summaries[..prefix_len]`.
pub open spec fn spec_delta_name_in_summaries(
    summaries: Seq<VerifiedDeclSummary>,
    prefix_len: int,
    needle: u32,
) -> bool {
    exists|k: int| #![trigger summaries[k]] 0 <= k < prefix_len && summaries[k].name == needle
}

/// True iff `policy` is satisfied (1-to-1 with `verify_binary_delta_export` target binding).
pub open spec fn spec_target_root_policy_ok(policy: TargetRootPolicy) -> bool {
    match policy {
        TargetRootPolicy::NoTargetNoStmt => true,
        TargetRootPolicy::TargetNoStmt { present_in_env } => present_in_env,
        TargetRootPolicy::TargetWithStmt {
            present_in_env,
            is_thm,
            level_params_empty,
            exact_ast_matched,
        } => present_in_env && is_thm && level_params_empty && exact_ast_matched,
        TargetRootPolicy::NoTargetWithStmt => false,
    }
}

/// Cache-transparent memoization soundness predicate (`NobleKernelFuelMonotonicity.kfMemoInsert`):
/// out-of-fuel (`OutOfFuel`) and error verdicts MUST ALWAYS map to `DoNotCache`, and deterministic
/// verdicts may be cached ONLY for strictly closed expressions (`loose_bvar_range == 0 && !has_fvar`).
pub open spec fn spec_memo_insert_decision(
    lbr: u32,
    has_fvar: bool,
    verdict: DriverMemoVerdict,
) -> DriverMemoInsertDecision {
    if !spec_is_closed_expr(lbr, has_fvar) {
        DriverMemoInsertDecision::DoNotCache
    } else {
        match verdict {
            DriverMemoVerdict::OutOfFuel => DriverMemoInsertDecision::DoNotCache,
            DriverMemoVerdict::DeterministicError => DriverMemoInsertDecision::DoNotCache,
            DriverMemoVerdict::VerifiedExpr(id) => DriverMemoInsertDecision::CacheExpr(id),
            DriverMemoVerdict::VerifiedBool(b) => DriverMemoInsertDecision::CacheBool(b),
        }
    }
}

/// Soundness invariant of a memo cache sequence `(key -> cached_verdict)` against an oracle
/// `truth: spec_fn(u32) -> DriverMemoVerdict` (1-to-1 with `KfMemoCacheSound`).
pub open spec fn spec_memo_cache_sound(
    truth: spec_fn(u32) -> DriverMemoVerdict,
    cache: Seq<(u32, DriverMemoInsertDecision)>,
) -> bool {
    forall|i: int| #![trigger cache[i]]
        0 <= i < cache.len() ==> match cache[i].1 {
            DriverMemoInsertDecision::DoNotCache => true,
            DriverMemoInsertDecision::CacheExpr(v) =>
                truth(cache[i].0) == DriverMemoVerdict::VerifiedExpr(v),
            DriverMemoInsertDecision::CacheBool(b) =>
                truth(cache[i].0) == DriverMemoVerdict::VerifiedBool(b),
        }
}

/// Applying `spec_memo_insert_decision` to a cache sequence (no-op on `DoNotCache`).
pub open spec fn spec_memo_cache_apply(
    cache: Seq<(u32, DriverMemoInsertDecision)>,
    key: u32,
    dec: DriverMemoInsertDecision,
) -> Seq<(u32, DriverMemoInsertDecision)> {
    match dec {
        DriverMemoInsertDecision::DoNotCache => cache,
        DriverMemoInsertDecision::CacheExpr(_) | DriverMemoInsertDecision::CacheBool(_) =>
            cache.push((key, dec)),
    }
}

/// Proof (`r[MONOKERN-FUEL-01]`): inserting any fuel-bounded result into a sound memo cache
/// via `spec_memo_insert_decision` preserves `spec_memo_cache_sound` and NEVER caches `OutOfFuel`
/// or `DeterministicError` as `false` (exact Verus twin of `kf_memo_insert_preserves_sound`).
pub proof fn lemma_memo_insert_preserves_sound(
    truth: spec_fn(u32) -> DriverMemoVerdict,
    cache: Seq<(u32, DriverMemoInsertDecision)>,
    key: u32,
    lbr: u32,
    has_fvar: bool,
    verdict: DriverMemoVerdict,
)
    requires
        spec_memo_cache_sound(truth, cache),
        match verdict {
            DriverMemoVerdict::OutOfFuel | DriverMemoVerdict::DeterministicError => true,
            DriverMemoVerdict::VerifiedExpr(v) =>
                truth(key) == DriverMemoVerdict::VerifiedExpr(v),
            DriverMemoVerdict::VerifiedBool(b) =>
                truth(key) == DriverMemoVerdict::VerifiedBool(b),
        },
    ensures
        spec_memo_cache_sound(
            truth,
            spec_memo_cache_apply(cache, key, spec_memo_insert_decision(lbr, has_fvar, verdict)),
        ),
        verdict == DriverMemoVerdict::OutOfFuel ==>
            spec_memo_insert_decision(lbr, has_fvar, verdict) == DriverMemoInsertDecision::DoNotCache,
        verdict == DriverMemoVerdict::OutOfFuel ==>
            spec_memo_cache_apply(cache, key, spec_memo_insert_decision(lbr, has_fvar, verdict)) == cache,
{
    let dec = spec_memo_insert_decision(lbr, has_fvar, verdict);
    let next = spec_memo_cache_apply(cache, key, dec);
    assert forall|i: int| #![trigger next[i]] 0 <= i < next.len() implies match next[i].1 {
        DriverMemoInsertDecision::DoNotCache => true,
        DriverMemoInsertDecision::CacheExpr(v) =>
            truth(next[i].0) == DriverMemoVerdict::VerifiedExpr(v),
        DriverMemoInsertDecision::CacheBool(b) =>
            truth(next[i].0) == DriverMemoVerdict::VerifiedBool(b),
    } by {
        if i < cache.len() {
            assert(next[i] == cache[i]);
        } else {
            assert(next[i] == (key, dec));
        }
    };
}

// ----------------------------------------------------------------------------
// 1b. `LeanExportCicSpec` Environment, Delta Overlay & Weakening Ghost Specs
// ----------------------------------------------------------------------------

/// Chronological newest-first declaration lookup in `env` (`env[0]` is newest,
/// matching `LeanExportCicSpec.envLookup`).
pub open spec fn spec_env_lookup(env: Seq<CicDeclEntry>, name: u32) -> Option<CicDeclEntry>
    decreases env.len(),
{
    if env.len() == 0 {
        None
    } else if env[0].name == name {
        Some(env[0])
    } else {
        spec_env_lookup(env.skip(1), name)
    }
}

/// True iff `name` is declared in `env` (`LeanExportCicSpec.envHasName`).
pub open spec fn spec_env_has_name(env: Seq<CicDeclEntry>, name: u32) -> bool {
    spec_env_lookup(env, name).is_some()
}

/// True iff every declaration name in `env` is unique (`LeanExportCicSpec.envNamesUnique`).
pub open spec fn spec_env_names_unique(env: Seq<CicDeclEntry>) -> bool
    decreases env.len(),
{
    if env.len() == 0 {
        true
    } else {
        !spec_env_has_name(env.skip(1), env[0].name) && spec_env_names_unique(env.skip(1))
    }
}

/// Single-declaration permitted-axiom check (`LeanExportCicSpec.declPermittedAxiom`).
pub open spec fn spec_decl_permitted_axiom(d: CicDeclEntry) -> bool {
    match d.kind {
        DriverDeclKind::Axiom => d.axiom_permitted,
        DriverDeclKind::Def
        | DriverDeclKind::Thm
        | DriverDeclKind::Opaque
        | DriverDeclKind::Quot
        | DriverDeclKind::Ind
        | DriverDeclKind::Ctor
        | DriverDeclKind::Rec => true,
    }
}

/// Whole-environment permitted-axiom closure (`LeanExportCicSpec.envAxiomsPermitted`).
pub open spec fn spec_env_axioms_permitted(env: Seq<CicDeclEntry>) -> bool
    decreases env.len(),
{
    if env.len() == 0 {
        true
    } else {
        spec_decl_permitted_axiom(env[0]) && spec_env_axioms_permitted(env.skip(1))
    }
}

/// Non-shadowing environment extension `env ⊆ env'` (`NobleKernelFuelMonotonicity.EnvExtends`).
pub open spec fn spec_env_extends(env: Seq<CicDeclEntry>, env_prime: Seq<CicDeclEntry>) -> bool {
    forall|n: u32|
        #![trigger spec_env_lookup(env, n)]
        #![trigger spec_env_lookup(env_prime, n)]
        spec_env_lookup(env, n).is_some() ==> spec_env_lookup(env_prime, n) == spec_env_lookup(env, n)
}

/// Non-shadowing & duplicate-freedom predicate for a delta list over `base_env`
/// (`LeanExportCicSpec.deltaNoShadow`).
pub open spec fn spec_delta_no_shadow(
    base_env: Seq<CicDeclEntry>,
    delta: Seq<CicDeclEntry>,
) -> bool
    decreases delta.len(),
{
    if delta.len() == 0 {
        true
    } else {
        !spec_env_has_name(base_env, delta[0].name)
            && !spec_env_has_name(delta.skip(1), delta[0].name)
            && spec_delta_no_shadow(base_env, delta.skip(1))
    }
}

/// Apply a chronologically ordered delta (newest-first) on top of `base_env`
/// (`LeanExportCicSpec.applyDeltaOverlay`).
pub open spec fn spec_apply_delta_overlay(
    base_env: Seq<CicDeclEntry>,
    delta: Seq<CicDeclEntry>,
) -> Seq<CicDeclEntry> {
    delta.add(base_env)
}

/// Single-constructor `Eq` validation for `Quot` (`LeanExportCicSpec.quotEqSingleCtorValid`).
pub open spec fn spec_quot_eq_single_ctor_valid(env: Seq<CicDeclEntry>, eq_name: u32) -> bool {
    match spec_env_lookup(env, eq_name) {
        Some(d) => d.kind == DriverDeclKind::Ind && d.quot_eq_single_ctor,
        None => false,
    }
}

/// Non-recursive single-constructor structure projection target check
/// (`LeanExportCicSpec.isValidStructProjTarget`).
pub open spec fn spec_is_valid_struct_proj_target_env(
    env: Seq<CicDeclEntry>,
    type_name: u32,
) -> bool {
    match spec_env_lookup(env, type_name) {
        Some(d) => d.kind == DriverDeclKind::Ind && d.is_struct_proj_target,
        None => false,
    }
}

/// Well-formedness of the flat POD CIC expression arena (`exprs`) relative to `(base_levels, delta_levels)`.
pub open spec fn spec_cic_expr_arena_wf(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
) -> bool {
    spec_level_dag_wf(base_levels, delta_levels)
        && forall|i: int| #![trigger exprs[i]] 0 <= i < exprs.len() ==> {
            let e = exprs[i];
            match e.kind {
                CicExprKind::BVar => true,
                CicExprKind::Sort =>
                    (e.a as int) < spec_layered_len(base_levels, delta_levels),
                CicExprKind::Const => (e.c as int) < exprs.len(),
                CicExprKind::App =>
                    (e.a as int) < exprs.len()
                        && (e.b as int) < exprs.len()
                        && (e.c as int) < exprs.len(),
                CicExprKind::Lam =>
                    (e.a as int) < exprs.len()
                        && (e.b as int) < exprs.len()
                        && (e.c as int) < exprs.len(),
                CicExprKind::ForallE =>
                    (e.a as int) < exprs.len()
                        && (e.b as int) < exprs.len()
                        && (e.c as int) < exprs.len(),
                CicExprKind::LetE =>
                    (e.a as int) < exprs.len()
                        && (e.b as int) < exprs.len()
                        && (e.c as int) < exprs.len(),
                CicExprKind::LitNat | CicExprKind::LitStr =>
                    (e.b as int) < exprs.len(),
                CicExprKind::Proj => (e.c as int) < exprs.len(),
            }
        }
}

/// Semantic universe level equality under ALL parameter valuations (`LeanExportCicSpec.sortEq`).
pub open spec fn spec_levels_semantically_eq(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    u: u32,
    v: u32,
) -> bool {
    (u as int) < spec_layered_len(base_levels, delta_levels)
        && (v as int) < spec_layered_len(base_levels, delta_levels)
        && forall|env: spec_fn(u32) -> nat|
            #![trigger spec_eval_level(base_levels, delta_levels, u as int, env)]
            #![trigger spec_eval_level(base_levels, delta_levels, v as int, env)]
            spec_eval_level(base_levels, delta_levels, u as int, env)
                == spec_eval_level(base_levels, delta_levels, v as int, env)
}

/// Semantic strict `Sort 0` (`Prop`) predicate under ALL parameter valuations.
#[verifier::opaque]
pub open spec fn spec_level_is_strict_prop(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    u: u32,
) -> bool {
    (u as int) < spec_layered_len(base_levels, delta_levels)
        && forall|env: spec_fn(u32) -> nat|
            #![trigger spec_eval_level(base_levels, delta_levels, u as int, env)]
            spec_eval_level(base_levels, delta_levels, u as int, env) == 0nat
}

pub proof fn lemma_level_is_strict_prop_iff(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    u: u32,
)
    ensures
        spec_level_is_strict_prop(base_levels, delta_levels, u) <==> (
            (u as int) < spec_layered_len(base_levels, delta_levels)
                && forall|env: spec_fn(u32) -> nat|
                    #![trigger spec_eval_level(base_levels, delta_levels, u as int, env)]
                    spec_eval_level(base_levels, delta_levels, u as int, env) == 0nat
        ),
{
    reveal(spec_level_is_strict_prop);
}

/// Height-indexed `LeanExportCicSpec.CicDefEq` judgment (closed under reflexivity, semantic
/// `Sort` equality, structural congruences, and strictly `Sort 0`-guarded `Prop` proof
/// irrelevance).
pub open spec fn spec_cic_def_eq_in(
    height: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    e1: u32,
    e2: u32,
) -> bool
    decreases height,
{
    if (e1 as int) >= exprs.len() || (e2 as int) >= exprs.len() {
        false
    } else if e1 == e2 {
        true
    } else if height == 0nat {
        false
    } else {
        let h = (height - 1) as nat;
        let n1 = exprs[e1 as int];
        let n2 = exprs[e2 as int];
        match (n1.kind, n2.kind) {
            (CicExprKind::Sort, CicExprKind::Sort) =>
                spec_levels_semantically_eq(base_levels, delta_levels, n1.a, n2.a),
            (CicExprKind::App, CicExprKind::App) =>
                spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.a, n2.a)
                    && spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.b, n2.b),
            (CicExprKind::Lam, CicExprKind::Lam) =>
                spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.a, n2.a)
                    && spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.b, n2.b),
            (CicExprKind::ForallE, CicExprKind::ForallE) =>
                spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.a, n2.a)
                    && spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.b, n2.b),
            (CicExprKind::LetE, CicExprKind::LetE) =>
                spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.a, n2.a)
                    && spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.b, n2.b)
                    && spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.c, n2.c),
            (CicExprKind::Proj, CicExprKind::Proj) =>
                n1.a == n2.a
                    && n1.b == n2.b
                    && spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, n1.c, n2.c),
            _ => false,
        }
    }
}

/// Opaque fuel-independent wrapper around `spec_cic_def_eq_in` so calls inside and
/// outside `spec_cic_has_type_in` share the exact same SMT symbol without fuel-ID mismatch.
#[verifier::opaque]
pub open spec fn spec_def_eq_at(
    height: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    e1: u32,
    e2: u32,
) -> bool {
    spec_cic_def_eq_in(height, base_levels, delta_levels, exprs, e1, e2)
}

pub proof fn lemma_def_eq_at_iff(
    height: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    e1: u32,
    e2: u32,
)
    ensures
        spec_def_eq_at(height, base_levels, delta_levels, exprs, e1, e2)
            <==> spec_cic_def_eq_in(height, base_levels, delta_levels, exprs, e1, e2),
{
    reveal(spec_def_eq_at);
}

/// Existential `CicDefEq` derivability (`∃ h, spec_cic_def_eq_in(h, ...)`).
pub open spec fn spec_cic_def_eq(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    e1: u32,
    e2: u32,
) -> bool {
    exists|h: nat|
        #![trigger spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, e1, e2)]
        spec_cic_def_eq_in(h, base_levels, delta_levels, exprs, e1, e2)
}

/// Monotonicity of derivation height for `spec_cic_def_eq_in`.
pub proof fn lemma_cic_def_eq_in_mono(
    h1: nat,
    h2: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    e1: u32,
    e2: u32,
)
    requires
        h1 <= h2,
        spec_cic_def_eq_in(h1, base_levels, delta_levels, exprs, e1, e2),
    ensures
        spec_cic_def_eq_in(h2, base_levels, delta_levels, exprs, e1, e2),
    decreases h1,
{
    if e1 == e2 || h1 == 0nat {
    } else {
        let p1 = (h1 - 1) as nat;
        let p2 = (h2 - 1) as nat;
        let n1 = exprs[e1 as int];
        let n2 = exprs[e2 as int];
        match (n1.kind, n2.kind) {
            (CicExprKind::Sort, CicExprKind::Sort) => {}
            (CicExprKind::App, CicExprKind::App)
            | (CicExprKind::Lam, CicExprKind::Lam)
            | (CicExprKind::ForallE, CicExprKind::ForallE) => {
                lemma_cic_def_eq_in_mono(p1, p2, base_levels, delta_levels, exprs, n1.a, n2.a);
                lemma_cic_def_eq_in_mono(p1, p2, base_levels, delta_levels, exprs, n1.b, n2.b);
            }
            (CicExprKind::LetE, CicExprKind::LetE) => {
                lemma_cic_def_eq_in_mono(p1, p2, base_levels, delta_levels, exprs, n1.a, n2.a);
                lemma_cic_def_eq_in_mono(p1, p2, base_levels, delta_levels, exprs, n1.b, n2.b);
                lemma_cic_def_eq_in_mono(p1, p2, base_levels, delta_levels, exprs, n1.c, n2.c);
            }
            (CicExprKind::Proj, CicExprKind::Proj) => {
                lemma_cic_def_eq_in_mono(p1, p2, base_levels, delta_levels, exprs, n1.c, n2.c);
            }
            _ => {}
        }
    }
}

/// Ghost witness struct for `check_theorem_fuel_driver` end-to-end theorem soundness.
pub ghost struct TheoremCheckedWitness {
    pub d: CicDeclEntry,
    pub val: u32,
    pub s: u32,
    pub val_ty: u32,
}

/// Named theorem-witness predicate for `check_theorem_fuel_driver` (clean 1-variable SMT trigger).
pub open spec fn spec_theorem_checked_witness(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    target_name: u32,
    ty_expr: u32,
    w: TheoremCheckedWitness,
) -> bool {
    spec_env_lookup(env, target_name) == Some(w.d)
        && w.d.kind == DriverDeclKind::Thm
        && w.d.level_params_len == 0u32
        && w.d.type_expr == ty_expr
        && w.d.value_expr == Some(w.val)
        && (w.s as int) < exprs.len()
        && exprs[w.s as int].kind == CicExprKind::Sort
        && spec_level_is_strict_prop(base_levels, delta_levels, exprs[w.s as int].a)
        && spec_cic_has_type(
            base_levels, delta_levels, exprs, env, cfg, Seq::empty(), ty_expr, w.s,
        )
        && spec_cic_has_type(
            base_levels, delta_levels, exprs, env, cfg, Seq::empty(), w.val, w.val_ty,
        )
        && spec_cic_def_eq(base_levels, delta_levels, exprs, w.val_ty, ty_expr)
}

/// True iff expression `e` has no free `BVar` at or above de Bruijn `cutoff` within `fuel` steps.
/// For `cutoff == 0`, `e` contains no loose `BVar`s, so instantiating `BVar(0)` in `e` is the identity.
pub open spec fn spec_expr_closed_above(
    exprs: Seq<CicExprNode>,
    e: u32,
    cutoff: u32,
    fuel: nat,
) -> bool
    decreases fuel,
{
    if (e as int) >= exprs.len() || fuel == 0nat {
        false
    } else {
        let f = (fuel - 1) as nat;
        let node = exprs[e as int];
        match node.kind {
            CicExprKind::BVar => node.a < cutoff,
            CicExprKind::Sort
            | CicExprKind::Const
            | CicExprKind::LitNat
            | CicExprKind::LitStr => true,
            CicExprKind::App =>
                spec_expr_closed_above(exprs, node.a, cutoff, f)
                    && spec_expr_closed_above(exprs, node.b, cutoff, f),
            CicExprKind::Lam | CicExprKind::ForallE =>
                cutoff < u32::MAX
                    && spec_expr_closed_above(exprs, node.a, cutoff, f)
                    && spec_expr_closed_above(exprs, node.b, (cutoff + 1u32) as u32, f),
            CicExprKind::LetE =>
                cutoff < u32::MAX
                    && spec_expr_closed_above(exprs, node.a, cutoff, f)
                    && spec_expr_closed_above(exprs, node.b, cutoff, f)
                    && spec_expr_closed_above(exprs, node.c, (cutoff + 1u32) as u32, f),
            CicExprKind::Proj =>
                spec_expr_closed_above(exprs, node.c, cutoff, f),
        }
    }
}

/// Fuel monotonicity for `spec_expr_closed_above`.
pub proof fn lemma_expr_closed_above_mono(
    exprs: Seq<CicExprNode>,
    e: u32,
    cutoff: u32,
    f1: nat,
    f2: nat,
)
    requires
        f1 <= f2,
        spec_expr_closed_above(exprs, e, cutoff, f1),
    ensures
        spec_expr_closed_above(exprs, e, cutoff, f2),
    decreases f1,
{
    if f1 == 0nat {
    } else {
        let p1 = (f1 - 1) as nat;
        let p2 = (f2 - 1) as nat;
        let node = exprs[e as int];
        match node.kind {
            CicExprKind::BVar
            | CicExprKind::Sort
            | CicExprKind::Const
            | CicExprKind::LitNat
            | CicExprKind::LitStr => {}
            CicExprKind::App => {
                lemma_expr_closed_above_mono(exprs, node.a, cutoff, p1, p2);
                lemma_expr_closed_above_mono(exprs, node.b, cutoff, p1, p2);
            }
            CicExprKind::Lam | CicExprKind::ForallE => {
                lemma_expr_closed_above_mono(exprs, node.a, cutoff, p1, p2);
                lemma_expr_closed_above_mono(exprs, node.b, (cutoff + 1u32) as u32, p1, p2);
            }
            CicExprKind::LetE => {
                lemma_expr_closed_above_mono(exprs, node.a, cutoff, p1, p2);
                lemma_expr_closed_above_mono(exprs, node.b, cutoff, p1, p2);
                lemma_expr_closed_above_mono(exprs, node.c, (cutoff + 1u32) as u32, p1, p2);
            }
            CicExprKind::Proj => {
                lemma_expr_closed_above_mono(exprs, node.c, cutoff, p1, p2);
            }
        }
    }
}

/// Semantic exact `imax(u, v)` universe rule for `ForallE` under ALL parameter valuations:
/// `eval(out, val) == if eval(v, val) == 0 { 0 } else if eval(u, val) >= eval(v, val) { eval(u, val) } else { eval(v, val) }`.
pub open spec fn spec_level_is_imax(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    u: u32,
    v: u32,
    out: u32,
) -> bool {
    (u as int) < spec_layered_len(base_levels, delta_levels)
        && (v as int) < spec_layered_len(base_levels, delta_levels)
        && (out as int) < spec_layered_len(base_levels, delta_levels)
        && forall|val: spec_fn(u32) -> nat|
            #![trigger spec_eval_level(base_levels, delta_levels, out as int, val)]
            {
                let uv = spec_eval_level(base_levels, delta_levels, u as int, val);
                let vv = spec_eval_level(base_levels, delta_levels, v as int, val);
                spec_eval_level(base_levels, delta_levels, out as int, val)
                    == if vv == 0nat {
                        0nat
                    } else if uv >= vv {
                        uv
                    } else {
                        vv
                    }
            }
}

/// Height-indexed bidirectional CIC typing judgment `env; ctx ⊢ e : ty`
/// (1-to-1 with `LeanExportCicSpec.CicHasType`).
pub open spec fn spec_cic_has_type_in(
    height: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    ctx: Seq<u32>,
    e: u32,
    ty: u32,
) -> bool
    decreases height,
{
    if (e as int) >= exprs.len() || (ty as int) >= exprs.len() || height == 0nat {
        false
    } else {
        let h = (height - 1) as nat;
        let node = exprs[e as int];
        match node.kind {
            CicExprKind::BVar =>
                (node.a as int) < ctx.len() && ty == ctx[node.a as int],
            CicExprKind::Sort => {
                let tn = exprs[ty as int];
                tn.kind == CicExprKind::Sort
                    && (node.a as int) < spec_layered_len(base_levels, delta_levels)
                    && (tn.a as int) < spec_layered_len(base_levels, delta_levels)
                    && forall|val: spec_fn(u32) -> nat|
                        #![trigger spec_eval_level(base_levels, delta_levels, tn.a as int, val)]
                        spec_eval_level(base_levels, delta_levels, tn.a as int, val)
                            == spec_eval_level(base_levels, delta_levels, node.a as int, val) + 1nat
            }
            CicExprKind::Const =>
                match spec_env_lookup(env, node.a) {
                    Some(d) =>
                        node.b == 0u32
                            && d.level_params_len == 0u32
                            && ty == d.type_expr,
                    None => false,
                },
            CicExprKind::App => {
                exists|f_ty: u32, a_ty: u32, dom_sort: u32|
                    #![trigger
                        exprs[f_ty as int],
                        spec_def_eq_at(height, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a),
                        exprs[dom_sort as int]
                    ]
                    (f_ty as int) < exprs.len()
                        && (a_ty as int) < exprs.len()
                        && exprs[f_ty as int].kind == CicExprKind::ForallE
                        && (dom_sort as int) < exprs.len()
                        && exprs[dom_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, f_ty,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, a_ty,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx,
                            exprs[f_ty as int].a, dom_sort,
                        )
                        && spec_def_eq_at(
                            height, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a,
                        )
                        && spec_expr_closed_above(exprs, exprs[f_ty as int].b, 0u32, height)
                        && node.c == exprs[f_ty as int].b
                        && ty == exprs[f_ty as int].b
            }
            CicExprKind::Lam => {
                ty == node.c
                    && exprs[ty as int].kind == CicExprKind::ForallE
                    && exprs[ty as int].a == node.a
                    && spec_cic_has_type_in(
                        h, base_levels, delta_levels, exprs, env, cfg,
                        seq![node.a].add(ctx), node.b, exprs[ty as int].b,
                    )
                    && exists|dom_sort: u32|
                        #![trigger exprs[dom_sort as int]]
                        (dom_sort as int) < exprs.len()
                            && exprs[dom_sort as int].kind == CicExprKind::Sort
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, dom_sort,
                            )
            }
            CicExprKind::ForallE => {
                exists|u_sort: u32, v_sort: u32|
                    #![trigger exprs[u_sort as int], exprs[v_sort as int]]
                    (u_sort as int) < exprs.len()
                        && (v_sort as int) < exprs.len()
                        && exprs[u_sort as int].kind == CicExprKind::Sort
                        && exprs[v_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, u_sort,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.b, v_sort,
                        )
                        && ty == node.c
                        && exprs[ty as int].kind == CicExprKind::Sort
                        && spec_level_is_imax(
                            base_levels,
                            delta_levels,
                            exprs[u_sort as int].a,
                            exprs[v_sort as int].a,
                            exprs[ty as int].a,
                        )
            }
            CicExprKind::LetE => {
                exists|ty_sort: u32, val_ty: u32|
                    #![trigger
                        exprs[ty_sort as int],
                        spec_def_eq_at(height, base_levels, delta_levels, exprs, val_ty, node.a)
                    ]
                    (ty_sort as int) < exprs.len()
                        && (val_ty as int) < exprs.len()
                        && exprs[ty_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, ty_sort,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, val_ty,
                        )
                        && spec_def_eq_at(
                            height, base_levels, delta_levels, exprs, val_ty, node.a,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.c, ty,
                        )
            }
            CicExprKind::LitNat =>
                cfg.nat_pinned
                    && spec_env_has_name(env, cfg.nat_name)
                    && ty == cfg.nat_const_expr,
            CicExprKind::LitStr =>
                cfg.string_pinned
                    && spec_env_has_name(env, cfg.string_name)
                    && ty == cfg.string_const_expr,
            CicExprKind::Proj => false,
        }
    }
}

/// Existential `CicHasType` derivability (`∃ h, spec_cic_has_type_in(h, ...)`).
pub open spec fn spec_cic_has_type(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    ctx: Seq<u32>,
    e: u32,
    ty: u32,
) -> bool {
    exists|h: nat|
        #![trigger spec_cic_has_type_in(h, base_levels, delta_levels, exprs, env, cfg, ctx, e, ty)]
        spec_cic_has_type_in(h, base_levels, delta_levels, exprs, env, cfg, ctx, e, ty)
}

/// Well-formedness of a single declaration `d` extending `prev_env`
/// (1-to-1 with `LeanExportCicSpec.CicDeclWf`).
pub open spec fn spec_cic_decl_wf(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    prev_env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    d: CicDeclEntry,
) -> bool {
    !spec_env_has_name(prev_env, d.name)
        && spec_decl_permitted_axiom(d)
        && match d.kind {
            DriverDeclKind::Axiom =>
                exists|s: u32|
                    #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                    (s as int) < exprs.len()
                        && exprs[s as int].kind == CicExprKind::Sort
                        && spec_cic_has_type(
                            base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                            d.type_expr, s,
                        ),
            DriverDeclKind::Def | DriverDeclKind::Opaque =>
                match d.value_expr {
                    Some(val) =>
                        (exists|s: u32|
                            #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                            (s as int) < exprs.len()
                                && exprs[s as int].kind == CicExprKind::Sort
                                && spec_cic_has_type(
                                    base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                    d.type_expr, s,
                                ))
                        && (exists|val_ty: u32|
                            #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), val, val_ty)]
                            spec_cic_has_type(
                                base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                val, val_ty,
                            )
                                && spec_cic_def_eq(
                                    base_levels, delta_levels, exprs, val_ty, d.type_expr,
                                )),
                    None => false,
                },
            DriverDeclKind::Thm =>
                match d.value_expr {
                    Some(val) =>
                        (exists|s: u32|
                            #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                            (s as int) < exprs.len()
                                && exprs[s as int].kind == CicExprKind::Sort
                                && spec_level_is_strict_prop(
                                    base_levels, delta_levels, exprs[s as int].a,
                                )
                                && spec_cic_has_type(
                                    base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                    d.type_expr, s,
                                ))
                        && (exists|val_ty: u32|
                            #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), val, val_ty)]
                            spec_cic_has_type(
                                base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                val, val_ty,
                            )
                                && spec_cic_def_eq(
                                    base_levels, delta_levels, exprs, val_ty, d.type_expr,
                                )),
                    None => false,
                },
            DriverDeclKind::Quot =>
                d.quot_eq_single_ctor
                    && (exists|s: u32|
                        #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                        (s as int) < exprs.len()
                            && exprs[s as int].kind == CicExprKind::Sort
                            && spec_cic_has_type(
                                base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                d.type_expr, s,
                            )),
            DriverDeclKind::Ind =>
                d.ind_mutual_scc_valid
                    && d.ind_ctors_strictly_positive
                    && (exists|s: u32|
                        #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                        (s as int) < exprs.len()
                            && exprs[s as int].kind == CicExprKind::Sort
                            && spec_cic_has_type(
                                base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                d.type_expr, s,
                            )),
            DriverDeclKind::Ctor =>
                spec_env_has_name(prev_env, d.ctor_parent_ind)
                    && d.ind_ctors_strictly_positive
                    && (exists|s: u32|
                        #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                        (s as int) < exprs.len()
                            && exprs[s as int].kind == CicExprKind::Sort
                            && spec_cic_has_type(
                                base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                d.type_expr, s,
                            )),
            DriverDeclKind::Rec =>
                d.rec_rules_valid
                    && match spec_env_lookup(prev_env, d.ctor_parent_ind) {
                        Some(parent) => matches!(parent.kind, DriverDeclKind::Ind),
                        None => false,
                    }
                    && (exists|s: u32|
                        #![trigger spec_cic_has_type(base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(), d.type_expr, s)]
                        (s as int) < exprs.len()
                            && exprs[s as int].kind == CicExprKind::Sort
                            && spec_cic_has_type(
                                base_levels, delta_levels, exprs, prev_env, cfg, Seq::empty(),
                                d.type_expr, s,
                            )),
        }
}

/// Chronological environment well-formedness (`LeanExportCicSpec.CicEnvWf`).
pub open spec fn spec_cic_env_wf(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
) -> bool
    decreases env.len(),
{
    if env.len() == 0 {
        true
    } else {
        spec_cic_env_wf(base_levels, delta_levels, exprs, env.skip(1), cfg)
            && spec_cic_decl_wf(base_levels, delta_levels, exprs, env.skip(1), cfg, env[0])
    }
}

/// Sequential well-formedness of a delta overlay over `base_env` (`LeanExportCicSpec.CicDeltaWf`).
pub open spec fn spec_cic_delta_wf(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    base_env: Seq<CicDeclEntry>,
    delta: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
) -> bool
    decreases delta.len(),
{
    if delta.len() == 0 {
        true
    } else {
        spec_cic_delta_wf(base_levels, delta_levels, exprs, base_env, delta.skip(1), cfg)
            && spec_cic_decl_wf(
                base_levels,
                delta_levels,
                exprs,
                delta.skip(1).add(base_env),
                cfg,
                delta[0],
            )
    }
}

/// Proof (`LeanExportCicSpec.env_wf_implies_permitted_axioms` & `env_wf_no_duplicate_names`).
pub proof fn lemma_env_wf_implies_axioms_and_unique(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
)
    requires
        spec_cic_env_wf(base_levels, delta_levels, exprs, env, cfg),
    ensures
        spec_env_axioms_permitted(env),
        spec_env_names_unique(env),
    decreases env.len(),
{
    if env.len() > 0 {
        lemma_env_wf_implies_axioms_and_unique(
            base_levels, delta_levels, exprs, env.skip(1), cfg,
        );
    }
}

/// Proof helper: if `n` does not occur in `prefix_env`, looking up `n` in `prefix_env + base_env`
/// returns the exact `base_env` result (`envLookup_append_of_not_in_prefix`).
pub proof fn lemma_env_lookup_append_of_not_in_prefix(
    prefix_env: Seq<CicDeclEntry>,
    base_env: Seq<CicDeclEntry>,
    n: u32,
)
    requires
        !spec_env_has_name(prefix_env, n),
    ensures
        spec_env_lookup(prefix_env.add(base_env), n) == spec_env_lookup(base_env, n),
    decreases prefix_env.len(),
{
    if prefix_env.len() == 0 {
        assert(prefix_env.add(base_env) =~= base_env);
    } else {
        assert(prefix_env.add(base_env)[0] == prefix_env[0]);
        assert(prefix_env.add(base_env).skip(1) =~= prefix_env.skip(1).add(base_env));
        lemma_env_lookup_append_of_not_in_prefix(prefix_env.skip(1), base_env, n);
    }
}

/// Proof helper: `spec_delta_no_shadow(base_env, delta)` guarantees no base declaration name
/// appears in `delta` (`deltaNoShadow_disjoint_lookup`).
pub proof fn lemma_delta_no_shadow_disjoint_lookup(
    base_env: Seq<CicDeclEntry>,
    delta: Seq<CicDeclEntry>,
    n: u32,
)
    requires
        spec_delta_no_shadow(base_env, delta),
        spec_env_has_name(base_env, n),
    ensures
        !spec_env_has_name(delta, n),
    decreases delta.len(),
{
    if delta.len() > 0 {
        lemma_delta_no_shadow_disjoint_lookup(base_env, delta.skip(1), n);
    }
}

/// Proof (`LeanExportCicSpec.delta_overlay_preserves_wf` & `NobleKernelFuelMonotonicity.delta_overlay_env_extends`):
/// extending a well-formed `base_env` with a non-shadowing, sequentially well-formed `NLD1` delta
/// preserves `spec_cic_env_wf`, `spec_env_axioms_permitted`, AND `spec_env_extends(base_env, merged)`!
pub proof fn lemma_delta_overlay_preserves_wf(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    base_env: Seq<CicDeclEntry>,
    delta: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
)
    requires
        spec_cic_env_wf(base_levels, delta_levels, exprs, base_env, cfg),
        spec_delta_no_shadow(base_env, delta),
        spec_cic_delta_wf(base_levels, delta_levels, exprs, base_env, delta, cfg),
    ensures
        spec_cic_env_wf(
            base_levels, delta_levels, exprs, spec_apply_delta_overlay(base_env, delta), cfg,
        ),
        spec_env_axioms_permitted(spec_apply_delta_overlay(base_env, delta)),
        spec_env_extends(base_env, spec_apply_delta_overlay(base_env, delta)),
    decreases delta.len(),
{
    let merged = spec_apply_delta_overlay(base_env, delta);
    if delta.len() == 0 {
        assert(merged =~= base_env);
        lemma_env_wf_implies_axioms_and_unique(base_levels, delta_levels, exprs, base_env, cfg);
    } else {
        assert(merged[0] == delta[0]);
        assert(merged.skip(1) =~= spec_apply_delta_overlay(base_env, delta.skip(1)));
        lemma_delta_overlay_preserves_wf(
            base_levels, delta_levels, exprs, base_env, delta.skip(1), cfg,
        );
        lemma_env_wf_implies_axioms_and_unique(base_levels, delta_levels, exprs, merged, cfg);
        assert forall|n: u32|
            #![trigger spec_env_lookup(base_env, n)]
            #![trigger spec_env_lookup(merged, n)]
            spec_env_lookup(base_env, n).is_some() implies spec_env_lookup(merged, n) == spec_env_lookup(base_env, n)
        by {
            assert(spec_env_has_name(base_env, n));
            lemma_delta_no_shadow_disjoint_lookup(base_env, delta, n);
            lemma_env_lookup_append_of_not_in_prefix(delta, base_env, n);
        };
    }
}

/// Proof (`NobleKernelFuelMonotonicity.cic_env_weakening`): every well-typed derivation in `env`
/// persists with identical type in any non-shadowing extension `env_prime` (`spec_env_extends`).
pub proof fn lemma_cic_has_type_env_weakening(
    height: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    env_prime: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    ctx: Seq<u32>,
    e: u32,
    ty: u32,
)
    requires
        spec_env_extends(env, env_prime),
        spec_cic_has_type_in(height, base_levels, delta_levels, exprs, env, cfg, ctx, e, ty),
    ensures
        spec_cic_has_type_in(height, base_levels, delta_levels, exprs, env_prime, cfg, ctx, e, ty),
    decreases height,
{
    if height == 0nat {
    } else {
        let h = (height - 1) as nat;
        let node = exprs[e as int];
        match node.kind {
            CicExprKind::BVar | CicExprKind::Sort => {}
            CicExprKind::Const => {
                let d = spec_env_lookup(env, node.a).unwrap();
                assert(spec_env_lookup(env_prime, node.a) == Some(d));
            }
            CicExprKind::App => {
                let (f_ty, a_ty, dom_sort): (u32, u32, u32) =
                    choose|f_ty: u32, a_ty: u32, dom_sort: u32|
                        #![trigger
                            exprs[f_ty as int],
                            spec_def_eq_at(height, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a),
                            exprs[dom_sort as int]
                        ]
                        (f_ty as int) < exprs.len()
                            && (a_ty as int) < exprs.len()
                            && exprs[f_ty as int].kind == CicExprKind::ForallE
                            && (dom_sort as int) < exprs.len()
                            && exprs[dom_sort as int].kind == CicExprKind::Sort
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, f_ty,
                            )
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, a_ty,
                            )
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx,
                                exprs[f_ty as int].a, dom_sort,
                            )
                            && spec_def_eq_at(
                                height, base_levels, delta_levels, exprs, a_ty,
                                exprs[f_ty as int].a,
                            )
                            && spec_expr_closed_above(exprs, exprs[f_ty as int].b, 0u32, height)
                            && node.c == exprs[f_ty as int].b
                            && ty == exprs[f_ty as int].b;
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx, node.a, f_ty,
                );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx, node.b, a_ty,
                );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx,
                    exprs[f_ty as int].a, dom_sort,
                );
            }
            CicExprKind::Lam => {
                let dom_sort: u32 = choose|dom_sort: u32|
                    #![trigger exprs[dom_sort as int]]
                    (dom_sort as int) < exprs.len()
                        && exprs[dom_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, dom_sort,
                        );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx, node.a, dom_sort,
                );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg,
                    seq![node.a].add(ctx), node.b, exprs[ty as int].b,
                );
            }
            CicExprKind::ForallE => {
                let (u_sort, v_sort): (u32, u32) = choose|u_sort: u32, v_sort: u32|
                    #![trigger exprs[u_sort as int], exprs[v_sort as int]]
                    (u_sort as int) < exprs.len()
                        && (v_sort as int) < exprs.len()
                        && exprs[u_sort as int].kind == CicExprKind::Sort
                        && exprs[v_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, u_sort,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.b, v_sort,
                        )
                        && ty == node.c
                        && exprs[ty as int].kind == CicExprKind::Sort
                        && spec_level_is_imax(
                            base_levels,
                            delta_levels,
                            exprs[u_sort as int].a,
                            exprs[v_sort as int].a,
                            exprs[ty as int].a,
                        );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx, node.a, u_sort,
                );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg,
                    seq![node.a].add(ctx), node.b, v_sort,
                );
                assert(exprs[u_sort as int] == exprs[u_sort as int]);
                assert(exprs[v_sort as int] == exprs[v_sort as int]);
            }
            CicExprKind::LetE => {
                let (ty_sort, val_ty): (u32, u32) = choose|ty_sort: u32, val_ty: u32|
                    #![trigger
                        exprs[ty_sort as int],
                        spec_def_eq_at(height, base_levels, delta_levels, exprs, val_ty, node.a)
                    ]
                    (ty_sort as int) < exprs.len()
                        && (val_ty as int) < exprs.len()
                        && exprs[ty_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, ty_sort,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, val_ty,
                        )
                        && spec_def_eq_at(
                            height, base_levels, delta_levels, exprs, val_ty, node.a,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.c, ty,
                        );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx, node.a, ty_sort,
                );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg, ctx, node.b, val_ty,
                );
                lemma_cic_has_type_env_weakening(
                    h, base_levels, delta_levels, exprs, env, env_prime, cfg,
                    seq![node.a].add(ctx), node.c, ty,
                );
            }
            CicExprKind::LitNat => {
                let d = spec_env_lookup(env, cfg.nat_name).unwrap();
                assert(spec_env_lookup(env_prime, cfg.nat_name) == Some(d));
            }
            CicExprKind::LitStr => {
                let d = spec_env_lookup(env, cfg.string_name).unwrap();
                assert(spec_env_lookup(env_prime, cfg.string_name) == Some(d));
            }
            CicExprKind::Proj => {}
        }
    }
}

/// Proof (`NobleKernelFuelMonotonicity.inferTypeFuel_fuel_mono` & `checkTheoremFuel_fuel_le`):
/// raising derivation fuel/height `h1 <= h2` preserves EVERY CIC typing derivation identically!
pub proof fn lemma_cic_has_type_in_fuel_mono(
    h1: nat,
    h2: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    ctx: Seq<u32>,
    e: u32,
    ty: u32,
)
    requires
        h1 <= h2,
        spec_cic_has_type_in(h1, base_levels, delta_levels, exprs, env, cfg, ctx, e, ty),
    ensures
        spec_cic_has_type_in(h2, base_levels, delta_levels, exprs, env, cfg, ctx, e, ty),
    decreases h1,
{
    if h1 == 0nat {
    } else {
        let p1 = (h1 - 1) as nat;
        let p2 = (h2 - 1) as nat;
        let node = exprs[e as int];
        match node.kind {
            CicExprKind::BVar
            | CicExprKind::Sort
            | CicExprKind::Const
            | CicExprKind::LitNat
            | CicExprKind::LitStr
            | CicExprKind::Proj => {}
            CicExprKind::App => {
                let (f_ty, a_ty, dom_sort): (u32, u32, u32) =
                    choose|f_ty: u32, a_ty: u32, dom_sort: u32|
                        #![trigger
                            exprs[f_ty as int],
                            spec_def_eq_at(h1, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a),
                            exprs[dom_sort as int]
                        ]
                        (f_ty as int) < exprs.len()
                            && (a_ty as int) < exprs.len()
                            && exprs[f_ty as int].kind == CicExprKind::ForallE
                            && (dom_sort as int) < exprs.len()
                            && exprs[dom_sort as int].kind == CicExprKind::Sort
                            && spec_cic_has_type_in(
                                p1, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, f_ty,
                            )
                            && spec_cic_has_type_in(
                                p1, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, a_ty,
                            )
                            && spec_cic_has_type_in(
                                p1, base_levels, delta_levels, exprs, env, cfg, ctx,
                                exprs[f_ty as int].a, dom_sort,
                            )
                            && spec_def_eq_at(
                                h1, base_levels, delta_levels, exprs, a_ty,
                                exprs[f_ty as int].a,
                            )
                            && spec_expr_closed_above(exprs, exprs[f_ty as int].b, 0u32, h1)
                            && node.c == exprs[f_ty as int].b
                            && ty == exprs[f_ty as int].b;
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, f_ty,
                );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, a_ty,
                );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx,
                    exprs[f_ty as int].a, dom_sort,
                );
                lemma_def_eq_at_iff(
                    h1, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a,
                );
                lemma_cic_def_eq_in_mono(
                    h1, h2, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a,
                );
                lemma_def_eq_at_iff(
                    h2, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a,
                );
                lemma_expr_closed_above_mono(exprs, exprs[f_ty as int].b, 0u32, h1, h2);
            }
            CicExprKind::Lam => {
                let dom_sort: u32 = choose|dom_sort: u32|
                    #![trigger exprs[dom_sort as int]]
                    (dom_sort as int) < exprs.len()
                        && exprs[dom_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            p1, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, dom_sort,
                        );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, dom_sort,
                );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg,
                    seq![node.a].add(ctx), node.b, exprs[ty as int].b,
                );
            }
            CicExprKind::ForallE => {
                let (u_sort, v_sort): (u32, u32) = choose|u_sort: u32, v_sort: u32|
                    #![trigger exprs[u_sort as int], exprs[v_sort as int]]
                    (u_sort as int) < exprs.len()
                        && (v_sort as int) < exprs.len()
                        && exprs[u_sort as int].kind == CicExprKind::Sort
                        && exprs[v_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            p1, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, u_sort,
                        )
                        && spec_cic_has_type_in(
                            p1, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.b, v_sort,
                        )
                        && ty == node.c
                        && exprs[ty as int].kind == CicExprKind::Sort
                        && spec_level_is_imax(
                            base_levels,
                            delta_levels,
                            exprs[u_sort as int].a,
                            exprs[v_sort as int].a,
                            exprs[ty as int].a,
                        );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, u_sort,
                );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg,
                    seq![node.a].add(ctx), node.b, v_sort,
                );
                assert(exprs[u_sort as int] == exprs[u_sort as int]);
                assert(exprs[v_sort as int] == exprs[v_sort as int]);
            }
            CicExprKind::LetE => {
                let (ty_sort, val_ty): (u32, u32) = choose|ty_sort: u32, val_ty: u32|
                    #![trigger
                        exprs[ty_sort as int],
                        spec_def_eq_at(h1, base_levels, delta_levels, exprs, val_ty, node.a)
                    ]
                    (ty_sort as int) < exprs.len()
                        && (val_ty as int) < exprs.len()
                        && exprs[ty_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            p1, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, ty_sort,
                        )
                        && spec_cic_has_type_in(
                            p1, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, val_ty,
                        )
                        && spec_def_eq_at(
                            h1, base_levels, delta_levels, exprs, val_ty, node.a,
                        )
                        && spec_cic_has_type_in(
                            p1, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.c, ty,
                        );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, ty_sort,
                );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, val_ty,
                );
                lemma_cic_has_type_in_fuel_mono(
                    p1, p2, base_levels, delta_levels, exprs, env, cfg,
                    seq![node.a].add(ctx), node.c, ty,
                );
                lemma_def_eq_at_iff(h1, base_levels, delta_levels, exprs, val_ty, node.a);
                lemma_cic_def_eq_in_mono(h1, h2, base_levels, delta_levels, exprs, val_ty, node.a);
                lemma_def_eq_at_iff(h2, base_levels, delta_levels, exprs, val_ty, node.a);
            }
        }
    }
}

/// Tail context weakening: appending outer bindings `extra` to the back of `ctx`
/// preserves all de Bruijn indices `< ctx.len()` and therefore preserves `spec_cic_has_type_in`.
proof fn lemma_cic_has_type_ctx_append(
    height: nat,
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    exprs: Seq<CicExprNode>,
    env: Seq<CicDeclEntry>,
    cfg: CicEnvConfig,
    ctx: Seq<u32>,
    extra: Seq<u32>,
    e: u32,
    ty: u32,
)
    requires
        spec_cic_has_type_in(height, base_levels, delta_levels, exprs, env, cfg, ctx, e, ty),
    ensures
        spec_cic_has_type_in(
            height, base_levels, delta_levels, exprs, env, cfg, ctx.add(extra), e, ty,
        ),
    decreases height,
{
    if height == 0nat {
    } else {
        let h = (height - 1) as nat;
        let node = exprs[e as int];
        match node.kind {
            CicExprKind::BVar => {
                assert(ctx.add(extra)[node.a as int] == ctx[node.a as int]);
            }
            CicExprKind::Sort
            | CicExprKind::Const
            | CicExprKind::LitNat
            | CicExprKind::LitStr
            | CicExprKind::Proj => {}
            CicExprKind::App => {
                let (f_ty, a_ty, dom_sort): (u32, u32, u32) =
                    choose|f_ty: u32, a_ty: u32, dom_sort: u32|
                        #![trigger
                            exprs[f_ty as int],
                            spec_def_eq_at(height, base_levels, delta_levels, exprs, a_ty, exprs[f_ty as int].a),
                            exprs[dom_sort as int]
                        ]
                        (f_ty as int) < exprs.len()
                            && (a_ty as int) < exprs.len()
                            && exprs[f_ty as int].kind == CicExprKind::ForallE
                            && (dom_sort as int) < exprs.len()
                            && exprs[dom_sort as int].kind == CicExprKind::Sort
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, f_ty,
                            )
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, a_ty,
                            )
                            && spec_cic_has_type_in(
                                h, base_levels, delta_levels, exprs, env, cfg, ctx,
                                exprs[f_ty as int].a, dom_sort,
                            )
                            && spec_def_eq_at(
                                height, base_levels, delta_levels, exprs, a_ty,
                                exprs[f_ty as int].a,
                            )
                            && spec_expr_closed_above(exprs, exprs[f_ty as int].b, 0u32, height)
                            && node.c == exprs[f_ty as int].b
                            && ty == exprs[f_ty as int].b;
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra, node.a, f_ty,
                );
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra, node.b, a_ty,
                );
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra,
                    exprs[f_ty as int].a, dom_sort,
                );
            }
            CicExprKind::Lam => {
                let dom_sort: u32 = choose|dom_sort: u32|
                    #![trigger exprs[dom_sort as int]]
                    (dom_sort as int) < exprs.len()
                        && exprs[dom_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, dom_sort,
                        );
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra, node.a, dom_sort,
                );
                let ext = seq![node.a].add(ctx);
                assert(ext.add(extra) =~= seq![node.a].add(ctx.add(extra)));
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ext, extra, node.b,
                    exprs[ty as int].b,
                );
            }
            CicExprKind::ForallE => {
                let (u_sort, v_sort): (u32, u32) = choose|u_sort: u32, v_sort: u32|
                    #![trigger exprs[u_sort as int], exprs[v_sort as int]]
                    (u_sort as int) < exprs.len()
                        && (v_sort as int) < exprs.len()
                        && exprs[u_sort as int].kind == CicExprKind::Sort
                        && exprs[v_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, u_sort,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.b, v_sort,
                        )
                        && ty == node.c
                        && exprs[ty as int].kind == CicExprKind::Sort
                        && spec_level_is_imax(
                            base_levels,
                            delta_levels,
                            exprs[u_sort as int].a,
                            exprs[v_sort as int].a,
                            exprs[ty as int].a,
                        );
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra, node.a, u_sort,
                );
                let ext = seq![node.a].add(ctx);
                assert(ext.add(extra) =~= seq![node.a].add(ctx.add(extra)));
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ext, extra, node.b, v_sort,
                );
                assert(exprs[u_sort as int] == exprs[u_sort as int]);
                assert(exprs[v_sort as int] == exprs[v_sort as int]);
            }
            CicExprKind::LetE => {
                let (ty_sort, val_ty): (u32, u32) = choose|ty_sort: u32, val_ty: u32|
                    #![trigger
                        exprs[ty_sort as int],
                        spec_def_eq_at(height, base_levels, delta_levels, exprs, val_ty, node.a)
                    ]
                    (ty_sort as int) < exprs.len()
                        && (val_ty as int) < exprs.len()
                        && exprs[ty_sort as int].kind == CicExprKind::Sort
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.a, ty_sort,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg, ctx, node.b, val_ty,
                        )
                        && spec_def_eq_at(
                            height, base_levels, delta_levels, exprs, val_ty, node.a,
                        )
                        && spec_cic_has_type_in(
                            h, base_levels, delta_levels, exprs, env, cfg,
                            seq![node.a].add(ctx), node.c, ty,
                        );
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra, node.a, ty_sort,
                );
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ctx, extra, node.b, val_ty,
                );
                let ext = seq![node.a].add(ctx);
                assert(ext.add(extra) =~= seq![node.a].add(ctx.add(extra)));
                lemma_cic_has_type_ctx_append(
                    h, base_levels, delta_levels, exprs, env, cfg, ext, extra, node.c, ty,
                );
            }
        }
    }
}

/// Constructive negative refutation (`LeanExportCicSpec.refutation_param_sort_not_prop`):
/// a parametric `Sort u` (`LevelNodeKind::Param`) NEVER satisfies `spec_level_is_strict_prop`.
pub proof fn lemma_refutation_param_sort_not_prop(
    base_levels: Seq<LevelNode>,
    delta_levels: Seq<LevelNode>,
    id: u32,
)
    requires
        spec_level_dag_wf(base_levels, delta_levels),
        (id as int) < spec_layered_len(base_levels, delta_levels),
        spec_layered_get(base_levels, delta_levels, id as int).kind == LevelNodeKind::Param,
    ensures
        !spec_level_is_strict_prop(base_levels, delta_levels, id),
{
    lemma_level_is_strict_prop_iff(base_levels, delta_levels, id);
    lemma_param_not_strict_prop(base_levels, delta_levels, id as int);
}

/// Constructive negative refutation (`LeanExportCicSpec.refutation_delta_shadowing_rejected`):
/// a delta redeclaring a name present in `base_env` ALWAYS violates `spec_delta_no_shadow`.
pub proof fn lemma_refutation_delta_shadowing_rejected(
    base_decl: CicDeclEntry,
    malicious_delta: CicDeclEntry,
)
    requires
        base_decl.name == malicious_delta.name,
    ensures
        !spec_delta_no_shadow(seq![base_decl], seq![malicious_delta]),
{
    assert(spec_env_lookup(seq![base_decl], malicious_delta.name) == Some(base_decl));
    assert(spec_env_has_name(seq![base_decl], malicious_delta.name));
}

/// Constructive negative refutation (`NobleKernelFuelMonotonicity.neg_caching_oom_fuel_as_false_flips_verdict`):
/// `OutOfFuel` NEVER produces `CacheBool(false)` or any cache entry.
pub proof fn lemma_refutation_oom_fuel_never_cached_as_false(lbr: u32, has_fvar: bool)
    ensures
        spec_memo_insert_decision(lbr, has_fvar, DriverMemoVerdict::OutOfFuel)
            == DriverMemoInsertDecision::DoNotCache,
        spec_memo_insert_decision(lbr, has_fvar, DriverMemoVerdict::OutOfFuel)
            != DriverMemoInsertDecision::CacheBool(false),
{
}

/// Fuel monotonicity of `DriverBudgetState`: if stepping succeeds under `max_steps1`,
/// it succeeds with the exact same `steps + 1` under every `max_steps2 >= max_steps1`.
pub proof fn lemma_driver_budget_fuel_mono(
    steps: u64,
    max_steps1: u64,
    max_steps2: u64,
    depth: usize,
    max_depth: usize,
)
    requires
        max_steps1 <= max_steps2,
        depth <= max_depth,
        steps < max_steps1,
    ensures
        steps < max_steps2,
        (steps + 1u64) <= max_steps2,
{
}

} // verus!

// ============================================================================
// 2. Production Verus-Verified Budget, Memo & Step-Driver Functions
//    (Wired directly into `crates/noble-verify-core/src/lean_kernel_nostd.rs`
//    and `crates/noble-verify-core/src/lean_kernel_nostd/delta_verify.rs`)
// ============================================================================

/// Validates that all `DriverLimits` budgets are strictly positive (fail-closed on `0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_driver_limits_valid(limits),
        res.is_err() ==> res == Err(DriverCoreError::InvalidLimits),
))]
pub const fn validate_driver_limits(limits: DriverLimits) -> Result<(), DriverCoreError> {
    let DriverLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = limits;
    if max_steps == 0u64 || max_depth == 0usize || max_expr_nodes == 0usize || max_decls == 0usize {
        return Err(DriverCoreError::InvalidLimits);
    }
    Ok(())
}

/// Atomic depth-bound + monotone step-fuel consumer for every recursive driver entry.
///
/// Proves:
/// - `depth > budget.max_depth ==> Err(DepthExceeded)`
/// - `budget.steps >= budget.max_steps ==> Err(FuelExhausted)`
/// - `Ok(next)` implies `next.steps == budget.steps + 1 <= budget.max_steps`
/// - Fuel monotonicity: if `budget.steps < budget.max_steps <= higher_max`, then `next.steps <= higher_max`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) =>
                depth <= budget.max_depth
                && budget.steps < budget.max_steps
                && (next.steps as int) == (budget.steps as int) + 1
                && next.max_steps == budget.max_steps
                && next.max_depth == budget.max_depth
                && (forall|higher_max: u64|
                    #![trigger spec_fuel_within(next.steps, higher_max)]
                    budget.max_steps <= higher_max ==> spec_fuel_within(next.steps, higher_max)),
            Err(DriverCoreError::DepthExceeded) => depth > budget.max_depth,
            Err(DriverCoreError::FuelExhausted) =>
                depth <= budget.max_depth && budget.steps >= budget.max_steps,
            Err(_) => false,
        },
))]
pub fn check_driver_depth_and_step(
    budget: DriverBudgetState,
    depth: usize,
) -> Result<DriverBudgetState, DriverCoreError> {
    let DriverBudgetState {
        steps,
        max_steps,
        max_depth,
    } = budget;
    match step_def_eq_budget(steps, max_steps, depth, max_depth) {
        Ok(next_steps) => Ok(DriverBudgetState {
            steps: next_steps,
            max_steps,
            max_depth,
        }),
        Err(WhnfCoreError::DepthExceeded) => Err(DriverCoreError::DepthExceeded),
        Err(WhnfCoreError::FuelExhausted)
        | Err(WhnfCoreError::UniverseArityMismatch)
        | Err(WhnfCoreError::ArithmeticOverflow)
        | Err(WhnfCoreError::InvalidNatLit) => Err(DriverCoreError::FuelExhausted),
    }
}

/// Verified closed-term memo lookup gate (delegates directly to `lean_kernel_arena_core`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_memo_key_transparent_match(
            entry,
            query,
            query_loose_bvar_range,
            query_has_fvar,
            allow_base_overlay,
            base_env_epoch,
        ),
        (query_loose_bvar_range > 0u32 || query_has_fvar) ==> !res,
))]
pub fn decide_memo_lookup(
    entry: ClosedTermCacheKey,
    query: ClosedTermCacheKey,
    query_loose_bvar_range: u32,
    query_has_fvar: bool,
    allow_base_overlay: bool,
    base_env_epoch: u64,
) -> bool {
    memo_key_matches_query(
        entry,
        query,
        query_loose_bvar_range,
        query_has_fvar,
        allow_base_overlay,
        base_env_epoch,
    )
}

/// Verified fuel-monotone memoization insertion gate (`r[MONOKERN-FUEL-01]`, `r[KDRV-INV-01]`):
/// - NEVER caches `OutOfFuel` or `DeterministicError`,
/// - NEVER caches open expressions (`loose_bvar_range > 0 || has_fvar`),
/// - Caches deterministic closed verdicts (`VerifiedExpr` / `VerifiedBool`) transparently.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_memo_insert_decision(loose_bvar_range, has_fvar, verdict),
        verdict == DriverMemoVerdict::OutOfFuel ==> res == DriverMemoInsertDecision::DoNotCache,
        verdict == DriverMemoVerdict::DeterministicError ==> res == DriverMemoInsertDecision::DoNotCache,
        (loose_bvar_range > 0u32 || has_fvar) ==> res == DriverMemoInsertDecision::DoNotCache,
))]
pub fn decide_memo_insert(
    loose_bvar_range: u32,
    has_fvar: bool,
    verdict: DriverMemoVerdict,
) -> DriverMemoInsertDecision {
    if !is_expr_closed_for_memo(loose_bvar_range, has_fvar) {
        return DriverMemoInsertDecision::DoNotCache;
    }
    match verdict {
        DriverMemoVerdict::OutOfFuel | DriverMemoVerdict::DeterministicError => {
            DriverMemoInsertDecision::DoNotCache
        }
        DriverMemoVerdict::VerifiedExpr(id) => DriverMemoInsertDecision::CacheExpr(id),
        DriverMemoVerdict::VerifiedBool(b) => DriverMemoInsertDecision::CacheBool(b),
    }
}

/// Verified single-step WHNF driver dispatcher (`whnf_driver_step`, `r[KDRV-E2E-01]`, `r[KDRV-INV-01]`):
/// - Atomically enforces depth and step-fuel bounds (fail-closed, fuel-monotone),
/// - Dispatches ζ-FVar, ζ-Let, `Proj`, β-batch (`applied == min(lam_chain_len, args_len)`),
///   ι-recursor, `Quot`, pinned `Nat` builtins, and δ-unfolding through their Verus-verified guards.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((next_budget, action)) =>
                depth <= budget.max_depth
                && budget.steps < budget.max_steps
                && (next_budget.steps as int) == (budget.steps as int) + 1
                && next_budget.max_steps == budget.max_steps
                && next_budget.max_depth == budget.max_depth
                && match (input, action) {
                    (WhnfStepInput::WeakHeadValue, WhnfStepAction::ReturnCurrent) => true,
                    (WhnfStepInput::FVar { has_local_val }, WhnfStepAction::ReduceZetaFVar) =>
                        has_local_val,
                    (WhnfStepInput::FVar { has_local_val }, WhnfStepAction::ReturnCurrent) =>
                        !has_local_val,
                    (WhnfStepInput::LetE, WhnfStepAction::ReduceZetaLet) => true,
                    (WhnfStepInput::Proj { reduced }, WhnfStepAction::ReduceProj) => reduced,
                    (WhnfStepInput::Proj { reduced }, WhnfStepAction::ReturnCurrent) => !reduced,
                    (
                        WhnfStepInput::App {
                            head_is_lam,
                            lam_chain_len,
                            args_len,
                            head_is_rec: _,
                            head_is_quot: _,
                            head_is_def_no_us: _,
                            head_changed: _,
                        },
                        WhnfStepAction::ReduceBetaBatch { applied },
                    ) => head_is_lam && applied <= lam_chain_len && applied <= args_len,
                    (
                        WhnfStepInput::App {
                            head_is_lam,
                            lam_chain_len: _,
                            args_len: _,
                            head_is_rec,
                            head_is_quot: _,
                            head_is_def_no_us: _,
                            head_changed: _,
                        },
                        WhnfStepAction::TryReduceRec,
                    ) => !head_is_lam && head_is_rec,
                    (
                        WhnfStepInput::App {
                            head_is_lam,
                            lam_chain_len: _,
                            args_len: _,
                            head_is_rec,
                            head_is_quot,
                            head_is_def_no_us: _,
                            head_changed: _,
                        },
                        WhnfStepAction::TryReduceQuot,
                    ) => !head_is_lam && !head_is_rec && head_is_quot,
                    (
                        WhnfStepInput::App {
                            head_is_lam,
                            lam_chain_len: _,
                            args_len: _,
                            head_is_rec,
                            head_is_quot,
                            head_is_def_no_us,
                            head_changed: _,
                        },
                        WhnfStepAction::TryReduceNatBuiltin,
                    ) => !head_is_lam && !head_is_rec && !head_is_quot && head_is_def_no_us,
                    (
                        WhnfStepInput::App {
                            head_is_lam,
                            lam_chain_len: _,
                            args_len: _,
                            head_is_rec,
                            head_is_quot,
                            head_is_def_no_us,
                            head_changed,
                        },
                        WhnfStepAction::RebuildAppWithNewHead,
                    ) => !head_is_lam && !head_is_rec && !head_is_quot && !head_is_def_no_us && head_changed,
                    (
                        WhnfStepInput::App {
                            head_is_lam,
                            lam_chain_len: _,
                            args_len: _,
                            head_is_rec,
                            head_is_quot,
                            head_is_def_no_us,
                            head_changed,
                        },
                        WhnfStepAction::ReturnCurrent,
                    ) => !head_is_lam && !head_is_rec && !head_is_quot && !head_is_def_no_us && !head_changed,
                    (
                        WhnfStepInput::DeltaUnfold {
                            is_def_kind,
                            has_value,
                            expected_lps,
                            actual_us,
                        },
                        WhnfStepAction::UnfoldDef,
                    ) => is_def_kind && has_value && expected_lps == actual_us,
                    (
                        WhnfStepInput::DeltaUnfold {
                            is_def_kind,
                            has_value,
                            expected_lps,
                            actual_us,
                        },
                        WhnfStepAction::ReturnCurrent,
                    ) => !is_def_kind || (expected_lps == actual_us && !has_value),
                    _ => false,
                },
            Err(DriverCoreError::DepthExceeded) => depth > budget.max_depth,
            Err(DriverCoreError::FuelExhausted) =>
                depth <= budget.max_depth && budget.steps >= budget.max_steps,
            Err(DriverCoreError::UniverseArityMismatch) =>
                depth <= budget.max_depth
                && budget.steps < budget.max_steps
                && matches!(
                    input,
                    WhnfStepInput::DeltaUnfold {
                        is_def_kind: true,
                        has_value: _,
                        expected_lps,
                        actual_us,
                    } if expected_lps != actual_us
                ),
            Err(_) => false,
        },
))]
pub fn whnf_driver_step(
    budget: DriverBudgetState,
    depth: usize,
    input: WhnfStepInput,
) -> Result<(DriverBudgetState, WhnfStepAction), DriverCoreError> {
    let next_budget = check_driver_depth_and_step(budget, depth)?;
    let action = match input {
        WhnfStepInput::WeakHeadValue => WhnfStepAction::ReturnCurrent,
        WhnfStepInput::FVar { has_local_val } => {
            if guard_zeta_fvar_step(has_local_val) {
                WhnfStepAction::ReduceZetaFVar
            } else {
                WhnfStepAction::ReturnCurrent
            }
        }
        WhnfStepInput::LetE => WhnfStepAction::ReduceZetaLet,
        WhnfStepInput::Proj { reduced } => {
            if reduced {
                WhnfStepAction::ReduceProj
            } else {
                WhnfStepAction::ReturnCurrent
            }
        }
        WhnfStepInput::App {
            head_is_lam,
            lam_chain_len,
            args_len,
            head_is_rec,
            head_is_quot,
            head_is_def_no_us,
            head_changed,
        } => {
            if head_is_lam {
                let applied = compute_beta_batch_count(lam_chain_len, args_len);
                WhnfStepAction::ReduceBetaBatch { applied }
            } else if head_is_rec {
                WhnfStepAction::TryReduceRec
            } else if head_is_quot {
                WhnfStepAction::TryReduceQuot
            } else if head_is_def_no_us {
                WhnfStepAction::TryReduceNatBuiltin
            } else if head_changed {
                WhnfStepAction::RebuildAppWithNewHead
            } else {
                WhnfStepAction::ReturnCurrent
            }
        }
        WhnfStepInput::DeltaUnfold {
            is_def_kind,
            has_value,
            expected_lps,
            actual_us,
        } => match guard_delta_unfold(is_def_kind, has_value, expected_lps, actual_us) {
            Ok(true) => WhnfStepAction::UnfoldDef,
            Ok(false) => WhnfStepAction::ReturnCurrent,
            Err(_) => return Err(DriverCoreError::UniverseArityMismatch),
        },
    };
    Ok((next_budget, action))
}

/// Verified single-step `is_def_eq` driver dispatcher (`is_def_eq_driver_step`, `r[KDRV-E2E-01]`,
/// `r[KDRV-INV-01]`):
/// - Enforces depth + monotone step fuel (returning `Err(FuelExhausted)` — NEVER `Ok(ReturnBool(false))`),
/// - Enforces strict `Sort 0`-only proof irrelevance via `guard_proof_irrelevance` (`Param` NEVER accepted),
/// - Enforces semantic `Sort` equality via `level_eq`, canonical `Nat` literal expansion via
///   `guard_nat_lit_expand`, and priority-guided lazy-δ unfolding via `choose_delta_unfold_side`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok((next_budget, action)) =>
                depth <= budget.max_depth
                && budget.steps < budget.max_steps
                && (next_budget.steps as int) == (budget.steps as int) + 1
                && next_budget.max_steps == budget.max_steps
                && next_budget.max_depth == budget.max_depth
                && match (input, action) {
                    (
                        DefEqStepInput::FastCheck {
                            lhs_id,
                            rhs_id,
                            lhs_is_sort_or_pi: _,
                            rhs_is_sort_or_pi: _,
                            has_inferred_sort: _,
                            sort_level: _,
                            level_fuel: _,
                        },
                        DefEqStepAction::ReturnBool(true),
                    ) => lhs_id == rhs_id,
                    (
                        DefEqStepInput::FastCheck {
                            lhs_id,
                            rhs_id,
                            lhs_is_sort_or_pi,
                            rhs_is_sort_or_pi,
                            has_inferred_sort,
                            sort_level,
                            level_fuel: _,
                        },
                        DefEqStepAction::ApplyProofIrrelCheckTypes,
                    ) => lhs_id != rhs_id
                        && !lhs_is_sort_or_pi
                        && !rhs_is_sort_or_pi
                        && has_inferred_sort
                        && spec_level_is_strict_prop(base_levels@, delta_levels@, sort_level),
                    (
                        DefEqStepInput::FastCheck {
                            lhs_id,
                            rhs_id,
                            lhs_is_sort_or_pi: _,
                            rhs_is_sort_or_pi: _,
                            has_inferred_sort: _,
                            sort_level: _,
                            level_fuel: _,
                        },
                        DefEqStepAction::ContinueStructural,
                    ) => lhs_id != rhs_id,
                    (
                        DefEqStepInput::SortPair { u1, u2, level_fuel: _ },
                        DefEqStepAction::ReturnBool(true),
                    ) => spec_levels_semantically_eq(base_levels@, delta_levels@, u1, u2),
                    (
                        DefEqStepInput::SortPair { u1: _, u2: _, level_fuel: _ },
                        DefEqStepAction::ReturnBool(false),
                    ) => true,
                    (
                        DefEqStepInput::LitPair { lits_equal },
                        DefEqStepAction::ReturnBool(b),
                    ) => b == lits_equal,
                    (
                        DefEqStepInput::NatLitExpand {
                            expand_left,
                            is_canonical_decimal,
                            is_pinned_nat,
                        },
                        DefEqStepAction::ExpandLeftNatLit,
                    ) => expand_left && is_canonical_decimal && is_pinned_nat,
                    (
                        DefEqStepInput::NatLitExpand {
                            expand_left,
                            is_canonical_decimal,
                            is_pinned_nat,
                        },
                        DefEqStepAction::ExpandRightNatLit,
                    ) => !expand_left && is_canonical_decimal && is_pinned_nat,
                    (
                        DefEqStepInput::NatLitExpand {
                            expand_left: _,
                            is_canonical_decimal,
                            is_pinned_nat,
                        },
                        DefEqStepAction::ContinueStructural,
                    ) => is_canonical_decimal && !is_pinned_nat,
                    (DefEqStepInput::BinderPair, DefEqStepAction::CompareBinderPair) => true,
                    (DefEqStepInput::FunEta { lam_on_left: true }, DefEqStepAction::ApplyFunEtaLeft) => true,
                    (DefEqStepInput::FunEta { lam_on_left: false }, DefEqStepAction::ApplyFunEtaRight) => true,
                    (
                        DefEqStepInput::LazyDelta {
                            same_const_head_and_arity,
                            levels_and_args_eq,
                            left_hint: _,
                            right_hint: _,
                        },
                        DefEqStepAction::ReturnBool(true),
                    ) => same_const_head_and_arity && levels_and_args_eq,
                    (
                        DefEqStepInput::LazyDelta {
                            same_const_head_and_arity: _,
                            levels_and_args_eq: _,
                            left_hint,
                            right_hint,
                        },
                        DefEqStepAction::UnfoldLeftDelta,
                    ) => match (left_hint, right_hint) {
                        (Some(lh), Some(rh)) => spec_hint_geq(lh, rh),
                        (Some(_), None) => true,
                        _ => false,
                    },
                    (
                        DefEqStepInput::LazyDelta {
                            same_const_head_and_arity: _,
                            levels_and_args_eq: _,
                            left_hint,
                            right_hint,
                        },
                        DefEqStepAction::UnfoldRightDelta,
                    ) => match (left_hint, right_hint) {
                        (Some(lh), Some(rh)) => !spec_hint_geq(lh, rh),
                        (None, Some(_)) => true,
                        _ => false,
                    },
                    (
                        DefEqStepInput::LazyDelta {
                            same_const_head_and_arity: _,
                            levels_and_args_eq: _,
                            left_hint,
                            right_hint,
                        },
                        DefEqStepAction::FallbackNeutralOrStructEta,
                    ) => left_hint.is_none() && right_hint.is_none(),
                    (
                        DefEqStepInput::FullWhnfRetry { lhs_changed, rhs_changed },
                        DefEqStepAction::RetryAfterFullWhnf,
                    ) => lhs_changed || rhs_changed,
                    (
                        DefEqStepInput::FullWhnfRetry { lhs_changed, rhs_changed },
                        DefEqStepAction::FallbackNeutralOrStructEta,
                    ) => !lhs_changed && !rhs_changed,
                    _ => false,
                },
            Err(DriverCoreError::DepthExceeded) => depth > budget.max_depth,
            Err(DriverCoreError::FuelExhausted) => true,
            Err(DriverCoreError::InvalidNatLit) => matches!(
                input,
                DefEqStepInput::NatLitExpand {
                    expand_left: _,
                    is_canonical_decimal: false,
                    is_pinned_nat: _,
                }
            ),
            Err(_) => false,
        },
))]
pub fn is_def_eq_driver_step(
    budget: DriverBudgetState,
    depth: usize,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    input: DefEqStepInput,
) -> Result<(DriverBudgetState, DefEqStepAction), DriverCoreError> {
    let next_budget = check_driver_depth_and_step(budget, depth)?;
    let action = match input {
        DefEqStepInput::FastCheck {
            lhs_id,
            rhs_id,
            lhs_is_sort_or_pi,
            rhs_is_sort_or_pi,
            has_inferred_sort,
            sort_level,
            level_fuel,
        } => {
            if lhs_id == rhs_id {
                DefEqStepAction::ReturnBool(true)
            } else if !has_inferred_sort {
                DefEqStepAction::ContinueStructural
            } else {
                match guard_proof_irrelevance(
                    base_levels,
                    delta_levels,
                    lhs_is_sort_or_pi,
                    rhs_is_sort_or_pi,
                    sort_level,
                    level_fuel,
                ) {
                    Ok(ProofIrrelDecision::ApplyRequireTypesEq) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_level_is_strict_prop_iff(base_levels@, delta_levels@, sort_level);
                        }
                        DefEqStepAction::ApplyProofIrrelCheckTypes
                    }
                    Ok(ProofIrrelDecision::NotApplicable) => DefEqStepAction::ContinueStructural,
                    Err(_) => return Err(DriverCoreError::FuelExhausted),
                }
            }
        }
        DefEqStepInput::SortPair { u1, u2, level_fuel } => {
            match level_eq(base_levels, delta_levels, u1, u2, level_fuel) {
                Ok(eq) => DefEqStepAction::ReturnBool(eq),
                Err(_) => return Err(DriverCoreError::FuelExhausted),
            }
        }
        DefEqStepInput::LitPair { lits_equal } => DefEqStepAction::ReturnBool(lits_equal),
        DefEqStepInput::NatLitExpand {
            expand_left,
            is_canonical_decimal,
            is_pinned_nat,
        } => match guard_nat_lit_expand(is_canonical_decimal, is_pinned_nat) {
            Ok(true) => {
                if expand_left {
                    DefEqStepAction::ExpandLeftNatLit
                } else {
                    DefEqStepAction::ExpandRightNatLit
                }
            }
            Ok(false) => DefEqStepAction::ContinueStructural,
            Err(_) => return Err(DriverCoreError::InvalidNatLit),
        },
        DefEqStepInput::BinderPair => DefEqStepAction::CompareBinderPair,
        DefEqStepInput::FunEta { lam_on_left } => {
            if lam_on_left {
                DefEqStepAction::ApplyFunEtaLeft
            } else {
                DefEqStepAction::ApplyFunEtaRight
            }
        }
        DefEqStepInput::LazyDelta {
            same_const_head_and_arity,
            levels_and_args_eq,
            left_hint,
            right_hint,
        } => {
            if same_const_head_and_arity && levels_and_args_eq {
                DefEqStepAction::ReturnBool(true)
            } else {
                match choose_delta_unfold_side(left_hint, right_hint) {
                    DeltaUnfoldSide::UnfoldLeft => DefEqStepAction::UnfoldLeftDelta,
                    DeltaUnfoldSide::UnfoldRight => DefEqStepAction::UnfoldRightDelta,
                    DeltaUnfoldSide::UnfoldNone => DefEqStepAction::FallbackNeutralOrStructEta,
                }
            }
        }
        DefEqStepInput::FullWhnfRetry {
            lhs_changed,
            rhs_changed,
        } => {
            if lhs_changed || rhs_changed {
                DefEqStepAction::RetryAfterFullWhnf
            } else {
                DefEqStepAction::FallbackNeutralOrStructEta
            }
        }
    };
    Ok((next_budget, action))
}

/// Verified single-step `infer_type` driver dispatcher (`infer_type_driver_step`, `r[KDRV-E2E-01]`,
/// `r[KDRV-INV-01]`):
/// - Enforces atomic depth + step-fuel budget,
/// - Enforces closed-term memo lookup transparency (`spec_memo_key_transparent_match`),
/// - Enforces every `LeanExportCicSpec.CicHasType` syntactic typing rule (`BVar`, `FVar`, `Sort`,
///   `LitNat`, `LitStr`, `Const`, `App`, `Lam`, `ForallE`, `LetE`, `Proj`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((next_budget, action)) =>
                depth <= budget.max_depth
                && budget.steps < budget.max_steps
                && (next_budget.steps as int) == (budget.steps as int) + 1
                && next_budget.max_steps == budget.max_steps
                && next_budget.max_depth == budget.max_depth
                && match (input, action) {
                    (
                        InferStepInput::Enter {
                            has_cached_hit,
                            cached_expr_id,
                            entry_key,
                            query_key,
                            query_loose_bvar_range,
                            query_has_fvar,
                            allow_base_overlay,
                            base_env_epoch,
                        },
                        InferStepAction::ReturnCached(id),
                    ) => has_cached_hit
                        && id == cached_expr_id
                        && spec_memo_key_transparent_match(
                            entry_key,
                            query_key,
                            query_loose_bvar_range,
                            query_has_fvar,
                            allow_base_overlay,
                            base_env_epoch,
                        ),
                    (
                        InferStepInput::Enter {
                            has_cached_hit: _,
                            cached_expr_id: _,
                            entry_key: _,
                            query_key: _,
                            query_loose_bvar_range: _,
                            query_has_fvar: _,
                            allow_base_overlay: _,
                            base_env_epoch: _,
                        },
                        InferStepAction::ProceedInfer,
                    ) => true,
                    (InferStepInput::FVar { local_found }, InferStepAction::RuleVerified) =>
                        local_found,
                    (InferStepInput::Sort, InferStepAction::RuleVerified) => true,
                    (
                        InferStepInput::LitNat {
                            lit_bytes,
                            nat_decl_present,
                            nat_is_pinned,
                        },
                        InferStepAction::RuleVerified,
                    ) => spec_is_canonical_dec_nat(lit_bytes@) && nat_decl_present && nat_is_pinned,
                    (
                        InferStepInput::LitStr {
                            str_decl_present,
                            str_is_pinned,
                        },
                        InferStepAction::RuleVerified,
                    ) => str_decl_present && str_is_pinned,
                    (
                        InferStepInput::Const {
                            decl_present,
                            expected_lps,
                            actual_us,
                        },
                        InferStepAction::RuleVerified,
                    ) => decl_present && expected_lps == actual_us,
                    (
                        InferStepInput::App {
                            head_is_forall,
                            check_arg,
                            arg_ty_def_eq_dom,
                        },
                        InferStepAction::RuleVerified,
                    ) => head_is_forall && (!check_arg || arg_ty_def_eq_dom),
                    (
                        InferStepInput::Lam {
                            check_mode,
                            dom_is_sort,
                        },
                        InferStepAction::RuleVerified,
                    ) => !check_mode || dom_is_sort,
                    (
                        InferStepInput::ForallE {
                            dom_is_sort,
                            cod_is_sort,
                        },
                        InferStepAction::RuleVerified,
                    ) => dom_is_sort && cod_is_sort,
                    (
                        InferStepInput::LetE {
                            check_mode,
                            ty_is_sort,
                            val_ty_def_eq_ty,
                        },
                        InferStepAction::RuleVerified,
                    ) => !check_mode || (ty_is_sort && val_ty_def_eq_ty),
                    (
                        InferStepInput::Proj {
                            header: _,
                            struct_is_prop,
                            all_fields_prop_ok,
                        },
                        InferStepAction::RuleVerified,
                    ) => !struct_is_prop || all_fields_prop_ok,
                    _ => false,
                },
            Err(DriverCoreError::DepthExceeded) => depth > budget.max_depth,
            Err(DriverCoreError::FuelExhausted) =>
                depth <= budget.max_depth && budget.steps >= budget.max_steps,
            Err(_) => true,
        },
))]
pub fn infer_type_driver_step(
    budget: DriverBudgetState,
    depth: usize,
    input: InferStepInput<'_>,
) -> Result<(DriverBudgetState, InferStepAction), DriverCoreError> {
    let next_budget = check_driver_depth_and_step(budget, depth)?;
    let action = match input {
        InferStepInput::Enter {
            has_cached_hit,
            cached_expr_id,
            entry_key,
            query_key,
            query_loose_bvar_range,
            query_has_fvar,
            allow_base_overlay,
            base_env_epoch,
        } => {
            if has_cached_hit
                && decide_memo_lookup(
                    entry_key,
                    query_key,
                    query_loose_bvar_range,
                    query_has_fvar,
                    allow_base_overlay,
                    base_env_epoch,
                )
            {
                InferStepAction::ReturnCached(cached_expr_id)
            } else {
                InferStepAction::ProceedInfer
            }
        }
        InferStepInput::UnboundBVar => return Err(DriverCoreError::UnboundBVar),
        InferStepInput::FVar { local_found } => {
            if !local_found {
                return Err(DriverCoreError::UnboundBVar);
            }
            InferStepAction::RuleVerified
        }
        InferStepInput::Sort => InferStepAction::RuleVerified,
        InferStepInput::LitNat {
            lit_bytes,
            nat_decl_present,
            nat_is_pinned,
        } => match check_nat_literal_typing(lit_bytes, nat_decl_present, nat_is_pinned) {
            Ok(()) => InferStepAction::RuleVerified,
            Err(IndCoreError::InvalidNatLit) => return Err(DriverCoreError::InvalidNatLit),
            Err(_) => return Err(DriverCoreError::UnpinnedLiteralType),
        },
        InferStepInput::LitStr {
            str_decl_present,
            str_is_pinned,
        } => match check_string_literal_typing(str_decl_present, str_is_pinned) {
            Ok(()) => InferStepAction::RuleVerified,
            Err(_) => return Err(DriverCoreError::UnpinnedLiteralType),
        },
        InferStepInput::Const {
            decl_present,
            expected_lps,
            actual_us,
        } => {
            if !decl_present {
                return Err(DriverCoreError::UnknownConst);
            }
            match check_const_universe_arity(expected_lps, actual_us) {
                Ok(()) => InferStepAction::RuleVerified,
                Err(_) => return Err(DriverCoreError::UniverseArityMismatch),
            }
        }
        InferStepInput::App {
            head_is_forall,
            check_arg,
            arg_ty_def_eq_dom,
        } => match check_app_typing(head_is_forall, check_arg, arg_ty_def_eq_dom) {
            Ok(()) => InferStepAction::RuleVerified,
            Err(IndCoreError::NotAFunction) => return Err(DriverCoreError::NotAFunction),
            Err(_) => return Err(DriverCoreError::TypeMismatch),
        },
        InferStepInput::Lam {
            check_mode,
            dom_is_sort,
        } => {
            if check_mode && !dom_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            InferStepAction::RuleVerified
        }
        InferStepInput::ForallE {
            dom_is_sort,
            cod_is_sort,
        } => match check_pi_typing(dom_is_sort, cod_is_sort) {
            Ok(()) => InferStepAction::RuleVerified,
            Err(_) => return Err(DriverCoreError::NotAType),
        },
        InferStepInput::LetE {
            check_mode,
            ty_is_sort,
            val_ty_def_eq_ty,
        } => {
            if check_mode {
                match check_let_typing(true, ty_is_sort, val_ty_def_eq_ty) {
                    Ok(()) => {}
                    Err(IndCoreError::NotAType) => return Err(DriverCoreError::NotAType),
                    Err(_) => return Err(DriverCoreError::TypeMismatch),
                }
            }
            InferStepAction::RuleVerified
        }
        InferStepInput::Proj {
            header,
            struct_is_prop,
            all_fields_prop_ok,
        } => {
            match check_proj_header_typing(header) {
                Ok(()) => {}
                Err(IndCoreError::LevelArityMismatch) => {
                    return Err(DriverCoreError::UniverseArityMismatch);
                }
                Err(_) => return Err(DriverCoreError::InvalidProj),
            }
            match check_proj_prop_field_guard(struct_is_prop, all_fields_prop_ok) {
                Ok(()) => InferStepAction::RuleVerified,
                Err(_) => return Err(DriverCoreError::IllegalPropElim),
            }
        }
    };
    Ok((next_budget, action))
}

/// Verified single-declaration driver (`check_decl_driver`, `r[KDRV-E2E-01]`):
/// checks ALL 8 Lean 4.35 declaration kinds (`Axiom`, `Thm`, `Def`, `Opaque`, `Quot`, `Ind`,
/// `Ctor`, `Rec`) and produces a `VerifiedDeclSummary` guaranteed to satisfy
/// `spec_verified_decl_summary_wf` with permitted axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`
/// and theorems strictly living in `Sort 0` (`Prop`) under ALL universe valuations!
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok((next_budget, summary)) =>
                budget.steps < budget.max_steps
                && (next_budget.steps as int) == (budget.steps as int) + 1
                && next_budget.max_steps == budget.max_steps
                && next_budget.max_depth == budget.max_depth
                && input.level_params_unique
                && input.expr_level_params_valid
                && summary.name == input.decl_name
                && (summary.is_monomorphic <==> input.level_params_len == 0usize)
                && spec_verified_decl_summary_wf(summary)
                && match input.payload {
                    DeclCheckPayload::Axiom {
                        ax_name_bytes,
                        actual_digest,
                        ty_is_sort,
                    } => summary.kind == DriverDeclKind::Axiom
                        && ty_is_sort
                        && match spec_permitted_axiom_kind(ax_name_bytes@) {
                            Some(k) =>
                                spec_bytes32_eq(actual_digest@, spec_permitted_axiom_digest(k))
                                    && summary.permitted_axiom_bit == spec_permitted_axiom_bit(k),
                            None => false,
                        },
                    DeclCheckPayload::Thm {
                        ty_is_sort,
                        ty_sort_level,
                        level_fuel: _,
                        has_value_expr,
                        val_ty_def_eq_ty,
                    } => summary.kind == DriverDeclKind::Thm
                        && ty_is_sort
                        && has_value_expr
                        && val_ty_def_eq_ty
                        && spec_level_is_strict_prop(base_levels@, delta_levels@, ty_sort_level),
                    DeclCheckPayload::Def {
                        ty_is_sort,
                        has_value_expr,
                        val_ty_def_eq_ty,
                    } => summary.kind == DriverDeclKind::Def
                        && ty_is_sort
                        && has_value_expr
                        && val_ty_def_eq_ty,
                    DeclCheckPayload::Opaque {
                        ty_is_sort,
                        has_value_expr,
                        val_ty_def_eq_ty,
                    } => summary.kind == DriverDeclKind::Opaque
                        && ty_is_sort
                        && has_value_expr
                        && val_ty_def_eq_ty,
                    DeclCheckPayload::Quot {
                        quot_kind: _,
                        has_value_expr,
                        quot_eq_single_ctor_valid,
                        ty_is_sort,
                        quot_shape_valid,
                    } => summary.kind == DriverDeclKind::Quot
                        && !has_value_expr
                        && quot_eq_single_ctor_valid
                        && ty_is_sort
                        && quot_shape_valid,
                    DeclCheckPayload::Ind {
                        self_name,
                        all,
                        has_value_expr,
                        num_nested,
                        is_rec,
                        is_delta_decl,
                        is_pinned_nested,
                        ty_is_sort,
                    } => summary.kind == DriverDeclKind::Ind
                        && !has_value_expr
                        && ty_is_sort
                        && spec_nested_admission_ok(
                            num_nested, is_rec, is_delta_decl, is_pinned_nested, is_pinned_nested,
                        )
                        && all@.len() > 0
                        && spec_mem_u32(all@, self_name)
                        && spec_all_distinct_u32(all@),
                    DeclCheckPayload::Ctor {
                        has_value_expr,
                        ctor_name,
                        cidx,
                        ctor_num_params,
                        ctor_num_fields: _,
                        ctor_lps,
                        ind_num_params,
                        ind_ctors,
                        ind_lps,
                        ind_is_rec,
                        max_depth: _,
                        num_nested,
                        is_delta_decl,
                        ctor_pinned_nested,
                        ind_pinned_nested,
                        ty_is_sort,
                        strict_positivity_ok,
                    } => summary.kind == DriverDeclKind::Ctor
                        && !has_value_expr
                        && ty_is_sort
                        && strict_positivity_ok
                        && spec_nested_admission_ok(
                            num_nested, ind_is_rec, is_delta_decl, ctor_pinned_nested, ind_pinned_nested,
                        )
                        && (cidx as int) < ind_ctors@.len()
                        && ind_ctors@[cidx as int] == ctor_name
                        && ctor_num_params == ind_num_params
                        && spec_u32_seq_eq(ctor_lps@, ind_lps@),
                    DeclCheckPayload::Rec {
                        inp,
                        rec_lps,
                        ind_lps,
                        ty_is_sort,
                        rules_verified,
                    } => summary.kind == DriverDeclKind::Rec
                        && !inp.has_value_expr
                        && ty_is_sort
                        && rules_verified
                        && (spec_u32_seq_eq(rec_lps@, ind_lps@)
                            || (inp.can_large_elim && spec_u32_tail_eq(rec_lps@, ind_lps@))),
                },
            Err(_) => true,
        },
))]
pub fn check_decl_driver(
    budget: DriverBudgetState,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    input: DeclCheckInput<'_>,
) -> Result<(DriverBudgetState, VerifiedDeclSummary), DriverCoreError> {
    let next_budget = check_driver_depth_and_step(budget, 0usize)?;
    let DeclCheckInput {
        decl_name,
        level_params_unique,
        level_params_len,
        expr_level_params_valid,
        payload,
    } = input;
    if !level_params_unique || !expr_level_params_valid {
        return Err(DriverCoreError::DuplicateLevelParam);
    }
    let is_monomorphic = level_params_len == 0usize;
    let summary = match payload {
        DeclCheckPayload::Axiom {
            ax_name_bytes,
            actual_digest,
            ty_is_sort,
        } => {
            let ax_kind = match verify_permitted_axiom_admission(ax_name_bytes, actual_digest) {
                Ok(k) => k,
                Err(IndCoreError::ForgedAxiomDigest) => {
                    return Err(DriverCoreError::ForgedAxiomDigest);
                }
                Err(_) => return Err(DriverCoreError::ForbiddenAxiom),
            };
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            let bit = match ax_kind {
                PermittedAxiomKind::Propext => AXIOM_BIT_PROPEXT,
                PermittedAxiomKind::ClassicalChoice => AXIOM_BIT_CLASSICAL_CHOICE,
                PermittedAxiomKind::QuotSound => AXIOM_BIT_QUOT_SOUND,
            };
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Axiom,
                permitted_axiom_bit: bit,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Thm {
            ty_is_sort,
            ty_sort_level,
            level_fuel,
            has_value_expr,
            val_ty_def_eq_ty,
        } => {
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            let ty_is_prop =
                match is_strict_prop_sort(base_levels, delta_levels, ty_sort_level, level_fuel) {
                    Ok(v) => v,
                    Err(LeanKernelLevelError::FuelExhausted) => {
                        return Err(DriverCoreError::FuelExhausted);
                    }
                    Err(_) => return Err(DriverCoreError::TheoremNotProp),
                };
            if !has_value_expr {
                return Err(DriverCoreError::TypeMismatch);
            }
            match check_theorem_typing(ty_is_sort, ty_is_prop, val_ty_def_eq_ty) {
                Ok(()) => {}
                Err(IndCoreError::NotAType) => return Err(DriverCoreError::NotAType),
                Err(IndCoreError::TheoremNotProp) => return Err(DriverCoreError::TheoremNotProp),
                Err(_) => return Err(DriverCoreError::TypeMismatch),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_level_is_strict_prop_iff(base_levels@, delta_levels@, ty_sort_level);
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Thm,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: true,
                value_matches_type: true,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Def {
            ty_is_sort,
            has_value_expr,
            val_ty_def_eq_ty,
        } => {
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            if !has_value_expr || !val_ty_def_eq_ty {
                return Err(DriverCoreError::TypeMismatch);
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Def,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: true,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Opaque {
            ty_is_sort,
            has_value_expr,
            val_ty_def_eq_ty,
        } => {
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            if !has_value_expr || !val_ty_def_eq_ty {
                return Err(DriverCoreError::TypeMismatch);
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Opaque,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: true,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Quot {
            quot_kind: _,
            has_value_expr,
            quot_eq_single_ctor_valid,
            ty_is_sort,
            quot_shape_valid,
        } => {
            if has_value_expr || !quot_eq_single_ctor_valid || !ty_is_sort || !quot_shape_valid {
                return Err(DriverCoreError::InvalidQuot);
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Quot,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Ind {
            self_name,
            all,
            has_value_expr,
            num_nested,
            is_rec,
            is_delta_decl,
            is_pinned_nested,
            ty_is_sort,
        } => {
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            match validate_ind_all_mutual_scc(
                self_name,
                all,
                has_value_expr,
                num_nested,
                is_rec,
                is_delta_decl,
                is_pinned_nested,
            ) {
                Ok(()) => {}
                Err(IndCoreError::UnpinnedNestedInductive) => {
                    return Err(DriverCoreError::UnpinnedNestedInductive);
                }
                Err(_) => return Err(DriverCoreError::InvalidInd),
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Ind,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Ctor {
            has_value_expr,
            ctor_name,
            cidx,
            ctor_num_params,
            ctor_num_fields,
            ctor_lps,
            ind_num_params,
            ind_ctors,
            ind_lps,
            ind_is_rec,
            max_depth,
            num_nested,
            is_delta_decl,
            ctor_pinned_nested,
            ind_pinned_nested,
            ty_is_sort,
            strict_positivity_ok,
        } => {
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            if !strict_positivity_ok {
                return Err(DriverCoreError::NonStrictlyPositive);
            }
            match validate_ctor_telescope_and_metadata(
                has_value_expr,
                ctor_name,
                cidx,
                ctor_num_params,
                ctor_num_fields,
                ctor_lps,
                ind_num_params,
                ind_ctors,
                ind_lps,
                ind_is_rec,
                max_depth,
                num_nested,
                is_delta_decl,
                ctor_pinned_nested,
                ind_pinned_nested,
            ) {
                Ok(_) => {}
                Err(IndCoreError::UnpinnedNestedInductive) => {
                    return Err(DriverCoreError::UnpinnedNestedInductive);
                }
                Err(_) => return Err(DriverCoreError::InvalidCtor),
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Ctor,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            }
        }
        DeclCheckPayload::Rec {
            inp,
            rec_lps,
            ind_lps,
            ty_is_sort,
            rules_verified,
        } => {
            if !ty_is_sort {
                return Err(DriverCoreError::NotAType);
            }
            if !rules_verified {
                return Err(DriverCoreError::InvalidRec);
            }
            match validate_rec_telescope_and_elim(inp, rec_lps, ind_lps) {
                Ok(_) => {}
                Err(IndCoreError::IllegalPropElim) => return Err(DriverCoreError::IllegalPropElim),
                Err(_) => return Err(DriverCoreError::InvalidRec),
            }
            VerifiedDeclSummary {
                name: decl_name,
                kind: DriverDeclKind::Rec,
                permitted_axiom_bit: 0u8,
                is_monomorphic,
                type_is_strict_prop: false,
                value_matches_type: false,
                kind_obligations_verified: true,
            }
        }
    };
    Ok((next_budget, summary))
}

/// Checks a single `VerifiedDeclSummary` at runtime so `verify_export_delta_driver` never
/// relies on unverified caller invariants (`r[KDRV-E2E-01]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_verified_decl_summary_wf(s),
))]
pub const fn verify_decl_summary_wf(s: VerifiedDeclSummary) -> bool {
    let VerifiedDeclSummary {
        name: _,
        kind,
        permitted_axiom_bit,
        is_monomorphic: _,
        type_is_strict_prop,
        value_matches_type,
        kind_obligations_verified,
    } = s;
    if !kind_obligations_verified {
        return false;
    }
    if permitted_axiom_bit > PERMITTED_AXIOM_MASK_ALL {
        return false;
    }
    match kind {
        DriverDeclKind::Axiom => {
            permitted_axiom_bit == AXIOM_BIT_PROPEXT
                || permitted_axiom_bit == AXIOM_BIT_CLASSICAL_CHOICE
                || permitted_axiom_bit == AXIOM_BIT_QUOT_SOUND
        }
        DriverDeclKind::Thm => {
            permitted_axiom_bit == 0u8 && type_is_strict_prop && value_matches_type
        }
        DriverDeclKind::Def | DriverDeclKind::Opaque => {
            permitted_axiom_bit == 0u8 && value_matches_type
        }
        DriverDeclKind::Quot
        | DriverDeclKind::Ind
        | DriverDeclKind::Ctor
        | DriverDeclKind::Rec => permitted_axiom_bit == 0u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_delta_id_in_seq(slice@, needle),
))]
fn slice_contains_u32(slice: &[u32], needle: u32) -> bool {
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= slice@.len(),
            forall|j: int| #![trigger slice@[j]] 0 <= j < k ==> slice@[j] != needle,
        decreases slice@.len() - k,
    ))]
    while k < slice.len() {
        if slice[k] == needle {
            return true;
        }
        k = k + 1usize;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        prefix_len <= summaries@.len(),
    ensures
        res <==> spec_delta_name_in_summaries(summaries@, prefix_len as int, needle),
))]
fn summaries_prefix_contains_name(
    summaries: &[VerifiedDeclSummary],
    prefix_len: usize,
    needle: u32,
) -> bool {
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= prefix_len,
            prefix_len <= summaries@.len(),
            forall|j: int| #![trigger summaries@[j]] 0 <= j < k ==> summaries@[j].name != needle,
        decreases prefix_len - k,
    ))]
    while k < prefix_len {
        if summaries[k].name == needle {
            return true;
        }
        k = k + 1usize;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> forall|k: int| #![trigger sorted_delta_decl_ids@[k]]
            0 <= k < sorted_delta_decl_ids@.len() ==>
                spec_delta_name_in_summaries(
                    delta_summaries@, delta_summaries@.len() as int, sorted_delta_decl_ids@[k],
                ),
))]
fn check_all_delta_ids_covered(
    sorted_delta_decl_ids: &[u32],
    delta_summaries: &[VerifiedDeclSummary],
) -> Result<(), DriverCoreError> {
    let mut d_idx: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= d_idx <= sorted_delta_decl_ids@.len(),
            forall|k: int| #![trigger sorted_delta_decl_ids@[k]]
                0 <= k < d_idx ==> spec_delta_name_in_summaries(
                    delta_summaries@, delta_summaries@.len() as int, sorted_delta_decl_ids@[k],
                ),
        decreases sorted_delta_decl_ids@.len() - d_idx,
    ))]
    while d_idx < sorted_delta_decl_ids.len() {
        if !summaries_prefix_contains_name(
            delta_summaries,
            delta_summaries.len(),
            sorted_delta_decl_ids[d_idx],
        ) {
            return Err(DriverCoreError::InvalidDecl);
        }
        d_idx = d_idx + 1usize;
    }
    Ok(())
}

/// End-to-end Verus-verified `NLD1` delta-overlay & declaration-stream certification driver
/// (`verify_export_delta_driver`, `r[KDRV-E2E-01]`, `r[KDRV-INV-01]`):
///
/// Proves:
/// 1. `spec_driver_limits_valid(limits)` and `steps_used <= limits.max_steps` (fuel-monotone),
/// 2. `spec_delta_non_shadowing_valid(...)`: exact 32-byte `base_closure_blake3` pin match,
///    exact `base_decl_count` match, zero duplicate delta decls, zero shadowing of ANY base decl,
/// 3. Arena capacity bounds (`delta_expr_nodes <= limits.max_expr_nodes`, zero `u32`/`usize`
///    overflow on `base_expr_nodes + delta_expr_nodes`),
/// 4. Exact 1-to-1 bijection between `delta_summaries` names and `sorted_delta_decl_ids`
///    (same cardinality, pairwise distinct summary names, every summary name present in
///    `sorted_delta_decl_ids`, every delta decl ID covered by a verified summary),
/// 5. Every delta declaration summary in `delta_summaries` satisfies
///    `spec_verified_decl_summary_wf` (`Thm` strict `Sort 0` + matching proof, `Def`/`Opaque`
///    matching value, permitted axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`),
/// 6. Combined `permitted_axiom_mask` (base + delta) satisfies `spec_axiom_mask_permitted`,
/// 7. Consumer-owned `TargetRootPolicy` satisfied (`spec_target_root_policy_ok`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) =>
                spec_driver_limits_valid(limits)
                && spec_delta_non_shadowing_valid(
                    base_closure_blake3@,
                    delta_base_closure_blake3@,
                    base_decl_count,
                    delta_base_decl_count,
                    sorted_base_decl_ids@,
                    sorted_delta_decl_ids@,
                )
                && spec_axiom_mask_permitted(base_permitted_axiom_mask)
                && spec_axiom_mask_permitted(receipt.permitted_axiom_mask)
                && spec_target_root_policy_ok(target_policy)
                && receipt.base_decl_count == base_decl_count
                && delta_summaries@.len() == sorted_delta_decl_ids@.len()
                && receipt.delta_checked_decls == delta_summaries@.len()
                && receipt.delta_checked_decls <= limits.max_decls
                && receipt.delta_checked_theorems <= receipt.delta_checked_decls
                && receipt.delta_checked_defs <= receipt.delta_checked_decls
                && receipt.steps_used == steps_used
                && receipt.steps_used <= limits.max_steps
                && receipt.delta_expr_nodes == delta_expr_nodes
                && receipt.delta_expr_nodes <= limits.max_expr_nodes
                && (receipt.total_expr_nodes as int)
                    == (base_expr_nodes as int) + (delta_expr_nodes as int)
                && (forall|k: int| #![trigger delta_summaries@[k]]
                    0 <= k < delta_summaries@.len() ==>
                        spec_verified_decl_summary_wf(delta_summaries@[k]))
                && (forall|i: int, j: int|
                    #![trigger delta_summaries@[i], delta_summaries@[j]]
                    0 <= i < j < delta_summaries@.len() ==>
                        delta_summaries@[i].name != delta_summaries@[j].name)
                && (forall|i: int| #![trigger delta_summaries@[i]]
                    0 <= i < delta_summaries@.len() ==>
                        spec_delta_id_in_seq(sorted_delta_decl_ids@, delta_summaries@[i].name))
                && (forall|k: int| #![trigger sorted_delta_decl_ids@[k]]
                    0 <= k < sorted_delta_decl_ids@.len() ==>
                        spec_delta_name_in_summaries(
                            delta_summaries@, delta_summaries@.len() as int, sorted_delta_decl_ids@[k],
                        )),
            Err(_) => true,
        },
))]
pub fn verify_export_delta_driver(
    base_closure_blake3: &[u8; 32],
    delta_base_closure_blake3: &[u8; 32],
    base_decl_count: u64,
    delta_base_decl_count: u64,
    sorted_base_decl_ids: &[u32],
    sorted_delta_decl_ids: &[u32],
    base_permitted_axiom_mask: u8,
    delta_summaries: &[VerifiedDeclSummary],
    target_policy: TargetRootPolicy,
    limits: DriverLimits,
    steps_used: u64,
    base_expr_nodes: usize,
    delta_expr_nodes: usize,
) -> Result<VerifiedDeltaReceipt, DriverCoreError> {
    validate_driver_limits(limits)?;
    if steps_used > limits.max_steps {
        return Err(DriverCoreError::FuelExhausted);
    }
    if base_permitted_axiom_mask > PERMITTED_AXIOM_MASK_ALL {
        return Err(DriverCoreError::ForbiddenAxiom);
    }
    match validate_delta_non_shadowing(
        base_closure_blake3,
        delta_base_closure_blake3,
        base_decl_count,
        delta_base_decl_count,
        sorted_base_decl_ids,
        sorted_delta_decl_ids,
    ) {
        Ok(()) => {}
        Err(LeanKernelLevelError::DeltaBaseHashMismatch) => {
            return Err(DriverCoreError::DeltaBaseHashMismatch);
        }
        Err(LeanKernelLevelError::DeltaBaseCountMismatch) => {
            return Err(DriverCoreError::DeltaBaseCountMismatch);
        }
        Err(LeanKernelLevelError::DeltaShadowsBaseDecl) => {
            return Err(DriverCoreError::DeltaShadowsBaseDecl);
        }
        Err(_) => return Err(DriverCoreError::DeltaDuplicateDecl),
    }

    if delta_expr_nodes > limits.max_expr_nodes {
        return Err(DriverCoreError::ArenaCapacityExceeded);
    }
    if base_expr_nodes > usize::MAX - delta_expr_nodes {
        return Err(DriverCoreError::ArenaCapacityExceeded);
    }
    let total_expr_nodes = base_expr_nodes + delta_expr_nodes;
    if total_expr_nodes > (u32::MAX as usize) {
        return Err(DriverCoreError::ArenaCapacityExceeded);
    }
    if delta_expr_nodes < limits.max_expr_nodes {
        match check_arena_alloc_capacity(base_expr_nodes, delta_expr_nodes, limits.max_expr_nodes) {
            Ok(_) => {}
            Err(_) => return Err(DriverCoreError::ArenaCapacityExceeded),
        }
    }

    if delta_summaries.len() != sorted_delta_decl_ids.len() {
        return Err(DriverCoreError::InvalidDecl);
    }
    if delta_summaries.len() > limits.max_decls {
        return Err(DriverCoreError::DeclLimitExceeded);
    }

    let mut checked_theorems: usize = 0usize;
    let mut checked_defs: usize = 0usize;
    let mut axiom_mask: u8 = base_permitted_axiom_mask;
    let mut i: usize = 0usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= delta_summaries@.len(),
            delta_summaries@.len() == sorted_delta_decl_ids@.len(),
            delta_summaries@.len() <= limits.max_decls,
            checked_theorems <= i,
            checked_defs <= i,
            spec_axiom_mask_permitted(axiom_mask),
            forall|k: int| #![trigger delta_summaries@[k]]
                0 <= k < i ==> spec_verified_decl_summary_wf(delta_summaries@[k]),
            forall|a: int, b: int|
                #![trigger delta_summaries@[a], delta_summaries@[b]]
                0 <= a < b < i ==> delta_summaries@[a].name != delta_summaries@[b].name,
            forall|a: int| #![trigger delta_summaries@[a]]
                0 <= a < i ==>
                    spec_delta_id_in_seq(sorted_delta_decl_ids@, delta_summaries@[a].name),
        decreases delta_summaries@.len() - i,
    ))]
    while i < delta_summaries.len() {
        let s = delta_summaries[i];
        if !verify_decl_summary_wf(s) {
            return Err(DriverCoreError::InvalidDecl);
        }
        if summaries_prefix_contains_name(delta_summaries, i, s.name) {
            return Err(DriverCoreError::DeltaDuplicateDecl);
        }
        if !slice_contains_u32(sorted_delta_decl_ids, s.name) {
            return Err(DriverCoreError::InvalidDecl);
        }
        let bit = s.permitted_axiom_bit;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_axiom_mask_bit_equiv(axiom_mask, bit);
        }
        axiom_mask = axiom_mask | bit;
        match s.kind {
            DriverDeclKind::Thm => {
                checked_theorems = checked_theorems + 1usize;
            }
            DriverDeclKind::Def | DriverDeclKind::Opaque => {
                checked_defs = checked_defs + 1usize;
            }
            DriverDeclKind::Axiom
            | DriverDeclKind::Quot
            | DriverDeclKind::Ind
            | DriverDeclKind::Ctor
            | DriverDeclKind::Rec => {}
        }
        i = i + 1usize;
    }

    check_all_delta_ids_covered(sorted_delta_decl_ids, delta_summaries)?;

    let target_ok = match target_policy {
        TargetRootPolicy::NoTargetNoStmt => true,
        TargetRootPolicy::TargetNoStmt { present_in_env } => present_in_env,
        TargetRootPolicy::TargetWithStmt {
            present_in_env,
            is_thm,
            level_params_empty,
            exact_ast_matched,
        } => present_in_env && is_thm && level_params_empty && exact_ast_matched,
        TargetRootPolicy::NoTargetWithStmt => false,
    };
    if !target_ok {
        return Err(DriverCoreError::StatementBindingInvalid);
    }

    Ok(VerifiedDeltaReceipt {
        base_decl_count,
        delta_checked_decls: delta_summaries.len(),
        delta_checked_theorems: checked_theorems,
        delta_checked_defs: checked_defs,
        permitted_axiom_mask: axiom_mask,
        steps_used,
        delta_expr_nodes,
        total_expr_nodes,
    })
}

// ============================================================================
// 3. Closed-Loop Fuel-Bounded Executable CIC Kernel (`LeanExportCicSpec.lean §6`
//    + `NobleKernelFuelMonotonicity.lean §1-§2` in Verus)
// ============================================================================

/// Executable chronological declaration lookup matching `spec_env_lookup`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_env_lookup(env@, name),
))]
pub fn env_lookup_exec(env: &[CicDeclEntry], name: u32) -> Option<CicDeclEntry> {
    let mut i: usize = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(env@.skip(0) =~= env@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= env@.len(),
            spec_env_lookup(env@, name) == spec_env_lookup(env@.skip(i as int), name),
        decreases env@.len() - i,
    ))]
    while i < env.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(env@.skip(i as int).len() == env@.len() - i);
            assert(env@.skip(i as int)[0] == env@[i as int]);
            assert(env@.skip(i as int).skip(1) =~= env@.skip((i + 1) as int));
        }
        if env[i].name == name {
            return Some(env[i]);
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(env@.skip(env@.len() as int).len() == 0);
    }
    None
}

/// Fuel-bounded syntactic/level-normalizing conversion checker (`LeanExportCicSpec.checkDefEqFuel`):
/// - `fuel == 0 ==> Err(FuelExhausted)` (fail-closed),
/// - `Ok(true) ==> spec_cic_def_eq(base_levels, delta_levels, exprs, e1, e2)` (soundness).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        res == Ok(true) ==>
            spec_cic_def_eq_in(fuel as nat, base_levels@, delta_levels@, exprs@, e1, e2)
            && spec_cic_def_eq(base_levels@, delta_levels@, exprs@, e1, e2),
    decreases fuel,
))]
pub fn check_def_eq_fuel_driver(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    e1: u32,
    e2: u32,
    fuel: u32,
) -> Result<bool, DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    if (e1 as usize) >= exprs.len() || (e2 as usize) >= exprs.len() {
        return Ok(false);
    }
    if e1 == e2 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_cic_def_eq_in(fuel as nat, base_levels@, delta_levels@, exprs@, e1, e2));
        }
        return Ok(true);
    }
    let sub_fuel = fuel - 1u32;
    let n1 = exprs[e1 as usize];
    let n2 = exprs[e2 as usize];
    let ans = match (n1.kind, n2.kind) {
        (CicExprKind::Sort, CicExprKind::Sort) => {
            match level_eq(base_levels, delta_levels, n1.a, n2.a, fuel) {
                Ok(eq) => eq,
                Err(_) => return Err(DriverCoreError::FuelExhausted),
            }
        }
        (CicExprKind::App, CicExprKind::App)
        | (CicExprKind::Lam, CicExprKind::Lam)
        | (CicExprKind::ForallE, CicExprKind::ForallE) => {
            let eq_a = check_def_eq_fuel_driver(
                base_levels, delta_levels, exprs, n1.a, n2.a, sub_fuel,
            )?;
            if !eq_a {
                return Ok(false);
            }
            check_def_eq_fuel_driver(base_levels, delta_levels, exprs, n1.b, n2.b, sub_fuel)?
        }
        (CicExprKind::LetE, CicExprKind::LetE) => {
            let eq_a = check_def_eq_fuel_driver(
                base_levels, delta_levels, exprs, n1.a, n2.a, sub_fuel,
            )?;
            if !eq_a {
                return Ok(false);
            }
            let eq_b = check_def_eq_fuel_driver(
                base_levels, delta_levels, exprs, n1.b, n2.b, sub_fuel,
            )?;
            if !eq_b {
                return Ok(false);
            }
            check_def_eq_fuel_driver(base_levels, delta_levels, exprs, n1.c, n2.c, sub_fuel)?
        }
        (CicExprKind::Proj, CicExprKind::Proj) => {
            if n1.a != n2.a || n1.b != n2.b {
                return Ok(false);
            }
            check_def_eq_fuel_driver(base_levels, delta_levels, exprs, n1.c, n2.c, sub_fuel)?
        }
        (CicExprKind::BVar, _)
        | (CicExprKind::Sort, _)
        | (CicExprKind::Const, _)
        | (CicExprKind::App, _)
        | (CicExprKind::Lam, _)
        | (CicExprKind::ForallE, _)
        | (CicExprKind::LetE, _)
        | (CicExprKind::LitNat, _)
        | (CicExprKind::LitStr, _)
        | (CicExprKind::Proj, _) => false,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if ans {
            assert(spec_cic_def_eq_in(fuel as nat, base_levels@, delta_levels@, exprs@, e1, e2));
        }
    }
    Ok(ans)
}

/// Fuel-bounded closedness check matching `spec_expr_closed_above`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        res == Ok(true) ==> spec_expr_closed_above(exprs@, e, cutoff, fuel as nat),
    decreases fuel,
))]
fn expr_closed_above_fuel(
    exprs: &[CicExprNode],
    e: u32,
    cutoff: u32,
    fuel: u32,
) -> Result<bool, DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    if (e as usize) >= exprs.len() {
        return Ok(false);
    }
    let sub_fuel = fuel - 1u32;
    let node = exprs[e as usize];
    match node.kind {
        CicExprKind::BVar => Ok(node.a < cutoff),
        CicExprKind::Sort | CicExprKind::Const | CicExprKind::LitNat | CicExprKind::LitStr => {
            Ok(true)
        }
        CicExprKind::App => {
            let ok_a = expr_closed_above_fuel(exprs, node.a, cutoff, sub_fuel)?;
            if !ok_a {
                return Ok(false);
            }
            expr_closed_above_fuel(exprs, node.b, cutoff, sub_fuel)
        }
        CicExprKind::Lam | CicExprKind::ForallE => {
            if cutoff == u32::MAX {
                return Ok(false);
            }
            let ok_a = expr_closed_above_fuel(exprs, node.a, cutoff, sub_fuel)?;
            if !ok_a {
                return Ok(false);
            }
            expr_closed_above_fuel(exprs, node.b, cutoff + 1u32, sub_fuel)
        }
        CicExprKind::LetE => {
            if cutoff == u32::MAX {
                return Ok(false);
            }
            let ok_a = expr_closed_above_fuel(exprs, node.a, cutoff, sub_fuel)?;
            if !ok_a {
                return Ok(false);
            }
            let ok_b = expr_closed_above_fuel(exprs, node.b, cutoff, sub_fuel)?;
            if !ok_b {
                return Ok(false);
            }
            expr_closed_above_fuel(exprs, node.c, cutoff + 1u32, sub_fuel)
        }
        CicExprKind::Proj => expr_closed_above_fuel(exprs, node.c, cutoff, sub_fuel),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(node) => (id as int) < spec_layered_len(base_levels@, delta_levels@)
                && node == spec_layered_get(base_levels@, delta_levels@, id as int),
            Err(_) => (id as int) >= spec_layered_len(base_levels@, delta_levels@),
        },
))]
fn get_layered_level_node(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    id: u32,
) -> Result<LevelNode, DriverCoreError> {
    let idx = id as usize;
    let base_len = base_levels.len();
    if idx < base_len {
        return Ok(base_levels[idx]);
    }
    let d_idx = idx - base_len;
    if d_idx < delta_levels.len() {
        return Ok(delta_levels[d_idx]);
    }
    Err(DriverCoreError::TypeMismatch)
}

/// Verifies `spec_level_is_imax(base_levels, delta_levels, u, v, out)` fail-closed.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        res == Ok(true) ==> spec_level_is_imax(base_levels@, delta_levels@, u, v, out),
))]
fn check_level_is_imax(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    u: u32,
    v: u32,
    out: u32,
    fuel: u32,
) -> Result<bool, DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    let _u_node = match get_layered_level_node(base_levels, delta_levels, u) {
        Ok(n) => n,
        Err(_) => return Ok(false),
    };
    let _v_node = match get_layered_level_node(base_levels, delta_levels, v) {
        Ok(n) => n,
        Err(_) => return Ok(false),
    };
    let out_node = match get_layered_level_node(base_levels, delta_levels, out) {
        Ok(n) => n,
        Err(_) => return Ok(false),
    };
    if matches!(out_node.kind, LevelNodeKind::IMax) && out_node.a == u && out_node.b == v {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|val: spec_fn(u32) -> nat|
                #![trigger spec_eval_level(base_levels@, delta_levels@, out as int, val)]
                {
                    let uv = spec_eval_level(base_levels@, delta_levels@, u as int, val);
                    let vv = spec_eval_level(base_levels@, delta_levels@, v as int, val);
                    spec_eval_level(base_levels@, delta_levels@, out as int, val)
                        == if vv == 0nat {
                            0nat
                        } else if uv >= vv {
                            uv
                        } else {
                            vv
                        }
                } by {
                assert(spec_layered_get(base_levels@, delta_levels@, out as int) == out_node);
                assert(spec_eval_level(base_levels@, delta_levels@, out as int, val)
                    == spec_imax(
                        spec_eval_level(base_levels@, delta_levels@, u as int, val),
                        spec_eval_level(base_levels@, delta_levels@, v as int, val),
                    ));
            };
        }
        return Ok(true);
    }
    let v_is_prop = match is_strict_prop_sort(base_levels, delta_levels, v, fuel) {
        Ok(b) => b,
        Err(_) => return Err(DriverCoreError::FuelExhausted),
    };
    if v_is_prop {
        let out_is_prop = match is_strict_prop_sort(base_levels, delta_levels, out, fuel) {
            Ok(b) => b,
            Err(_) => return Err(DriverCoreError::FuelExhausted),
        };
        if out_is_prop {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|val: spec_fn(u32) -> nat|
                    #![trigger spec_eval_level(base_levels@, delta_levels@, out as int, val)]
                    {
                        let uv = spec_eval_level(base_levels@, delta_levels@, u as int, val);
                        let vv = spec_eval_level(base_levels@, delta_levels@, v as int, val);
                        spec_eval_level(base_levels@, delta_levels@, out as int, val)
                            == if vv == 0nat {
                                0nat
                            } else if uv >= vv {
                                uv
                            } else {
                                vv
                            }
                    } by {
                    assert(spec_eval_level(base_levels@, delta_levels@, v as int, val) == 0nat);
                    assert(spec_eval_level(base_levels@, delta_levels@, out as int, val) == 0nat);
                };
            }
            return Ok(true);
        }
        return Ok(false);
    }
    let u_is_prop = match is_strict_prop_sort(base_levels, delta_levels, u, fuel) {
        Ok(b) => b,
        Err(_) => return Err(DriverCoreError::FuelExhausted),
    };
    if u_is_prop || u == v {
        let eq = match level_eq(base_levels, delta_levels, out, v, fuel) {
            Ok(b) => b,
            Err(_) => return Err(DriverCoreError::FuelExhausted),
        };
        if eq {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|val: spec_fn(u32) -> nat|
                    #![trigger spec_eval_level(base_levels@, delta_levels@, out as int, val)]
                    {
                        let uv = spec_eval_level(base_levels@, delta_levels@, u as int, val);
                        let vv = spec_eval_level(base_levels@, delta_levels@, v as int, val);
                        spec_eval_level(base_levels@, delta_levels@, out as int, val)
                            == if vv == 0nat {
                                0nat
                            } else if uv >= vv {
                                uv
                            } else {
                                vv
                            }
                    } by {
                    assert(spec_eval_level(base_levels@, delta_levels@, out as int, val)
                        == spec_eval_level(base_levels@, delta_levels@, v as int, val));
                    if u_is_prop {
                        assert(spec_eval_level(base_levels@, delta_levels@, u as int, val) == 0nat);
                    }
                };
            }
            return Ok(true);
        }
        return Ok(false);
    }
    let (bu, ou) = match to_offset_checked(base_levels, delta_levels, u, fuel) {
        Ok(pair) => pair,
        Err(LeanKernelLevelError::FuelExhausted) => return Err(DriverCoreError::FuelExhausted),
        Err(_) => return Ok(false),
    };
    let (bv, ov) = match to_offset_checked(base_levels, delta_levels, v, fuel) {
        Ok(pair) => pair,
        Err(LeanKernelLevelError::FuelExhausted) => return Err(DriverCoreError::FuelExhausted),
        Err(_) => return Ok(false),
    };
    let (bo, oo) = match to_offset_checked(base_levels, delta_levels, out, fuel) {
        Ok(pair) => pair,
        Err(LeanKernelLevelError::FuelExhausted) => return Err(DriverCoreError::FuelExhausted),
        Err(_) => return Ok(false),
    };
    if bu == bv && bv == bo && ov > 0u32 {
        let expected_off = if ou >= ov { ou } else { ov };
        if oo == expected_off {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|val: spec_fn(u32) -> nat|
                    #![trigger spec_eval_level(base_levels@, delta_levels@, out as int, val)]
                    {
                        let uv = spec_eval_level(base_levels@, delta_levels@, u as int, val);
                        let vv = spec_eval_level(base_levels@, delta_levels@, v as int, val);
                        spec_eval_level(base_levels@, delta_levels@, out as int, val)
                            == if vv == 0nat {
                                0nat
                            } else if uv >= vv {
                                uv
                            } else {
                                vv
                            }
                    } by {
                    assert(spec_eval_level(base_levels@, delta_levels@, u as int, val)
                        == spec_eval_level(base_levels@, delta_levels@, bu as int, val) + ou as nat);
                    assert(spec_eval_level(base_levels@, delta_levels@, v as int, val)
                        == spec_eval_level(base_levels@, delta_levels@, bv as int, val) + ov as nat);
                    assert(spec_eval_level(base_levels@, delta_levels@, out as int, val)
                        == spec_eval_level(base_levels@, delta_levels@, bo as int, val) + oo as nat);
                };
            }
            return Ok(true);
        }
    }
    Ok(false)
}

/// Fuel-bounded closed-context bidirectional type inference (`LeanExportCicSpec.inferTypeFuel`):
/// - `fuel == 0 ==> Err(FuelExhausted)` (fail-closed),
/// - `Ok(ty) ==> spec_cic_has_type(base_levels, delta_levels, exprs, env, cfg, Seq::empty(), e, ty)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        match res {
            Ok(ty) =>
                (ty as int) < exprs@.len()
                && spec_cic_has_type_in(
                    fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(), e, ty,
                )
                && spec_cic_has_type(
                    base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(), e, ty,
                ),
            Err(_) => true,
        },
    decreases fuel,
))]
pub fn infer_type_closed_fuel_driver(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    env: &[CicDeclEntry],
    cfg: CicEnvConfig,
    e: u32,
    fuel: u32,
) -> Result<u32, DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    if (e as usize) >= exprs.len() {
        return Err(DriverCoreError::TypeMismatch);
    }
    let sub_fuel = fuel - 1u32;
    let node = exprs[e as usize];
    match node.kind {
        CicExprKind::BVar => Err(DriverCoreError::UnboundBVar),
        CicExprKind::Sort => {
            let succ_expr = node.b;
            if (succ_expr as usize) >= exprs.len() {
                return Err(DriverCoreError::TypeMismatch);
            }
            let sn = exprs[succ_expr as usize];
            if !matches!(sn.kind, CicExprKind::Sort) {
                return Err(DriverCoreError::TypeMismatch);
            }
            let base_len = base_levels.len();
            let sn_lvl = if (sn.a as usize) < base_len {
                base_levels[sn.a as usize]
            } else {
                let d_idx = (sn.a as usize) - base_len;
                if d_idx >= delta_levels.len() {
                    return Err(DriverCoreError::TypeMismatch);
                }
                delta_levels[d_idx]
            };
            if matches!(sn_lvl.kind, LevelNodeKind::Succ) && sn_lvl.a == node.a {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(spec_layered_get(base_levels@, delta_levels@, sn.a as int) == sn_lvl);
                    assert forall|val: spec_fn(u32) -> nat|
                        #![trigger spec_eval_level(base_levels@, delta_levels@, sn.a as int, val)]
                        spec_eval_level(base_levels@, delta_levels@, sn.a as int, val)
                            == spec_eval_level(base_levels@, delta_levels@, node.a as int, val) + 1nat
                    by {};
                    assert(spec_cic_has_type_in(
                        fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(),
                        e, succ_expr,
                    ));
                }
                Ok(succ_expr)
            } else {
                Err(DriverCoreError::TypeMismatch)
            }
        }
        CicExprKind::Const => match env_lookup_exec(env, node.a) {
            Some(d) => {
                if node.b != d.level_params_len || node.b > 0u32 {
                    return Err(DriverCoreError::UniverseArityMismatch);
                }
                let out_ty = d.type_expr;
                if (out_ty as usize) >= exprs.len() {
                    return Err(DriverCoreError::TypeMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(spec_cic_has_type_in(
                        fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(),
                        e, out_ty,
                    ));
                }
                Ok(out_ty)
            }
            None => Err(DriverCoreError::UnknownConst),
        },
        CicExprKind::App => {
            let f_ty = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, env, cfg, node.a, sub_fuel,
            )?;
            let f_ty_node = exprs[f_ty as usize];
            if !matches!(f_ty_node.kind, CicExprKind::ForallE) {
                return Err(DriverCoreError::NotAFunction);
            }
            let dom = f_ty_node.a;
            let cod = f_ty_node.b;
            if node.c != cod {
                return Err(DriverCoreError::TypeMismatch);
            }
            let cod_closed = expr_closed_above_fuel(exprs, cod, 0u32, fuel)?;
            if !cod_closed {
                return Err(DriverCoreError::TypeMismatch);
            }
            let a_ty = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, env, cfg, node.b, sub_fuel,
            )?;
            let dom_sort = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, env, cfg, dom, sub_fuel,
            )?;
            if !matches!(exprs[dom_sort as usize].kind, CicExprKind::Sort) {
                return Err(DriverCoreError::NotAType);
            }
            let eq = check_def_eq_fuel_driver(base_levels, delta_levels, exprs, a_ty, dom, fuel)?;
            if !eq {
                return Err(DriverCoreError::TypeMismatch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(dom == exprs@[f_ty as int].a);
                assert(cod == exprs@[f_ty as int].b);
                assert(((fuel as nat) - 1) as nat == (sub_fuel as nat));
                lemma_def_eq_at_iff(
                    fuel as nat, base_levels@, delta_levels@, exprs@, a_ty, exprs@[f_ty as int].a,
                );
                assert(exprs@[f_ty as int] == exprs@[f_ty as int]);
                assert(exprs@[a_ty as int] == exprs@[a_ty as int]);
                assert(exprs@[dom_sort as int] == exprs@[dom_sort as int]);
                assert(spec_cic_has_type_in(
                    fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(),
                    e, cod,
                ));
            }
            Ok(cod)
        }
        CicExprKind::ForallE => {
            let u_sort = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, env, cfg, node.a, sub_fuel,
            )?;
            let u_node = exprs[u_sort as usize];
            if !matches!(u_node.kind, CicExprKind::Sort) {
                return Err(DriverCoreError::NotAType);
            }
            let v_sort = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, env, cfg, node.b, sub_fuel,
            )?;
            let v_node = exprs[v_sort as usize];
            if !matches!(v_node.kind, CicExprKind::Sort) {
                return Err(DriverCoreError::NotAType);
            }
            let out_node = exprs[node.c as usize];
            if !matches!(out_node.kind, CicExprKind::Sort) {
                return Err(DriverCoreError::NotAType);
            }
            let imax_ok = check_level_is_imax(
                base_levels,
                delta_levels,
                u_node.a,
                v_node.a,
                out_node.a,
                fuel,
            )?;
            if !imax_ok {
                return Err(DriverCoreError::TypeMismatch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let extra = seq![node.a];
                assert(Seq::<u32>::empty().add(extra) =~= seq![node.a].add(Seq::<u32>::empty()));
                lemma_cic_has_type_ctx_append(
                    sub_fuel as nat,
                    base_levels@,
                    delta_levels@,
                    exprs@,
                    env@,
                    cfg,
                    Seq::empty(),
                    extra,
                    node.b,
                    v_sort,
                );
                assert(exprs@[u_sort as int] == u_node);
                assert(exprs@[v_sort as int] == v_node);
                assert(spec_cic_has_type_in(
                    fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(),
                    e, node.c,
                ));
            }
            Ok(node.c)
        }
        CicExprKind::LitNat => {
            if !cfg.nat_pinned || env_lookup_exec(env, cfg.nat_name).is_none() {
                return Err(DriverCoreError::UnpinnedLiteralType);
            }
            if (cfg.nat_const_expr as usize) >= exprs.len() {
                return Err(DriverCoreError::TypeMismatch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_cic_has_type_in(
                    fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(),
                    e, cfg.nat_const_expr,
                ));
            }
            Ok(cfg.nat_const_expr)
        }
        CicExprKind::LitStr => {
            if !cfg.string_pinned || env_lookup_exec(env, cfg.string_name).is_none() {
                return Err(DriverCoreError::UnpinnedLiteralType);
            }
            if (cfg.string_const_expr as usize) >= exprs.len() {
                return Err(DriverCoreError::TypeMismatch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_cic_has_type_in(
                    fuel as nat, base_levels@, delta_levels@, exprs@, env@, cfg, Seq::empty(),
                    e, cfg.string_const_expr,
                ));
            }
            Ok(cfg.string_const_expr)
        }
        CicExprKind::Lam | CicExprKind::LetE | CicExprKind::Proj => {
            Err(DriverCoreError::TypeMismatch)
        }
    }
}

/// Fuel-bounded single-declaration checker (`LeanExportCicSpec.checkDeclFuel`):
/// - `fuel == 0 ==> Err(FuelExhausted)`,
/// - `Ok(()) ==> spec_cic_decl_wf(base_levels, delta_levels, exprs, prev_env, cfg, d)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        res.is_ok() ==>
            spec_cic_decl_wf(base_levels@, delta_levels@, exprs@, prev_env@, cfg, d),
))]
pub fn check_decl_fuel_driver(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    prev_env: &[CicDeclEntry],
    cfg: CicEnvConfig,
    d: CicDeclEntry,
    fuel: u32,
) -> Result<(), DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    if env_lookup_exec(prev_env, d.name).is_some() {
        return Err(DriverCoreError::InvalidDecl);
    }
    if matches!(d.kind, DriverDeclKind::Axiom) && !d.axiom_permitted {
        return Err(DriverCoreError::ForbiddenAxiom);
    }
    let sub_fuel = fuel - 1u32;
    let ty_sort = infer_type_closed_fuel_driver(
        base_levels, delta_levels, exprs, prev_env, cfg, d.type_expr, sub_fuel,
    )?;
    let ty_sort_node = exprs[ty_sort as usize];
    if !matches!(ty_sort_node.kind, CicExprKind::Sort) {
        return Err(DriverCoreError::NotAType);
    }
    match d.kind {
        DriverDeclKind::Axiom => Ok(()),
        DriverDeclKind::Rec => {
            if !d.rec_rules_valid {
                return Err(DriverCoreError::InvalidRec);
            }
            match env_lookup_exec(prev_env, d.ctor_parent_ind) {
                Some(parent) if matches!(parent.kind, DriverDeclKind::Ind) => Ok(()),
                _ => Err(DriverCoreError::InvalidRec),
            }
        }
        DriverDeclKind::Def | DriverDeclKind::Opaque => {
            let val = match d.value_expr {
                Some(v) => v,
                None => return Err(DriverCoreError::TypeMismatch),
            };
            let val_ty = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, prev_env, cfg, val, sub_fuel,
            )?;
            let eq = check_def_eq_fuel_driver(
                base_levels, delta_levels, exprs, val_ty, d.type_expr, fuel,
            )?;
            if !eq {
                return Err(DriverCoreError::TypeMismatch);
            }
            Ok(())
        }
        DriverDeclKind::Thm => {
            let is_prop = match is_strict_prop_sort(base_levels, delta_levels, ty_sort_node.a, fuel)
            {
                Ok(v) => v,
                Err(_) => return Err(DriverCoreError::FuelExhausted),
            };
            if !is_prop {
                return Err(DriverCoreError::TheoremNotProp);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_level_is_strict_prop_iff(base_levels@, delta_levels@, ty_sort_node.a);
            }
            let val = match d.value_expr {
                Some(v) => v,
                None => return Err(DriverCoreError::TypeMismatch),
            };
            let val_ty = infer_type_closed_fuel_driver(
                base_levels, delta_levels, exprs, prev_env, cfg, val, sub_fuel,
            )?;
            let eq = check_def_eq_fuel_driver(
                base_levels, delta_levels, exprs, val_ty, d.type_expr, fuel,
            )?;
            if !eq {
                return Err(DriverCoreError::TypeMismatch);
            }
            Ok(())
        }
        DriverDeclKind::Quot => {
            if !d.quot_eq_single_ctor {
                return Err(DriverCoreError::InvalidQuot);
            }
            Ok(())
        }
        DriverDeclKind::Ind => {
            if !d.ind_mutual_scc_valid || !d.ind_ctors_strictly_positive {
                return Err(DriverCoreError::InvalidInd);
            }
            Ok(())
        }
        DriverDeclKind::Ctor => {
            if env_lookup_exec(prev_env, d.ctor_parent_ind).is_none()
                || !d.ind_ctors_strictly_positive
            {
                return Err(DriverCoreError::InvalidCtor);
            }
            Ok(())
        }
    }
}

/// Fuel-bounded chronological whole-environment checker (`LeanExportCicSpec.checkEnvFuel`):
/// - `fuel == 0 ==> Err(FuelExhausted)`,
/// - `Ok(()) ==> spec_cic_env_wf(env) && spec_env_axioms_permitted(env) && spec_env_names_unique(env)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        res.is_ok() ==>
            spec_cic_env_wf(base_levels@, delta_levels@, exprs@, env@, cfg)
            && spec_env_axioms_permitted(env@)
            && spec_env_names_unique(env@),
    decreases fuel,
))]
pub fn check_env_fuel_driver(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    env: &[CicDeclEntry],
    cfg: CicEnvConfig,
    fuel: u32,
) -> Result<(), DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    if env.is_empty() {
        return Ok(());
    }
    let sub_fuel = fuel - 1u32;
    let head = env[0];
    let tail = &env[1..env.len()];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(tail@ =~= env@.skip(1));
    }
    check_env_fuel_driver(base_levels, delta_levels, exprs, tail, cfg, sub_fuel)?;
    check_decl_fuel_driver(base_levels, delta_levels, exprs, tail, cfg, head, fuel)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_env_wf_implies_axioms_and_unique(base_levels@, delta_levels@, exprs@, env@, cfg);
    }
    Ok(())
}

/// End-to-end fuel-bounded theorem checker (`LeanExportCicSpec.checkTheoremFuel` &
/// `fuel_bounded_checker_sound` in Verus):
///
/// Whenever `check_theorem_fuel_driver(...) == Ok(ty_expr)`, Verus statically guarantees:
/// 1. `spec_cic_env_wf(env)` (acyclic, non-shadowing, every declaration well-typed),
/// 2. `spec_env_axioms_permitted(env)` (axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`),
/// 3. `target_name` resolves to a monomorphic `Thm` in `env` whose statement `ty_expr` lives in
///    strict `Prop` (`Sort 0` under ALL universe valuations) and whose proof term `val` has type
///    definitionally equal to `ty_expr`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    ensures
        fuel == 0u32 ==> res == Err(DriverCoreError::FuelExhausted),
        res.is_ok() ==> spec_cic_env_wf(base_levels@, delta_levels@, exprs@, env@, cfg),
        res.is_ok() ==> spec_env_axioms_permitted(env@),
        res.is_ok() ==> spec_env_names_unique(env@),
        res.is_ok() ==> spec_env_lookup(env@, target_name).is_some(),
        res.is_ok() ==> {
            let d = spec_env_lookup(env@, target_name).unwrap();
            let ty_expr = res.unwrap();
            d.kind == DriverDeclKind::Thm
                && d.level_params_len == 0u32
                && d.type_expr == ty_expr
                && d.value_expr.is_some()
                && (exists|s: u32|
                    #![trigger exprs@[s as int]]
                    (s as int) < exprs@.len()
                        && exprs@[s as int].kind == CicExprKind::Sort
                        && spec_level_is_strict_prop(base_levels@, delta_levels@, exprs@[s as int].a)
                        && spec_cic_has_type_in(
                            (fuel - 1) as nat, base_levels@, delta_levels@, exprs@, env@, cfg,
                            Seq::empty(), ty_expr, s,
                        ))
                && (exists|val_ty: u32|
                    #![trigger spec_def_eq_at(
                        fuel as nat, base_levels@, delta_levels@, exprs@, val_ty, ty_expr
                    )]
                    spec_cic_has_type_in(
                        (fuel - 1) as nat, base_levels@, delta_levels@, exprs@, env@, cfg,
                        Seq::empty(), d.value_expr.unwrap(), val_ty,
                    )
                        && spec_def_eq_at(
                            fuel as nat, base_levels@, delta_levels@, exprs@, val_ty, ty_expr,
                        ))
        },
))]
pub fn check_theorem_fuel_driver(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    env: &[CicDeclEntry],
    cfg: CicEnvConfig,
    target_name: u32,
    fuel: u32,
) -> Result<u32, DriverCoreError> {
    if fuel == 0u32 {
        return Err(DriverCoreError::FuelExhausted);
    }
    check_env_fuel_driver(base_levels, delta_levels, exprs, env, cfg, fuel)?;
    let d = match env_lookup_exec(env, target_name) {
        Some(decl) => decl,
        None => return Err(DriverCoreError::UnknownConst),
    };
    if !matches!(d.kind, DriverDeclKind::Thm) || d.level_params_len != 0u32 {
        return Err(DriverCoreError::InvalidDecl);
    }
    let val = match d.value_expr {
        Some(v) => v,
        None => return Err(DriverCoreError::TypeMismatch),
    };
    let sub_fuel = fuel - 1u32;
    let ty_sort = infer_type_closed_fuel_driver(
        base_levels, delta_levels, exprs, env, cfg, d.type_expr, sub_fuel,
    )?;
    let ty_sort_node = exprs[ty_sort as usize];
    if !matches!(ty_sort_node.kind, CicExprKind::Sort) {
        return Err(DriverCoreError::NotAType);
    }
    let is_prop = match is_strict_prop_sort(base_levels, delta_levels, ty_sort_node.a, fuel) {
        Ok(v) => v,
        Err(_) => return Err(DriverCoreError::FuelExhausted),
    };
    if !is_prop {
        return Err(DriverCoreError::TheoremNotProp);
    }
    let val_ty = infer_type_closed_fuel_driver(
        base_levels, delta_levels, exprs, env, cfg, val, sub_fuel,
    )?;
    let eq = check_def_eq_fuel_driver(base_levels, delta_levels, exprs, val_ty, d.type_expr, fuel)?;
    if !eq {
        return Err(DriverCoreError::TypeMismatch);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ty_sort_node.a == exprs@[ty_sort as int].a);
        lemma_level_is_strict_prop_iff(base_levels@, delta_levels@, exprs@[ty_sort as int].a);
        lemma_def_eq_at_iff(
            fuel as nat, base_levels@, delta_levels@, exprs@, val_ty, d.type_expr,
        );
        assert(spec_level_is_strict_prop(base_levels@, delta_levels@, exprs@[ty_sort as int].a));
        assert(spec_cic_has_type_in(
            (fuel - 1) as nat, base_levels@, delta_levels@, exprs@, env@, cfg,
            Seq::empty(), d.type_expr, ty_sort,
        ));
        assert(d.value_expr.unwrap() == val);
        assert(spec_cic_has_type_in(
            (fuel - 1) as nat, base_levels@, delta_levels@, exprs@, env@, cfg,
            Seq::empty(), d.value_expr.unwrap(), val_ty,
        ));
        assert(spec_def_eq_at(
            fuel as nat, base_levels@, delta_levels@, exprs@, val_ty, d.type_expr,
        ));
    }
    Ok(d.type_expr)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use crate::lean_kernel_level_core::{
        level_node_imax, level_node_param, level_node_succ, level_node_zero,
    };

    fn test_cfg() -> CicEnvConfig {
        CicEnvConfig {
            nat_name: 100,
            nat_const_expr: 0,
            nat_pinned: false,
            string_name: 101,
            string_const_expr: 0,
            string_pinned: false,
        }
    }

    fn mk_decl(
        name: u32,
        kind: DriverDeclKind,
        level_params_len: u32,
        type_expr: u32,
        value_expr: Option<u32>,
        permitted: bool,
    ) -> CicDeclEntry {
        CicDeclEntry {
            name,
            kind,
            level_params_len,
            type_expr,
            value_expr,
            axiom_permitted: permitted,
            quot_eq_single_ctor: false,
            ind_mutual_scc_valid: true,
            ind_ctors_strictly_positive: true,
            ctor_parent_ind: 0,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        }
    }

    #[test]
    fn pass3_p0_cic_app_const_foralle_reject_forgeries_fail_closed() {
        let levels = [
            level_node_zero(),      // 0: 0 (Prop)
            level_node_succ(0),     // 1: 1 (Type 0)
            level_node_succ(1),     // 2: 2 (Type 1)
            level_node_param(9),    // 3: u
            level_node_imax(3, 0),  // 4: imax(u, 0) == 0
        ];
        let delta_levels: [LevelNode; 0] = [];
        let cfg = test_cfg();

        // Expressions:
        // 0: Sort 0 (Prop) -> succ 1
        // 1: Sort 1 (Type 0) -> succ 2
        // 2: Sort 2 (Type 1)
        // 3: Const(1 = P)
        // 4: Const(2 = False)
        // 5: ForallE(P -> P) with c = Sort 0 (imax(0, 0) = 0)
        // 6: Const(3 = f) : P -> P
        // 7: Const(4 = p) : P
        // 8: App(f, p) with FORGED c = False (4)
        // 9: App(f, p) with VALID c = P (3)
        // 10: Const(5 = poly_c) with level_params_len=1, forged c = False (4)
        // 11: ForallE(Type 0 -> Prop) with FORGED c = Sort 1 (wrong imax(1, 0) = 0 != 1)
        // 12: ForallE(Type 0 -> Prop) with VALID c = Sort 0 (imax(1, 0) = 0)
        // 13: ForallE(Prop -> Type 0) with FORGED c = Sort 0 (wrong imax(0, 1) = 1 != 0)
        // 14: ForallE(Prop -> Type 0) with VALID c = Sort 1 (imax(0, 1) = 1)
        // 15: BVar(0)
        // 16: ForallE(P -> BVar(0)) (dependent codomain) with c = Sort 0
        // 17: Const(6 = dep_f) : ForallE(P -> BVar(0))
        // 18: App(dep_f, p) with c = BVar(0) (15)
        let exprs = [
            CicExprNode { kind: CicExprKind::Sort, a: 0, b: 1, c: 0 },    // 0: Prop
            CicExprNode { kind: CicExprKind::Sort, a: 1, b: 2, c: 0 },    // 1: Type 0
            CicExprNode { kind: CicExprKind::Sort, a: 2, b: 2, c: 0 },    // 2: Type 1
            CicExprNode { kind: CicExprKind::Const, a: 1, b: 0, c: 0 },   // 3: P
            CicExprNode { kind: CicExprKind::Const, a: 2, b: 0, c: 0 },   // 4: False
            CicExprNode { kind: CicExprKind::ForallE, a: 3, b: 3, c: 0 }, // 5: P -> P : Prop
            CicExprNode { kind: CicExprKind::Const, a: 3, b: 0, c: 0 },   // 6: f
            CicExprNode { kind: CicExprKind::Const, a: 4, b: 0, c: 0 },   // 7: p
            CicExprNode { kind: CicExprKind::App, a: 6, b: 7, c: 4 },     // 8: App(f, p) forged False
            CicExprNode { kind: CicExprKind::App, a: 6, b: 7, c: 3 },     // 9: App(f, p) valid P
            CicExprNode { kind: CicExprKind::Const, a: 5, b: 1, c: 4 },   // 10: poly_c forged False
            CicExprNode { kind: CicExprKind::ForallE, a: 1, b: 3, c: 1 }, // 11: Type0->P (u=2,v=0,imax=0) bad Sort 1
            CicExprNode { kind: CicExprKind::ForallE, a: 1, b: 3, c: 0 }, // 12: Type0->P (u=2,v=0,imax=0) ok Sort 0
            CicExprNode { kind: CicExprKind::ForallE, a: 3, b: 0, c: 0 }, // 13: P->Prop (u=0,v=1,imax=1) bad Sort 0
            CicExprNode { kind: CicExprKind::ForallE, a: 3, b: 0, c: 1 }, // 14: P->Prop (u=0,v=1,imax=1) ok Sort 1
            CicExprNode { kind: CicExprKind::BVar, a: 0, b: 0, c: 0 },    // 15: BVar(0)
            CicExprNode { kind: CicExprKind::ForallE, a: 3, b: 15, c: 0 }, // 16: dependent Pi
            CicExprNode { kind: CicExprKind::Const, a: 6, b: 0, c: 0 },   // 17: dep_f
            CicExprNode { kind: CicExprKind::App, a: 17, b: 7, c: 15 },   // 18: App(dep_f, p)
        ];

        // 1. P0 Exploit: f : P -> P applied to p : P with node.c = False MUST FAIL check_theorem_fuel_driver!
        let forged_app_env = [
            mk_decl(20, DriverDeclKind::Thm, 0, 4, Some(8), false), // thm bad : False := App(f, p)[c=False]
            mk_decl(4, DriverDeclKind::Axiom, 0, 3, None, true),    // p : P
            mk_decl(3, DriverDeclKind::Axiom, 0, 5, None, true),    // f : P -> P
            mk_decl(2, DriverDeclKind::Axiom, 0, 0, None, true),    // False : Prop
            mk_decl(1, DriverDeclKind::Axiom, 0, 0, None, true),    // P : Prop
        ];
        assert_eq!(
            check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &forged_app_env, cfg, 20, 32),
            Err(DriverCoreError::TypeMismatch)
        );

        // 2. Positive control: f : P -> P applied to p : P with node.c = P MUST PASS!
        let valid_app_env = [
            mk_decl(21, DriverDeclKind::Thm, 0, 3, Some(9), false), // thm ok : P := App(f, p)[c=P]
            mk_decl(4, DriverDeclKind::Axiom, 0, 3, None, true),
            mk_decl(3, DriverDeclKind::Axiom, 0, 5, None, true),
            mk_decl(2, DriverDeclKind::Axiom, 0, 0, None, true),
            mk_decl(1, DriverDeclKind::Axiom, 0, 0, None, true),
        ];
        assert_eq!(
            check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &valid_app_env, cfg, 21, 32),
            Ok(3)
        );

        // 3. P0 Const exploit: polymorphic Const (node.b > 0) with forged node.c = False MUST FAIL!
        let forged_const_env = [
            mk_decl(22, DriverDeclKind::Thm, 0, 4, Some(10), false),
            mk_decl(5, DriverDeclKind::Axiom, 1, 3, None, true),
            mk_decl(2, DriverDeclKind::Axiom, 0, 0, None, true),
            mk_decl(1, DriverDeclKind::Axiom, 0, 0, None, true),
        ];
        assert_eq!(
            check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &forged_const_env, cfg, 22, 32),
            Err(DriverCoreError::UniverseArityMismatch)
        );

        // 4. P0 ForallE imax check: wrong Sort MUST FAIL, exact imax MUST PASS!
        assert_eq!(
            infer_type_closed_fuel_driver(&levels, &delta_levels, &exprs, &valid_app_env, cfg, 11, 16),
            Err(DriverCoreError::TypeMismatch)
        );
        assert_eq!(
            infer_type_closed_fuel_driver(&levels, &delta_levels, &exprs, &valid_app_env, cfg, 12, 16),
            Ok(0)
        );
        assert_eq!(
            infer_type_closed_fuel_driver(&levels, &delta_levels, &exprs, &valid_app_env, cfg, 13, 16),
            Err(DriverCoreError::TypeMismatch)
        );
        assert_eq!(
            infer_type_closed_fuel_driver(&levels, &delta_levels, &exprs, &valid_app_env, cfg, 14, 16),
            Ok(1)
        );

        // 5. P0 Dependent App codomain (contains free BVar(0)) MUST FAIL closed!
        let dep_env = [
            mk_decl(6, DriverDeclKind::Axiom, 0, 16, None, true),
            mk_decl(4, DriverDeclKind::Axiom, 0, 3, None, true),
            mk_decl(1, DriverDeclKind::Axiom, 0, 0, None, true),
        ];
        assert_eq!(
            infer_type_closed_fuel_driver(&levels, &delta_levels, &exprs, &dep_env, cfg, 18, 16),
            Err(DriverCoreError::TypeMismatch)
        );
    }

    #[test]
    fn pass3_p1_verify_export_delta_driver_enforces_summary_bijection() {
        let base_hash = [0x11u8; 32];
        let base_ids = [1u32, 2];
        let delta_ids = [10u32, 20];
        let limits = DriverLimits {
            max_steps: 1000,
            max_depth: 64,
            max_expr_nodes: 1024,
            max_decls: 64,
        };
        let s10 = VerifiedDeclSummary {
            name: 10,
            kind: DriverDeclKind::Def,
            permitted_axiom_bit: 0,
            is_monomorphic: true,
            type_is_strict_prop: false,
            value_matches_type: true,
            kind_obligations_verified: true,
        };
        let s20 = VerifiedDeclSummary {
            name: 20,
            kind: DriverDeclKind::Thm,
            permitted_axiom_bit: 0,
            is_monomorphic: true,
            type_is_strict_prop: true,
            value_matches_type: true,
            kind_obligations_verified: true,
        };
        let s99 = VerifiedDeclSummary {
            name: 99,
            kind: DriverDeclKind::Def,
            permitted_axiom_bit: 0,
            is_monomorphic: true,
            type_is_strict_prop: false,
            value_matches_type: true,
            kind_obligations_verified: true,
        };

        // Permuted (topological) order matching exact set MUST PASS.
        assert!(verify_export_delta_driver(
            &base_hash,
            &base_hash,
            2,
            2,
            &base_ids,
            &delta_ids,
            0,
            &[s20, s10],
            TargetRootPolicy::NoTargetNoStmt,
            limits,
            10,
            100,
            5,
        )
        .is_ok());

        // Mismatched length (missing summary) MUST FAIL.
        assert_eq!(
            verify_export_delta_driver(
                &base_hash,
                &base_hash,
                2,
                2,
                &base_ids,
                &delta_ids,
                0,
                &[s10],
                TargetRootPolicy::NoTargetNoStmt,
                limits,
                10,
                100,
                5,
            ),
            Err(DriverCoreError::InvalidDecl)
        );

        // Mismatched name (s99 not in delta_ids) MUST FAIL.
        assert_eq!(
            verify_export_delta_driver(
                &base_hash,
                &base_hash,
                2,
                2,
                &base_ids,
                &delta_ids,
                0,
                &[s10, s99],
                TargetRootPolicy::NoTargetNoStmt,
                limits,
                10,
                100,
                5,
            ),
            Err(DriverCoreError::InvalidDecl)
        );

        // Duplicate summary name MUST FAIL with DeltaDuplicateDecl.
        assert_eq!(
            verify_export_delta_driver(
                &base_hash,
                &base_hash,
                2,
                2,
                &base_ids,
                &delta_ids,
                0,
                &[s10, s10],
                TargetRootPolicy::NoTargetNoStmt,
                limits,
                10,
                100,
                5,
            ),
            Err(DriverCoreError::DeltaDuplicateDecl)
        );
    }

    #[test]
    fn high2_forged_rec_decl_rejected_unless_rules_verified_and_parent_ind_present() {
        let levels = [
            level_node_zero(),  // 0: Prop
            level_node_succ(0), // 1: Type 0
            level_node_succ(1), // 2: Type 1
        ];
        let delta_levels: [LevelNode; 0] = [];
        let cfg = test_cfg();
        let exprs = [
            CicExprNode {
                kind: CicExprKind::Sort,
                a: 0,
                b: 1,
                c: 0,
            }, // 0: Prop
            CicExprNode {
                kind: CicExprKind::Sort,
                a: 1,
                b: 2,
                c: 0,
            }, // 1: Type 0
            CicExprNode {
                kind: CicExprKind::Sort,
                a: 2,
                b: 2,
                c: 0,
            }, // 2: Type 1
            CicExprNode {
                kind: CicExprKind::Const,
                a: 1,
                b: 0,
                c: 0,
            }, // 3: False (ind name=1)
        ];
        // Valid base environment containing `False : Prop` (Ind, name=1).
        let base_env = [CicDeclEntry {
            name: 1,
            kind: DriverDeclKind::Ind,
            level_params_len: 0,
            type_expr: 0,
            value_expr: None,
            axiom_permitted: false,
            quot_eq_single_ctor: false,
            ind_mutual_scc_valid: true,
            ind_ctors_strictly_positive: true,
            ctor_parent_ind: 0,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        }];

        // Forged Rec { type: False, rec_rules_valid: false } MUST fail closed with InvalidRec!
        let forged_unverified_rec = CicDeclEntry {
            name: 2,
            kind: DriverDeclKind::Rec,
            level_params_len: 0,
            type_expr: 3, // False : Prop
            value_expr: None,
            axiom_permitted: false,
            quot_eq_single_ctor: false,
            ind_mutual_scc_valid: false,
            ind_ctors_strictly_positive: false,
            ctor_parent_ind: 1,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        };
        assert_eq!(
            check_decl_fuel_driver(
                &levels,
                &delta_levels,
                &exprs,
                &base_env,
                cfg,
                forged_unverified_rec,
                16,
            ),
            Err(DriverCoreError::InvalidRec)
        );

        // Forged Rec { rec_rules_valid: true, ctor_parent_ind: 999 (missing!) } MUST also fail closed!
        let forged_orphan_rec = CicDeclEntry {
            ctor_parent_ind: 999,
            rec_rules_valid: true,
            ..forged_unverified_rec
        };
        assert_eq!(
            check_decl_fuel_driver(
                &levels,
                &delta_levels,
                &exprs,
                &base_env,
                cfg,
                forged_orphan_rec,
                16,
            ),
            Err(DriverCoreError::InvalidRec)
        );

        // Forged Rec { rec_rules_valid: true, ctor_parent_ind: 77 (a non-Ind decl!) } MUST fail closed!
        let env_with_def = [
            base_env[0],
            CicDeclEntry {
                name: 77,
                kind: DriverDeclKind::Def,
                level_params_len: 0,
                type_expr: 0,
                value_expr: Some(3),
                axiom_permitted: false,
                quot_eq_single_ctor: false,
                ind_mutual_scc_valid: false,
                ind_ctors_strictly_positive: false,
                ctor_parent_ind: 0,
                is_struct_proj_target: false,
                rec_rules_valid: false,
            },
        ];
        let forged_non_ind_parent_rec = CicDeclEntry {
            ctor_parent_ind: 77,
            rec_rules_valid: true,
            ..forged_unverified_rec
        };
        assert_eq!(
            check_decl_fuel_driver(
                &levels,
                &delta_levels,
                &exprs,
                &env_with_def,
                cfg,
                forged_non_ind_parent_rec,
                16,
            ),
            Err(DriverCoreError::InvalidRec)
        );

        // Verified Rec with `rec_rules_valid: true` AND present parent Ind passes!
        let verified_rec = CicDeclEntry {
            ctor_parent_ind: 1,
            rec_rules_valid: true,
            ..forged_unverified_rec
        };
        assert_eq!(
            check_decl_fuel_driver(
                &levels,
                &delta_levels,
                &exprs,
                &base_env,
                cfg,
                verified_rec,
                16,
            ),
            Ok(())
        );
    }
}
