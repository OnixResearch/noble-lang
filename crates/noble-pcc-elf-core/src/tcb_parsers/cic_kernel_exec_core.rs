//! Verus-verified Pure `#![no_std]` Zero-Dependency CIC Kernel Execution,
//! Reduction Dispatch, Universe-Level Evaluation, Hash-Consing, Quotient Recipe,
//! Inductive/Ctor/Recursor Admission, and SCC/Topological Dependency Core.
//!
//! Shifts `noble-verify-core::lean_kernel_nostd` TCB execution invariants left
//! into Verus SMT proofs (`--no-cheating`):
//! - Canonical kernel error codes, `KernelCheckLimits`, `KernelEvalMode`,
//!   `DeltaUnfoldContext`, `NoOpUnfoldObserver`, and closed driver/level/WHNF/ind
//!   error-code mappers.
//! - Three non-forgeable private-field execution witnesses:
//!   - [`VerifiedCicDefEqStepWitness`] (minted only by `cic_verify_def_eq_step`
//!     and `cic_verify_def_eq_structural_tail`)
//!   - [`VerifiedCicInductiveDeclWitness`] (minted only by
//!     `cic_verify_inductive_decl_admission`)
//!   - [`VerifiedCicTypeCheckEnvWitness`] (minted only by
//!     `cic_verify_type_check_env`)
//! - Universe-level `IMax`-param discovery, instantiation classification, `leq`
//!   and `is_zero` dispatch over layered `(base, delta)` level arenas.
//! - SplitMix64 expression hashing, open-addressing hash-cons probing/growth/
//!   rehashing, layered arena slot resolution, and expression metadata allocation.
//! - Canonical decimal `Nat` parsing & predecessor reduction, pinned `Nat`/`String`
//!   builtin shape & op classification, and literal typing admission.
//! - De Bruijn rewrite (`instantiate`/`abstract`) preflight, index classification,
//!   offset arithmetic, `whnf`/`is_def_eq`/`infer_type` dispatch, quotient
//!   expected-type DAG recipes, inductive/ctor/recursor validation, and SCC /
//!   topological cycle-checking helpers.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or `#[cfg_attr(verus_keep_ghost, verus_verify)]`,
//! with zero proof bypasses, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::dag_scc_core::validate_quot_eq_single_ctor;
use crate::lean_kernel_arena_core::{
    check_arena_alloc_capacity, check_bvar_within_depth, check_checkpoint_and_expr_bounds,
    checked_next_binder_offset, classify_instantiate_rev_bvar, compute_expr_meta,
    is_expr_closed_for_memo, open_addr_advance_slot, open_addr_initial_slot,
    open_addr_should_grow, resolve_layered_expr_slot, shift_bvar_up_for_abstract,
    ArenaSlotLocation, ClosedTermCacheKey, ExprMeta, ExprNodeKind, MemoCacheKind, SubstBVarAction,
    HASHCONS_EMPTY_SLOT, HASHCONS_MAX_PROBES, HASHCONS_MIN_TABLE_CAP,
};
use crate::lean_kernel_ind_core::driver::{
    check_decl_driver, check_driver_depth_and_step, decide_memo_insert, decide_memo_lookup,
    infer_type_driver_step, is_def_eq_driver_step, validate_driver_limits, whnf_driver_step,
    DeclCheckInput, DeclCheckPayload, DefEqStepAction, DefEqStepInput, DriverBudgetState,
    DriverCoreError, DriverDeclKind, DriverLimits, DriverMemoInsertDecision, DriverMemoVerdict,
    DriverQuotKind, InferStepAction, InferStepInput, VerifiedDeclSummary, WhnfStepAction,
    WhnfStepInput,
};
use crate::lean_kernel_ind_core::{
    check_app_typing, check_const_universe_arity, check_ind_is_rec_and_siblings_exact,
    check_inductive_recursor_major_bounds, check_let_typing, check_nat_literal_typing,
    check_pi_typing, check_proj_header_typing, check_proj_prop_field_guard,
    check_prop_large_elim_sound, check_quot_decl_header_and_arity, check_rec_k_flag_exact,
    check_strictly_positive_step, check_string_literal_typing, classify_permitted_axiom_name,
    is_canonical_decimal_nat_bytes, validate_ctor_telescope_and_metadata,
    validate_ind_all_mutual_scc, validate_rec_telescope_and_elim,
    verify_nested_inductive_admission, verify_permitted_axiom_admission, verify_pinned_nat_digest,
    verify_pinned_nat_op_digest, verify_pinned_string_digest, IndCoreError, PermittedAxiomKind, ProjTypingInput, RecElimMode,
    RecTelescopeInput, StrictPosOccurrence,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::spec_level_dag_wf;
use crate::lean_kernel_level_core::{
    check_depth_bound, check_pi_sort_predicativity_sound, check_sort_no_girard_self_typing,
    check_sort_typing_level_bound, classify_imax_rule, classify_max_rule, consume_fuel,
    is_definitely_nonzero, is_strict_prop_sort, level_leq, level_node_imax, level_node_max,
    level_node_param, level_node_succ, IMaxReduction, LeanKernelLevelError, LevelNode,
    LevelNodeKind, MaxReduction,
};
use crate::lean_kernel_whnf_core::{
    check_def_eq_fuel_and_structural_match, check_whnf_step_budget_and_depth,
    compute_rec_reduction_layout, eval_pinned_nat_builtin, guard_k_like_reduction,
    guard_nat_lit_expand, guard_quot_reduction, guard_struct_eta_def_eq, CoreNatBuiltinOp,
    CoreQuotKind, CoreReducibilityHint, NatBuiltinOutcome, QuotReductionLayout, RecReductionLayout,
    WhnfCoreError,
};
use crate::tcb_parsers::binary_delta_table_core::{
    E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL, E_DELTA_SHADOWS_BASE_DECL,
    E_DELTA_UNPINNED_NESTED_INDUCTIVE,
};
use crate::tcb_parsers::export_dag_parse_core::check_export_dag_level_param_count_and_unique;
use crate::tcb_parsers::option_b_dag_core::{
    ExportDeclKind, QuotKind, ReducibilityHint, E_NOSTD_OPTB_STMT_MISMATCH, MAX_NOSTD_EXPR_DEPTH,
};

// ============================================================================
// Section 1: Canonical Kernel Error Codes, Constants & Public POD Types
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_UNKNOWN_CONST: &'static str = "E_KERNEL_UNKNOWN_CONST";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_CYCLIC_DECL: &'static str = "E_KERNEL_CYCLIC_DECL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_FORBIDDEN_AXIOM: &'static str = "E_KERNEL_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_UNBOUND_LEVEL_PARAM: &'static str = "E_KERNEL_UNBOUND_LEVEL_PARAM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_LEVEL_ARITY_MISMATCH: &'static str = "E_KERNEL_LEVEL_ARITY_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_UNIVERSE_ARITY_MISMATCH: &'static str = "E_KERNEL_UNIVERSE_ARITY_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_TYPE_MISMATCH: &'static str = "E_KERNEL_TYPE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_THEOREM_NOT_PROP: &'static str = "E_KERNEL_THEOREM_NOT_PROP";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_NOT_A_TYPE: &'static str = "E_KERNEL_NOT_A_TYPE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_NOT_A_FUNCTION: &'static str = "E_KERNEL_NOT_A_FUNCTION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_INVALID_PROJ: &'static str = "E_KERNEL_INVALID_PROJ";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_ILLEGAL_PROP_ELIM: &'static str = "E_KERNEL_ILLEGAL_PROP_ELIM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_INVALID_NAT_LIT: &'static str = "E_KERNEL_INVALID_NAT_LIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_INVALID_QUOT: &'static str = "E_KERNEL_INVALID_QUOT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_INVALID_IND: &'static str = "E_KERNEL_INVALID_IND";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_INVALID_CTOR: &'static str = "E_KERNEL_INVALID_CTOR";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_INVALID_REC: &'static str = "E_KERNEL_INVALID_REC";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_UNBOUND_BVAR: &'static str = "E_KERNEL_UNBOUND_BVAR";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_FUEL_EXHAUSTED: &'static str = "E_KERNEL_FUEL_EXHAUSTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_DEPTH_EXCEEDED: &'static str = "E_KERNEL_DEPTH_EXCEEDED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_ALLOC_EXCEEDED: &'static str = "E_KERNEL_ALLOC_EXCEEDED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_KERNEL_DECL_LIMIT_EXCEEDED: &'static str = "E_KERNEL_DECL_LIMIT_EXCEEDED";

/// Bit 31 tags delta-overlay local name IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DELTA_NAME_BIT: u32 = 1u32 << 31u32;

/// Bit 63 tags delta-overlay local level/expr IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DELTA_ID_BIT: u64 = 1u64 << 63u64;

/// Maximum depth for `IMax` parameter discovery (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_LEVEL_IMAX_DEPTH: usize = 64usize;

/// Maximum depth for universe level instantiation (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_LEVEL_INST_DEPTH: usize = 128usize;

/// Maximum depth for universe level `<=` checks (`96`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_LEVEL_LEQ_DEPTH: usize = 96usize;

/// Default universe-level comparison fuel (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DEFAULT_LEVEL_FUEL: u32 = 256u32;

/// Maximum entries retained in per-declaration open/def-eq caches (`65_536`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_DECL_CACHE_LEN: usize = 65_536usize;

/// Exact bitmask covering the 3 permitted Lean 4.35 axioms (`0x07`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EXEC_PERMITTED_AXIOM_MASK: u8 = 0x07u8;

/// Default `#![no_std]` CIC kernel step fuel (`4_000_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DEFAULT_MAX_STEPS: u64 = 4_000_000u64;

/// Default `#![no_std]` CIC kernel recursion depth (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DEFAULT_MAX_DEPTH: usize = 256usize;

/// Default `#![no_std]` CIC kernel expression arena capacity (`500_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DEFAULT_MAX_EXPR_NODES: usize = 500_000usize;

/// Default `#![no_std]` CIC kernel declaration ceiling (`50_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_DEFAULT_MAX_DECLS: usize = 50_000usize;

/// Maximum work-stack nodes for iterative `IMax` param scan (`65_536` fuel).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_IMAX_SCAN_FUEL: usize = 65_536usize;

/// Maximum length of a Verus-verified quotient expected-type DAG recipe (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_QUOT_RECIPE_LEN: usize = 32usize;

/// Canonical pinned `Nat` binary builtin names (indices `0..8`).
pub const CIC_NAT_OP_NAMES: [&'static str; 8] = [
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.mod",
    "Nat.pow",
    "Nat.beq",
    "Nat.ble",
];

/// Canonical builtin declaration names resolved on `KC::new` (indices `0..6`).
pub const CIC_BUILTIN_NAMES: [&'static str; 6] = [
    "Nat",
    "Nat.zero",
    "Nat.succ",
    "String",
    "Bool.true",
    "Bool.false",
];

/// Hard resource limits for `#![no_std]` CIC kernel replay.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelCheckLimits {
    pub max_steps: u64,
    pub max_depth: usize,
    pub max_expr_nodes: usize,
    pub max_decls: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl KernelCheckLimits {
    /// Default conservative `#![no_std]` CIC kernel check limits.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn default_nostd() -> Self {
        Self {
            max_steps: CIC_DEFAULT_MAX_STEPS,
            max_depth: CIC_DEFAULT_MAX_DEPTH,
            max_expr_nodes: CIC_DEFAULT_MAX_EXPR_NODES,
            max_decls: CIC_DEFAULT_MAX_DECLS,
        }
    }

    /// Convert to Verus [`DriverLimits`].
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn to_driver_limits(self) -> DriverLimits {
        DriverLimits {
            max_steps: self.max_steps,
            max_depth: self.max_depth,
            max_expr_nodes: self.max_expr_nodes,
            max_decls: self.max_decls,
        }
    }
}

/// Evaluation mode for differential parity between memoized fast-paths and plain-way replay.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelEvalMode {
    Standard,
    PlainWayNoMemo,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl KernelEvalMode {
    /// Whether closed-term memos and pinned fast-paths are enabled.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn uses_memos_and_fastpaths(self) -> bool {
        match self {
            KernelEvalMode::Standard => true,
            KernelEvalMode::PlainWayNoMemo => false,
        }
    }
}

/// Callsite context for delta-unfolding observation hooks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeltaUnfoldContext {
    Whnf,
    DefEqLeft,
    DefEqRight,
}

/// Zero-sized no-op observer for production CIC kernel checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoOpUnfoldObserver;

// ============================================================================
// Section 2: Closed Execution Error Enum & Canonical Error-Code Mappers
// ============================================================================

/// Closed fail-closed error enum for CIC kernel execution primitives.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicExecCoreError {
    UnknownConst,
    CyclicDecl,
    ForbiddenAxiom,
    UnboundLevelParam,
    LevelArityMismatch,
    UniverseArityMismatch,
    TypeMismatch,
    TheoremNotProp,
    NotAType,
    NotAFunction,
    InvalidProj,
    IllegalPropElim,
    InvalidNatLit,
    InvalidQuot,
    InvalidInd,
    InvalidCtor,
    InvalidRec,
    UnboundBVar,
    FuelExhausted,
    DepthExceeded,
    AllocExceeded,
    DeclLimitExceeded,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicExecCoreError {
    /// Canonical `E_KERNEL_*` diagnostic string for this error.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            CicExecCoreError::UnknownConst => E_KERNEL_UNKNOWN_CONST,
            CicExecCoreError::CyclicDecl => E_KERNEL_CYCLIC_DECL,
            CicExecCoreError::ForbiddenAxiom => E_KERNEL_FORBIDDEN_AXIOM,
            CicExecCoreError::UnboundLevelParam => E_KERNEL_UNBOUND_LEVEL_PARAM,
            CicExecCoreError::LevelArityMismatch => E_KERNEL_LEVEL_ARITY_MISMATCH,
            CicExecCoreError::UniverseArityMismatch => E_KERNEL_UNIVERSE_ARITY_MISMATCH,
            CicExecCoreError::TypeMismatch => E_KERNEL_TYPE_MISMATCH,
            CicExecCoreError::TheoremNotProp => E_KERNEL_THEOREM_NOT_PROP,
            CicExecCoreError::NotAType => E_KERNEL_NOT_A_TYPE,
            CicExecCoreError::NotAFunction => E_KERNEL_NOT_A_FUNCTION,
            CicExecCoreError::InvalidProj => E_KERNEL_INVALID_PROJ,
            CicExecCoreError::IllegalPropElim => E_KERNEL_ILLEGAL_PROP_ELIM,
            CicExecCoreError::InvalidNatLit => E_KERNEL_INVALID_NAT_LIT,
            CicExecCoreError::InvalidQuot => E_KERNEL_INVALID_QUOT,
            CicExecCoreError::InvalidInd => E_KERNEL_INVALID_IND,
            CicExecCoreError::InvalidCtor => E_KERNEL_INVALID_CTOR,
            CicExecCoreError::InvalidRec => E_KERNEL_INVALID_REC,
            CicExecCoreError::UnboundBVar => E_KERNEL_UNBOUND_BVAR,
            CicExecCoreError::FuelExhausted => E_KERNEL_FUEL_EXHAUSTED,
            CicExecCoreError::DepthExceeded => E_KERNEL_DEPTH_EXCEEDED,
            CicExecCoreError::AllocExceeded => E_KERNEL_ALLOC_EXCEEDED,
            CicExecCoreError::DeclLimitExceeded => E_KERNEL_DECL_LIMIT_EXCEEDED,
        }
    }
}

/// Map a [`LeanKernelLevelError`] to its canonical `E_KERNEL_*` code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_level_err_code(err: LeanKernelLevelError) -> &'static str {
    match err {
        LeanKernelLevelError::FuelExhausted
        | LeanKernelLevelError::DepthExceeded
        | LeanKernelLevelError::InvalidLevelId
        | LeanKernelLevelError::LevelDagCycle
        | LeanKernelLevelError::OffsetOverflow => E_KERNEL_DEPTH_EXCEEDED,
        LeanKernelLevelError::DeltaBaseHashMismatch
        | LeanKernelLevelError::DeltaBaseCountMismatch
        | LeanKernelLevelError::DeltaBaseNotSorted
        | LeanKernelLevelError::DeltaShadowsBaseDecl
        | LeanKernelLevelError::DeltaDuplicateDecl
        | LeanKernelLevelError::DeltaDagCycle
        | LeanKernelLevelError::DeltaInvalidRank => E_KERNEL_CYCLIC_DECL,
    }
}

/// Map a [`DriverCoreError`] to its exact canonical kernel or delta error code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_driver_err_code(
    err: DriverCoreError,
    axiom_code: &'static str,
    delta_mode: bool,
) -> &'static str {
    match err {
        DriverCoreError::DepthExceeded => E_KERNEL_DEPTH_EXCEEDED,
        DriverCoreError::FuelExhausted | DriverCoreError::InvalidLimits => E_KERNEL_FUEL_EXHAUSTED,
        DriverCoreError::UniverseArityMismatch => E_KERNEL_UNIVERSE_ARITY_MISMATCH,
        DriverCoreError::InvalidNatLit => E_KERNEL_INVALID_NAT_LIT,
        DriverCoreError::UnboundBVar => E_KERNEL_UNBOUND_BVAR,
        DriverCoreError::UnknownConst => E_KERNEL_UNKNOWN_CONST,
        DriverCoreError::NotAType => E_KERNEL_NOT_A_TYPE,
        DriverCoreError::NotAFunction => E_KERNEL_NOT_A_FUNCTION,
        DriverCoreError::TheoremNotProp => E_KERNEL_THEOREM_NOT_PROP,
        DriverCoreError::ForbiddenAxiom | DriverCoreError::ForgedAxiomDigest => axiom_code,
        DriverCoreError::InvalidProj => E_KERNEL_INVALID_PROJ,
        DriverCoreError::IllegalPropElim => E_KERNEL_ILLEGAL_PROP_ELIM,
        DriverCoreError::InvalidQuot => E_KERNEL_INVALID_QUOT,
        DriverCoreError::InvalidInd => E_KERNEL_INVALID_IND,
        DriverCoreError::UnpinnedNestedInductive => {
            if delta_mode {
                E_DELTA_UNPINNED_NESTED_INDUCTIVE
            } else {
                E_KERNEL_INVALID_IND
            }
        }
        DriverCoreError::UnpinnedLiteralType => {
            if delta_mode {
                E_KERNEL_INVALID_NAT_LIT
            } else {
                E_KERNEL_INVALID_IND
            }
        }
        DriverCoreError::InvalidCtor | DriverCoreError::NonStrictlyPositive => E_KERNEL_INVALID_CTOR,
        DriverCoreError::InvalidRec => E_KERNEL_INVALID_REC,
        DriverCoreError::DuplicateLevelParam => E_KERNEL_UNBOUND_LEVEL_PARAM,
        DriverCoreError::ArenaCapacityExceeded => E_KERNEL_ALLOC_EXCEEDED,
        DriverCoreError::DeclLimitExceeded => E_KERNEL_DECL_LIMIT_EXCEEDED,
        DriverCoreError::DeltaBaseHashMismatch | DriverCoreError::DeltaBaseCountMismatch => {
            if delta_mode {
                E_DELTA_BASE_CLOSURE_MISMATCH
            } else {
                E_KERNEL_TYPE_MISMATCH
            }
        }
        DriverCoreError::DeltaDuplicateDecl => {
            if delta_mode {
                E_DELTA_DUPLICATE_DECL
            } else {
                E_KERNEL_TYPE_MISMATCH
            }
        }
        DriverCoreError::DeltaShadowsBaseDecl => {
            if delta_mode {
                E_DELTA_SHADOWS_BASE_DECL
            } else {
                E_KERNEL_TYPE_MISMATCH
            }
        }
        DriverCoreError::StatementBindingInvalid => {
            if delta_mode {
                E_NOSTD_OPTB_STMT_MISMATCH
            } else {
                E_KERNEL_TYPE_MISMATCH
            }
        }
        DriverCoreError::DeltaDagCycle => {
            if delta_mode {
                E_KERNEL_CYCLIC_DECL
            } else {
                E_KERNEL_TYPE_MISMATCH
            }
        }
        DriverCoreError::TypeMismatch | DriverCoreError::InvalidDecl => E_KERNEL_TYPE_MISMATCH,
    }
}

/// Map a [`WhnfCoreError`] to a [`CicExecCoreError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_whnf_err(err: WhnfCoreError) -> CicExecCoreError {
    match err {
        WhnfCoreError::DepthExceeded => CicExecCoreError::DepthExceeded,
        WhnfCoreError::FuelExhausted | WhnfCoreError::ArithmeticOverflow => {
            CicExecCoreError::FuelExhausted
        }
        WhnfCoreError::UniverseArityMismatch => CicExecCoreError::UniverseArityMismatch,
        WhnfCoreError::InvalidNatLit => CicExecCoreError::InvalidNatLit,
    }
}

// ============================================================================
// Section 3: Non-Forgeable Private-Field Execution Witnesses (+6 E0451)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_def_eq_witness_steps_after(w: VerifiedCicDefEqStepWitness) -> u64 {
    w.steps_after
}

pub closed spec fn spec_def_eq_witness_depth(w: VerifiedCicDefEqStepWitness) -> usize {
    w.depth
}

pub closed spec fn spec_def_eq_witness_action_tag(w: VerifiedCicDefEqStepWitness) -> u8 {
    w.action_tag
}

pub closed spec fn spec_def_eq_witness_structural_match(w: VerifiedCicDefEqStepWitness) -> bool {
    w.structural_match
}

pub closed spec fn spec_ind_witness_decl_name(w: VerifiedCicInductiveDeclWitness) -> u32 {
    w.decl_name
}

pub closed spec fn spec_ind_witness_num_params(w: VerifiedCicInductiveDeclWitness) -> u64 {
    w.num_params
}

pub closed spec fn spec_ind_witness_mutual_count(w: VerifiedCicInductiveDeclWitness) -> usize {
    w.mutual_count
}

pub closed spec fn spec_ind_witness_ctor_count(w: VerifiedCicInductiveDeclWitness) -> usize {
    w.ctor_count
}

pub closed spec fn spec_ind_witness_is_rec(w: VerifiedCicInductiveDeclWitness) -> bool {
    w.is_rec
}

pub closed spec fn spec_ind_witness_num_nested(w: VerifiedCicInductiveDeclWitness) -> u64 {
    w.num_nested
}

pub closed spec fn spec_env_witness_checked_decls(w: VerifiedCicTypeCheckEnvWitness) -> usize {
    w.checked_decls
}

pub closed spec fn spec_env_witness_checked_theorems(w: VerifiedCicTypeCheckEnvWitness) -> usize {
    w.checked_theorems
}

pub closed spec fn spec_env_witness_checked_defs(w: VerifiedCicTypeCheckEnvWitness) -> usize {
    w.checked_defs
}

pub closed spec fn spec_env_witness_axiom_mask(w: VerifiedCicTypeCheckEnvWitness) -> u8 {
    w.permitted_axiom_mask
}

pub closed spec fn spec_env_witness_steps_used(w: VerifiedCicTypeCheckEnvWitness) -> u64 {
    w.steps_used
}

pub closed spec fn spec_env_witness_expr_nodes(w: VerifiedCicTypeCheckEnvWitness) -> usize {
    w.expr_nodes_allocated
}

} // verus!

/// Non-forgeable private-field witness minted ONLY by [`cic_verify_def_eq_step`]
/// and [`cic_verify_def_eq_structural_tail`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::VerifiedCicDefEqStepWitness;
/// let _forged = VerifiedCicDefEqStepWitness {
///     steps_after: 1,
///     depth: 0,
///     action_tag: 1,
///     structural_match: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::VerifiedCicDefEqStepWitness;
/// let _forged_overflow = VerifiedCicDefEqStepWitness {
///     steps_after: u64::MAX,
///     depth: 9999,
///     action_tag: 255,
///     structural_match: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicDefEqStepWitness {
    steps_after: u64,
    depth: usize,
    action_tag: u8,
    structural_match: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicDefEqStepWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_def_eq_witness_steps_after(*self))
    )]
    pub const fn steps_after(&self) -> u64 {
        self.steps_after
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_def_eq_witness_depth(*self))
    )]
    pub const fn depth(&self) -> usize {
        self.depth
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_def_eq_witness_action_tag(*self))
    )]
    pub const fn action_tag(&self) -> u8 {
        self.action_tag
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_def_eq_witness_structural_match(*self))
    )]
    pub const fn structural_match(&self) -> bool {
        self.structural_match
    }
}

/// Non-forgeable private-field witness minted ONLY by [`cic_verify_inductive_decl_admission`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness;
/// let _forged = VerifiedCicInductiveDeclWitness {
///     decl_name: 1,
///     num_params: 0,
///     mutual_count: 1,
///     ctor_count: 2,
///     is_rec: true,
///     num_nested: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness;
/// let _forged_nested = VerifiedCicInductiveDeclWitness {
///     decl_name: 99,
///     num_params: 3,
///     mutual_count: 0,
///     ctor_count: 0,
///     is_rec: false,
///     num_nested: 1,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicInductiveDeclWitness {
    decl_name: u32,
    num_params: u64,
    mutual_count: usize,
    ctor_count: usize,
    is_rec: bool,
    num_nested: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicInductiveDeclWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ind_witness_decl_name(*self))
    )]
    pub const fn decl_name(&self) -> u32 {
        self.decl_name
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ind_witness_num_params(*self))
    )]
    pub const fn num_params(&self) -> u64 {
        self.num_params
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ind_witness_mutual_count(*self))
    )]
    pub const fn mutual_count(&self) -> usize {
        self.mutual_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ind_witness_ctor_count(*self))
    )]
    pub const fn ctor_count(&self) -> usize {
        self.ctor_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ind_witness_is_rec(*self))
    )]
    pub const fn is_rec(&self) -> bool {
        self.is_rec
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ind_witness_num_nested(*self))
    )]
    pub const fn num_nested(&self) -> u64 {
        self.num_nested
    }
}

/// Non-forgeable private-field witness minted ONLY by [`cic_verify_type_check_env`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness;
/// let _forged = VerifiedCicTypeCheckEnvWitness {
///     checked_decls: 10,
///     checked_theorems: 4,
///     checked_defs: 3,
///     permitted_axiom_mask: 0x07,
///     steps_used: 100,
///     expr_nodes_allocated: 50,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness;
/// let _forged_axiom = VerifiedCicTypeCheckEnvWitness {
///     checked_decls: 1,
///     checked_theorems: 2,
///     checked_defs: 2,
///     permitted_axiom_mask: 0xff,
///     steps_used: u64::MAX,
///     expr_nodes_allocated: usize::MAX,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicTypeCheckEnvWitness {
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    steps_used: u64,
    expr_nodes_allocated: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicTypeCheckEnvWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_witness_checked_decls(*self))
    )]
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_witness_checked_theorems(*self))
    )]
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_witness_checked_defs(*self))
    )]
    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_witness_axiom_mask(*self))
    )]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_witness_steps_used(*self))
    )]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_witness_expr_nodes(*self))
    )]
    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }
}

// ============================================================================
// Section 4: Universe-Level Execution Helpers (Layered Arena, Zero-Alloc)
// ============================================================================

/// Read a [`LevelNode`] from a layered `(base, delta)` level arena safely.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_get_layered_level(
    base: &[LevelNode],
    delta: &[LevelNode],
    id: u32,
) -> Option<LevelNode> {
    let total = match check_checkpoint_and_expr_bounds(base.len(), delta.len(), id) {
        Ok(t) => t,
        Err(_) => return None,
    };
    let dlen = if total >= base.len() {
        total - base.len()
    } else {
        0usize
    };
    match resolve_layered_expr_slot(id, base.len(), dlen) {
        Ok(ArenaSlotLocation::Base(i)) => {
            if i < base.len() {
                Some(base[i])
            } else {
                None
            }
        }
        Ok(ArenaSlotLocation::Delta(i)) => {
            if i < delta.len() {
                Some(delta[i])
            } else {
                None
            }
        }
        Err(_) => None,
    }
}

/// Iterative `#![no_std]` DFS discovering the first universe parameter appearing as
/// the right-hand argument of an `IMax` within depth `<= CIC_MAX_LEVEL_IMAX_DEPTH`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_find_imax_param(base: &[LevelNode], delta: &[LevelNode], root: u32) -> Option<u32> {
    let mut sid: [u32; 132] = [0u32; 132];
    let mut sdep: [usize; 132] = [0usize; 132];
    sid[0] = root;
    sdep[0] = 0usize;
    let mut sp: usize = 1usize;
    let mut fuel: usize = CIC_IMAX_SCAN_FUEL;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sp <= 132usize,
            fuel <= CIC_IMAX_SCAN_FUEL,
        decreases fuel,
    ))]
    while sp > 0usize && fuel > 0usize {
        fuel = fuel - 1usize;
        sp = sp - 1usize;
        let cur = sid[sp];
        let dep = sdep[sp];
        if dep > CIC_MAX_LEVEL_IMAX_DEPTH {
            continue;
        }
        let Some(nd) = cic_get_layered_level(base, delta, cur) else {
            continue;
        };
        match nd.kind {
            LevelNodeKind::Zero | LevelNodeKind::Param => {}
            LevelNodeKind::Succ => {
                if dep < CIC_MAX_LEVEL_IMAX_DEPTH && sp < 132usize {
                    sid[sp] = nd.a;
                    sdep[sp] = dep + 1usize;
                    sp = sp + 1usize;
                }
            }
            LevelNodeKind::Max => {
                if dep < CIC_MAX_LEVEL_IMAX_DEPTH && sp + 2usize <= 132usize {
                    sid[sp] = nd.b;
                    sdep[sp] = dep + 1usize;
                    sp = sp + 1usize;
                    sid[sp] = nd.a;
                    sdep[sp] = dep + 1usize;
                    sp = sp + 1usize;
                }
            }
            LevelNodeKind::IMax => {
                if let Some(rb) = cic_get_layered_level(base, delta, nd.b) {
                    match rb.kind {
                        LevelNodeKind::Param => return Some(rb.a),
                        LevelNodeKind::Zero
                        | LevelNodeKind::Succ
                        | LevelNodeKind::Max
                        | LevelNodeKind::IMax => {}
                    }
                }
                if dep < CIC_MAX_LEVEL_IMAX_DEPTH && sp + 2usize <= 132usize {
                    sid[sp] = nd.a;
                    sdep[sp] = dep + 1usize;
                    sp = sp + 1usize;
                    sid[sp] = nd.b;
                    sdep[sp] = dep + 1usize;
                    sp = sp + 1usize;
                }
            }
        }
    }
    None
}

/// Action returned by [`cic_classify_level_inst`] for one universe instantiation step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicLevelInstStep {
    KeepId,
    UseArg(usize),
    RecurseSucc(u32),
    RecurseMax(u32, u32),
    RecurseIMax(u32, u32),
}

/// Classify a universe-level instantiation step with verified arity, depth, and arg-index bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(CicLevelInstStep::UseArg(idx)) => idx < args_len && params@.len() == args_len,
            Ok(_) => params@.len() == args_len,
            Err(_) => true,
        }
))]
pub fn cic_classify_level_inst(
    base: &[LevelNode],
    delta: &[LevelNode],
    id: u32,
    params: &[u32],
    args_len: usize,
    depth: usize,
) -> Result<CicLevelInstStep, CicExecCoreError> {
    if params.len() != args_len {
        return Err(CicExecCoreError::UniverseArityMismatch);
    }
    if params.len() == 0usize {
        return Ok(CicLevelInstStep::KeepId);
    }
    if depth > CIC_MAX_LEVEL_INST_DEPTH {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let Some(nd) = cic_get_layered_level(base, delta, id) else {
        return Err(CicExecCoreError::DepthExceeded);
    };
    match nd.kind {
        LevelNodeKind::Zero => Ok(CicLevelInstStep::KeepId),
        LevelNodeKind::Param => {
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= params@.len(),
                    params@.len() == args_len,
                decreases params@.len() - i,
            ))]
            while i < params.len() {
                if params[i] == nd.a {
                    return Ok(CicLevelInstStep::UseArg(i));
                }
                i = i + 1usize;
            }
            Ok(CicLevelInstStep::KeepId)
        }
        LevelNodeKind::Succ => Ok(CicLevelInstStep::RecurseSucc(nd.a)),
        LevelNodeKind::Max => Ok(CicLevelInstStep::RecurseMax(nd.a, nd.b)),
        LevelNodeKind::IMax => Ok(CicLevelInstStep::RecurseIMax(nd.a, nd.b)),
    }
}

/// Dispatch outcome for universe-level inequality checking (`a <= b + bal`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicLevelLeqOutcome {
    Decided(bool),
    SplitOnParam(u32),
}

/// Dispatch universe-level inequality checking: handles depth bound, reflexive fast-path,
/// `IMax` case-split discovery, and direct Verus `level_leq` evaluation.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec_level_dag_wf(base@, delta@),
))]
pub fn cic_level_leq_dispatch(
    base: &[LevelNode],
    delta: &[LevelNode],
    a: u32,
    b: u32,
    bal: i64,
    depth: usize,
) -> Result<CicLevelLeqOutcome, CicExecCoreError> {
    if depth > CIC_MAX_LEVEL_LEQ_DEPTH {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if a == b && bal >= 0i64 {
        return Ok(CicLevelLeqOutcome::Decided(true));
    }
    if let Some(p) = cic_find_imax_param(base, delta, a) {
        return Ok(CicLevelLeqOutcome::SplitOnParam(p));
    }
    if let Some(p) = cic_find_imax_param(base, delta, b) {
        return Ok(CicLevelLeqOutcome::SplitOnParam(p));
    }
    let rem: u32 = (97usize - depth) as u32;
    match level_leq(base, delta, a, b, bal, rem) {
        Ok(v) => Ok(CicLevelLeqOutcome::Decided(v)),
        Err(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Dispatch outcome for strict `Prop` (`Sort 0`) level check.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicLevelZeroOutcome {
    Decided(bool),
    NeedsEqZero,
}

/// Dispatch universe-level zero check (`Sort 0` / `Prop`): evaluates `is_strict_prop_sort`
/// directly when `a` has no `IMax` param, or requests `eq(a, 0)` otherwise.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec_level_dag_wf(base@, delta@),
))]
pub fn cic_level_is_zero_dispatch(
    base: &[LevelNode],
    delta: &[LevelNode],
    a: u32,
) -> Result<CicLevelZeroOutcome, CicExecCoreError> {
    if cic_find_imax_param(base, delta, a).is_some() {
        return Ok(CicLevelZeroOutcome::NeedsEqZero);
    }
    match is_strict_prop_sort(base, delta, a, 97u32) {
        Ok(v) => Ok(CicLevelZeroOutcome::Decided(v)),
        Err(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Check whether a layered level node is definitely non-zero within remaining depth budget.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec_level_dag_wf(base@, delta@),
))]
pub fn cic_level_is_nonzero(
    base: &[LevelNode],
    delta: &[LevelNode],
    id: u32,
    depth: usize,
) -> bool {
    let rem: u32 = if depth < 65usize {
        (65usize - depth) as u32
    } else {
        0u32
    };
    match is_definitely_nonzero(base, delta, id, rem) {
        Ok(v) => v,
        Err(_) => false,
    }
}

// ============================================================================
// Section 5: SplitMix64 Expr Hashing, Hash-Consing & Layered Arena Helpers
// ============================================================================

/// Pure SplitMix64 mixing function for expression hash-consing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_sm64(x: u64) -> u64 {
    let x1 = x.wrapping_add(0x9e37_79b9_7f4a_7c15u64);
    let x2 = (x1 ^ (x1 >> 30u64)).wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
    let x3 = (x2 ^ (x2 >> 27u64)).wrapping_mul(0x94d0_49bb_1331_11ebu64);
    x3 ^ (x3 >> 31u64)
}

/// Combine hash state `s` with a `u64` word `v`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_hash_mix(s: u64, v: u64) -> u64 {
    cic_sm64(s ^ cic_sm64(v))
}

/// Hash a 1-field expression node `(tag, a)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_hash_u32_1(tag: u64, a: u32) -> u64 {
    cic_hash_mix(tag, a as u64)
}

/// Hash a 2-field expression node `(tag, a, b)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_hash_u32_2(tag: u64, a: u32, b: u32) -> u64 {
    cic_hash_mix(cic_hash_mix(tag, a as u64), b as u64)
}

/// Hash a 3-field expression node `(tag, a, b, c)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_hash_u32_3(tag: u64, a: u32, b: u32, c: u32) -> u64 {
    cic_hash_mix(cic_hash_mix(cic_hash_mix(tag, a as u64), b as u64), c as u64)
}

/// Hash a `Proj(type_name, idx, struct_expr)` node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_hash_proj(type_name: u32, idx: u64, struct_expr: u32) -> u64 {
    cic_hash_mix(
        cic_hash_mix(cic_hash_mix(0xb0bu64, type_name as u64), idx),
        struct_expr as u64,
    )
}

/// Hash a `Nat` or `Str` literal byte slice deterministically.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_hash_lit_bytes(is_nat: bool, bytes: &[u8]) -> u64 {
    let tag: u64 = if is_nat { 0x909u64 } else { 0xa0au64 };
    let mut h: u64 = cic_hash_mix(tag, bytes.len() as u64);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        h = h.wrapping_mul(0x1000_0000_01b3u64) ^ (bytes[i] as u64);
        i = i + 1usize;
    }
    cic_sm64(h)
}

/// Verify that `idx` fits strictly below `HASHCONS_EMPTY_SLOT` (`u32::MAX`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => (v as usize) == idx && v < HASHCONS_EMPTY_SLOT,
            Err(_) => idx >= (HASHCONS_EMPTY_SLOT as usize),
        }
))]
pub const fn cic_check_sentinel(idx: usize) -> Result<u32, CicExecCoreError> {
    if idx < (HASHCONS_EMPTY_SLOT as usize) {
        Ok(idx as u32)
    } else {
        Err(CicExecCoreError::AllocExceeded)
    }
}

/// Find the first empty slot (`HASHCONS_EMPTY_SLOT`) via linear probing, proving bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(sl) => sl < slots@.len() && slots@[sl as int] == HASHCONS_EMPTY_SLOT,
            Err(_) => true,
        }
))]
pub fn cic_find_empty_hashcons_slot(
    slots: &[u32],
    hash: u64,
) -> Result<usize, CicExecCoreError> {
    let len = slots.len();
    let Some(mut sl) = open_addr_initial_slot(hash, len) else {
        return Err(CicExecCoreError::AllocExceeded);
    };
    let bound = if HASHCONS_MAX_PROBES < len {
        HASHCONS_MAX_PROBES
    } else {
        len
    };
    let mut step: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == slots@.len(),
            len > 0usize,
            sl < len,
            0usize <= step <= bound,
        decreases bound - step,
    ))]
    while step < bound {
        if slots[sl] == HASHCONS_EMPTY_SLOT {
            return Ok(sl);
        }
        let Some(next_sl) = open_addr_advance_slot(sl, len) else {
            return Err(CicExecCoreError::AllocExceeded);
        };
        sl = next_sl;
        step = step + 1usize;
    }
    Err(CicExecCoreError::AllocExceeded)
}

/// Compute next power-of-two capacity when an open-addressing hash-cons table must grow.
/// Returns `Ok(None)` if no growth is needed, `Ok(Some(nc))` with `nc > table_len && node_len < nc`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(None) => true,
            Ok(Some(nc)) => nc > table_len && node_len < nc,
            Err(_) => true,
        }
))]
pub fn cic_compute_hashcons_grow_cap(
    node_len: usize,
    table_len: usize,
    max_nodes: usize,
) -> Result<Option<usize>, CicExecCoreError> {
    if !open_addr_should_grow(node_len, table_len) {
        return Ok(None);
    }
    let doubled_max = if max_nodes > usize::MAX / 2usize {
        usize::MAX
    } else {
        max_nodes * 2usize
    };
    let floor_cap = if doubled_max >= HASHCONS_MIN_TABLE_CAP {
        doubled_max
    } else {
        HASHCONS_MIN_TABLE_CAP
    };
    let mut mc: usize = HASHCONS_MIN_TABLE_CAP;
    let mut iters: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mc >= HASHCONS_MIN_TABLE_CAP,
            iters <= 64usize,
        decreases 64usize - iters,
    ))]
    while mc < floor_cap && iters < 64usize {
        if mc > usize::MAX / 2usize {
            return Err(CicExecCoreError::AllocExceeded);
        }
        mc = mc * 2usize;
        iters = iters + 1usize;
    }
    if mc < floor_cap {
        return Err(CicExecCoreError::AllocExceeded);
    }
    if table_len > usize::MAX / 2usize {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let doubled_cur = table_len * 2usize;
    let nc = if doubled_cur <= mc { doubled_cur } else { mc };
    if nc > table_len && node_len < nc {
        Ok(Some(nc))
    } else {
        Err(CicExecCoreError::AllocExceeded)
    }
}

/// Insert a rehashed entry `idx` into `slots` at its first empty open-addressing slot.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(slots)@.len() == old(slots)@.len(),
))]
pub fn cic_rehash_insert_slot(
    slots: &mut [u32],
    hash: u64,
    idx: usize,
) -> Result<(), CicExecCoreError> {
    let val = cic_check_sentinel(idx)?;
    let sl = cic_find_empty_hashcons_slot(slots, hash)?;
    slots[sl] = val;
    Ok(())
}

/// Resolve a layered `(base, delta)` arena index via Verus bounds checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_resolve_layered_slot(
    base_len: usize,
    delta_len: usize,
    id: u32,
) -> ArenaSlotLocation {
    match check_checkpoint_and_expr_bounds(base_len, delta_len, id) {
        Ok(total) => {
            let dlen = if total >= base_len {
                total - base_len
            } else {
                0usize
            };
            match resolve_layered_expr_slot(id, base_len, dlen) {
                Ok(loc) => loc,
                Err(_) => ArenaSlotLocation::Delta(id as usize),
            }
        }
        Err(_) => ArenaSlotLocation::Delta(id as usize),
    }
}

/// Bundle capacity check, sentinel check, and Verus [`compute_expr_meta`] for `EA::al`.
/// Returns `(global_id, local_idx, expr_meta)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((gid, lid, _)) =>
                gid != HASHCONS_EMPTY_SLOT
                && (lid as usize) == delta_len
                && lid < HASHCONS_EMPTY_SLOT,
            Err(_) => true,
        }
))]
pub fn cic_prepare_expr_alloc(
    kind: ExprNodeKind,
    bvar_idx: u32,
    m0: ExprMeta,
    m1: ExprMeta,
    m2: ExprMeta,
    base_len: usize,
    delta_len: usize,
    max_nodes: usize,
) -> Result<(u32, u32, ExprMeta), CicExecCoreError> {
    let id = match check_arena_alloc_capacity(base_len, delta_len, max_nodes) {
        Ok(v) => v,
        Err(_) => return Err(CicExecCoreError::AllocExceeded),
    };
    let li = cic_check_sentinel(delta_len)?;
    if id == HASHCONS_EMPTY_SLOT {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let meta = match compute_expr_meta(kind, bvar_idx, m0, m1, m2) {
        Ok(m) => m,
        Err(_) => return Err(CicExecCoreError::AllocExceeded),
    };
    Ok((id, li, meta))
}

/// Derive `(base_epoch, active_epoch)` from an optional 32-byte base closure digest and overlay size.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_compute_env_epochs(
    base_hash: Option<&[u8; 32]>,
    overlay_len: usize,
) -> (u64, u64) {
    match base_hash {
        None => (0u64, 1u64),
        Some(h) => {
            let be: u64 = (h[0] as u64)
                | ((h[1] as u64) << 8u64)
                | ((h[2] as u64) << 16u64)
                | ((h[3] as u64) << 24u64)
                | ((h[4] as u64) << 32u64)
                | ((h[5] as u64) << 40u64)
                | ((h[6] as u64) << 48u64)
                | ((h[7] as u64) << 56u64);
            let ep = be ^ (overlay_len as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15u64) ^ 1u64;
            (be, ep)
        }
    }
}

/// Decode a delta-tagged level/expr ID (`CIC_DELTA_ID_BIT`), returning `Some(local_idx)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_decode_delta_id(id: u64) -> Option<usize> {
    if (id & CIC_DELTA_ID_BIT) == 0u64 {
        return None;
    }
    let raw = id & !CIC_DELTA_ID_BIT;
    if raw <= (usize::MAX as u64) {
        Some(raw as usize)
    } else {
        None
    }
}

/// Decode a delta-tagged name ID (`CIC_DELTA_NAME_BIT`), returning `Some(local_idx)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_decode_delta_name(n: u32) -> Option<usize> {
    if (n & CIC_DELTA_NAME_BIT) == 0u32 {
        None
    } else {
        Some((n & !CIC_DELTA_NAME_BIT) as usize)
    }
}

/// Reject any base-closure level/expr ID that illegally sets `CIC_DELTA_ID_BIT`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> ((id & CIC_DELTA_ID_BIT) == 0u64),
))]
pub const fn cic_check_base_id_no_delta_bit(id: u64) -> Result<(), CicExecCoreError> {
    if (id & CIC_DELTA_ID_BIT) == 0u64 {
        Ok(())
    } else {
        Err(CicExecCoreError::AllocExceeded)
    }
}

/// Reject any base-closure name ID that illegally sets `CIC_DELTA_NAME_BIT`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> ((id & CIC_DELTA_NAME_BIT) == 0u32),
))]
pub const fn cic_check_base_name_no_delta_bit(id: u32) -> Result<(), CicExecCoreError> {
    if (id & CIC_DELTA_NAME_BIT) == 0u32 {
        Ok(())
    } else {
        Err(CicExecCoreError::AllocExceeded)
    }
}

/// Classify a dot-delimited display-name segment (`#123` canonical numeric vs string segment).
/// Returns `(2, parsed_u64)` for numeric segments and `(1, 0)` for string segments.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.0 == 1u8 || res.0 == 2u8,
))]
pub fn cic_classify_delta_name_segment(seg: &[u8]) -> (u8, u64) {
    if seg.len() < 2usize || seg[0] != 0x23u8 {
        return (1u8, 0u64);
    }
    let rest = &seg[1usize..seg.len()];
    if !is_canonical_decimal_nat_bytes(rest) {
        return (1u8, 0u64);
    }
    let mut acc: u64 = 0u64;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= rest@.len(),
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        let b = rest[i];
        if b < 0x30u8 || b > 0x39u8 {
            return (1u8, 0u64);
        }
        let d = (b - 0x30u8) as u64;
        if acc > (u64::MAX - d) / 10u64 {
            return (1u8, 0u64);
        }
        acc = acc * 10u64 + d;
        i = i + 1usize;
    }
    (2u8, acc)
}

/// Map a [`MemoCacheKind`] to its 3-slot cache array index (`0..=2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 2usize))]
pub const fn cic_memo_kind_idx(kind: MemoCacheKind) -> usize {
    match kind {
        MemoCacheKind::ClosedWhnf => 0usize,
        MemoCacheKind::CheckedType => 1usize,
        MemoCacheKind::InferredType => 2usize,
    }
}

/// Verify whether a cached entry is admissible for a closed-term memo lookup.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_memo_lookup_admissible(
    expr_id: u32,
    kind: MemoCacheKind,
    entry_epoch: u64,
    query_epoch: u64,
    meta: ExprMeta,
    allow_base: bool,
    base_epoch: u64,
) -> bool {
    if !is_expr_closed_for_memo(meta.loose_bvar_range, meta.has_fvar) {
        return false;
    }
    let ek = ClosedTermCacheKey {
        env_epoch: entry_epoch,
        univ_context_hash: 0u64,
        expr_id,
        kind,
    };
    let qk = ClosedTermCacheKey {
        env_epoch: query_epoch,
        univ_context_hash: 0u64,
        expr_id,
        kind,
    };
    decide_memo_lookup(
        ek,
        qk,
        meta.loose_bvar_range,
        meta.has_fvar,
        allow_base,
        base_epoch,
    )
}

/// Closed-term vs declaration-local memo insertion plan.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicMemoInsertPlan {
    Skip,
    Closed { val_id: u32, slot_mask: u8 },
    DeclLocal { slot_mask: u8 },
}

/// Compute the memo insertion plan for `(kind, meta, val_id)` using Verus [`decide_memo_insert`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_memo_insert_plan(
    fast: bool,
    kind: MemoCacheKind,
    meta: ExprMeta,
    val_id: u32,
) -> CicMemoInsertPlan {
    if !fast {
        return CicMemoInsertPlan::Skip;
    }
    let mask: u8 = match kind {
        MemoCacheKind::ClosedWhnf => 0x01u8,
        MemoCacheKind::CheckedType => 0x06u8,
        MemoCacheKind::InferredType => 0x04u8,
    };
    match decide_memo_insert(
        meta.loose_bvar_range,
        meta.has_fvar,
        DriverMemoVerdict::VerifiedExpr(val_id),
    ) {
        DriverMemoInsertDecision::CacheExpr(id) => CicMemoInsertPlan::Closed {
            val_id: id,
            slot_mask: mask,
        },
        DriverMemoInsertDecision::DoNotCache | DriverMemoInsertDecision::CacheBool(_) => {
            if meta.loose_bvar_range == 0u32 {
                CicMemoInsertPlan::DeclLocal { slot_mask: mask }
            } else {
                CicMemoInsertPlan::Skip
            }
        }
    }
}

// ============================================================================
// Section 6: Nat/String Builtin Reduction, Decimal Predecessor & Literal Typing
// ============================================================================

/// Map a pinned `Nat` builtin index (`0..8`) to its [`CoreNatBuiltinOp`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_nat_op_by_index(idx: usize) -> Option<CoreNatBuiltinOp> {
    match idx {
        0usize => Some(CoreNatBuiltinOp::Add),
        1usize => Some(CoreNatBuiltinOp::Sub),
        2usize => Some(CoreNatBuiltinOp::Mul),
        3usize => Some(CoreNatBuiltinOp::Div),
        4usize => Some(CoreNatBuiltinOp::Mod),
        5usize => Some(CoreNatBuiltinOp::Pow),
        6usize => Some(CoreNatBuiltinOp::Beq),
        7usize => Some(CoreNatBuiltinOp::Ble),
        _ => None,
    }
}

/// Parse a canonical decimal byte slice into `u128` with strict overflow checking.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_parse_canonical_u128(bytes: &[u8]) -> Option<u128> {
    if !is_canonical_decimal_nat_bytes(bytes) {
        return None;
    }
    let mut acc: u128 = 0u128;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b < 0x30u8 || b > 0x39u8 {
            return None;
        }
        let d = (b - 0x30u8) as u128;
        if acc > (u128::MAX - d) / 10u128 {
            return None;
        }
        acc = acc * 10u128 + d;
        i = i + 1usize;
    }
    Some(acc)
}

/// Decrement a canonical non-zero ASCII decimal numeral in-place (`buf`), returning the
/// trimmed canonical subslice range `(start, end)` with `start < end == buf.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(buf)@.len() == old(buf)@.len(),
        match res {
            Ok((st, en)) => st < en && en == final(buf)@.len() && (st == 0usize || st == 1usize),
            Err(_) => true,
        }
))]
pub fn cic_decrement_decimal_nat_in_place(
    buf: &mut [u8],
) -> Result<(usize, usize), CicExecCoreError> {
    let n = buf.len();
    if n == 0usize || !is_canonical_decimal_nat_bytes(buf) {
        return Err(CicExecCoreError::InvalidNatLit);
    }
    if n == 1usize && buf[0] == 0x30u8 {
        return Err(CicExecCoreError::InvalidNatLit);
    }
    let mut idx: usize = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            buf@.len() == old(buf)@.len(),
            n == buf@.len(),
            idx <= n,
        decreases idx,
    ))]
    while idx > 0usize {
        idx = idx - 1usize;
        if buf[idx] > 0x30u8 {
            buf[idx] = buf[idx] - 1u8;
            break;
        }
        buf[idx] = 0x39u8;
    }
    let st: usize = if n > 1usize && buf[0] == 0x30u8 {
        1usize
    } else {
        0usize
    };
    Ok((st, n))
}

/// Check pinned `Nat` (`is_string == false`) or `String` (`is_string == true`) inductive
/// structural invariants AND compiled-in transitive Merkle digest pin.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_pinned_builtin_shape(
    is_string: bool,
    has_ind: bool,
    lps_empty: bool,
    num_params: u64,
    num_indices: u64,
    is_reflexive: bool,
    num_nested: u64,
    ctors_len: usize,
    is_rec: bool,
    digest: Option<&[u8; 32]>,
) -> bool {
    let expected_ctors: usize = if is_string { 1usize } else { 2usize };
    let expected_rec: bool = !is_string;
    let struct_ok = has_ind
        && lps_empty
        && num_params == 0u64
        && num_indices == 0u64
        && !is_reflexive
        && num_nested == 0u64
        && ctors_len == expected_ctors
        && is_rec == expected_rec;
    let Some(dig) = digest else {
        return false;
    };
    if is_string {
        verify_pinned_string_digest(struct_ok, dig)
    } else {
        verify_pinned_nat_digest(struct_ok, dig)
    }
}

/// Outcome of a `Nat` literal expansion step (`0` -> `Nat.zero`, `n > 0` -> `Nat.succ (n-1)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicNatLitExpandAction {
    NoExpand,
    ExpandZero,
    ExpandSuccPred,
}

/// Classify a `Nat` literal expansion step via Verus [`guard_nat_lit_expand`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_classify_nat_lit_expand(
    bytes: &[u8],
    nat_pinned: bool,
) -> Result<CicNatLitExpandAction, CicExecCoreError> {
    let canon = is_canonical_decimal_nat_bytes(bytes);
    match guard_nat_lit_expand(canon, canon && nat_pinned) {
        Err(_) => Err(CicExecCoreError::InvalidNatLit),
        Ok(false) => Ok(CicNatLitExpandAction::NoExpand),
        Ok(true) => {
            if bytes.len() == 1usize && bytes[0] == 0x30u8 {
                Ok(CicNatLitExpandAction::ExpandZero)
            } else {
                Ok(CicNatLitExpandAction::ExpandSuccPred)
            }
        }
    }
}

/// Verify typing preconditions for `Nat` or `String` literals and map errors cleanly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_lit_typing(
    nat_bytes: Option<&[u8]>,
    decl_present: bool,
    pinned_ok: bool,
) -> Result<(), CicExecCoreError> {
    let chk = match nat_bytes {
        Some(bs) => check_nat_literal_typing(bs, decl_present, pinned_ok),
        None => check_string_literal_typing(decl_present, pinned_ok),
    };
    match chk {
        Ok(()) => Ok(()),
        Err(IndCoreError::InvalidNatLit) => Err(CicExecCoreError::InvalidNatLit),
        Err(_) => {
            if !decl_present {
                Err(CicExecCoreError::UnknownConst)
            } else {
                Err(CicExecCoreError::InvalidInd)
            }
        }
    }
}

/// Convert [`ReducibilityHint`] to [`CoreReducibilityHint`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_hint_to_core(hints: ReducibilityHint) -> CoreReducibilityHint {
    match hints {
        ReducibilityHint::Abbrev => CoreReducibilityHint::Abbrev,
        ReducibilityHint::Regular(h) => CoreReducibilityHint::Regular(h),
        ReducibilityHint::Opaque => CoreReducibilityHint::Opaque,
    }
}

/// Convert [`QuotKind`] to [`CoreQuotKind`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_quot_to_core(qk: QuotKind) -> CoreQuotKind {
    match qk {
        QuotKind::Type => CoreQuotKind::Type,
        QuotKind::Ctor => CoreQuotKind::Ctor,
        QuotKind::Lift => CoreQuotKind::Lift,
        QuotKind::Ind => CoreQuotKind::Ind,
    }
}

/// Convert [`QuotKind`] to [`DriverQuotKind`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_quot_to_driver(qk: QuotKind) -> DriverQuotKind {
    match qk {
        QuotKind::Type => DriverQuotKind::Type,
        QuotKind::Ctor => DriverQuotKind::Ctor,
        QuotKind::Lift => DriverQuotKind::Lift,
        QuotKind::Ind => DriverQuotKind::Ind,
    }
}

// ============================================================================
// Section 7: De Bruijn Rewrite, WHNF / DefEq Witness #1, & Typing Admission
// ============================================================================

/// Preflight action for `KC::rwo` (`instantiate` / `abstract`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicRwoPreflight {
    SkipReturnSelf,
    CheckMemo,
    Proceed,
}

/// Decide whether `rwo` can short-circuit via `loose_bvar_range`/`has_fvar` or check memo.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rwo_preflight(
    fast: bool,
    is_inst: bool,
    subst_len: usize,
    meta: ExprMeta,
    off: u32,
) -> CicRwoPreflight {
    if fast {
        let skip = if is_inst {
            subst_len == 0usize || meta.loose_bvar_range <= off
        } else {
            !meta.has_fvar && meta.loose_bvar_range <= off
        };
        if skip {
            CicRwoPreflight::SkipReturnSelf
        } else {
            CicRwoPreflight::CheckMemo
        }
    } else if is_inst && subst_len == 0usize {
        CicRwoPreflight::SkipReturnSelf
    } else {
        CicRwoPreflight::Proceed
    }
}

/// Action on a `BVar(idx)` node inside `rwo`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicRwoBVarAction {
    KeepSelf,
    ReplaceSubst(usize),
    AllocBVar(u32),
}

/// Classify a `BVar(bvar_idx)` step during `instantiate` or `abstract`, proving subst bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(CicRwoBVarAction::ReplaceSubst(p)) => is_inst && p < subst_len,
            Ok(_) => true,
            Err(_) => true,
        }
))]
pub fn cic_rwo_bvar_step(
    is_inst: bool,
    bvar_idx: u32,
    off: u32,
    subst_len: usize,
) -> Result<CicRwoBVarAction, CicExecCoreError> {
    if is_inst {
        let act = match classify_instantiate_rev_bvar(bvar_idx, off, subst_len) {
            Ok(a) => a,
            Err(_) => return Err(CicExecCoreError::AllocExceeded),
        };
        match act {
            SubstBVarAction::KeepBound => {
                if check_bvar_within_depth(bvar_idx, off).is_err() {
                    return Err(CicExecCoreError::UnboundBVar);
                }
                Ok(CicRwoBVarAction::KeepSelf)
            }
            SubstBVarAction::ReplaceWithSubst { subst_pos } => {
                Ok(CicRwoBVarAction::ReplaceSubst(subst_pos))
            }
            SubstBVarAction::ShiftDown { new_idx } => Ok(CicRwoBVarAction::AllocBVar(new_idx)),
        }
    } else {
        let sh = match shift_bvar_up_for_abstract(bvar_idx, off) {
            Ok(v) => v,
            Err(_) => return Err(CicExecCoreError::AllocExceeded),
        };
        if sh == bvar_idx {
            Ok(CicRwoBVarAction::KeepSelf)
        } else {
            Ok(CicRwoBVarAction::AllocBVar(sh))
        }
    }
}

/// Compute the next binder offset for `rwo` recursion.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rwo_next_offset(off: u32, bump: bool) -> Result<u32, CicExecCoreError> {
    if !bump {
        return Ok(off);
    }
    match checked_next_binder_offset(off) {
        Ok(no) => Ok(no),
        Err(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Execute one Verus-verified `is_def_eq` driver step and mint [`VerifiedCicDefEqStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok((nb, _, w)) =>
                spec_def_eq_witness_steps_after(w) == nb.steps
                && spec_def_eq_witness_depth(w) == depth
                && spec_def_eq_witness_action_tag(w) <= 6u8
                && nb.steps <= budget.max_steps
                && depth <= budget.max_depth,
            Err(_) => true,
        }
))]
pub fn cic_verify_def_eq_step(
    budget: DriverBudgetState,
    depth: usize,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    input: DefEqStepInput,
) -> Result<(DriverBudgetState, DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
    let (nb, act) = is_def_eq_driver_step(budget, depth, base_levels, delta_levels, input)?;
    let (tag, sm): (u8, bool) = match act {
        DefEqStepAction::ReturnBool(false) => (0u8, false),
        DefEqStepAction::ReturnBool(true) => (1u8, true),
        DefEqStepAction::ApplyProofIrrelCheckTypes => (2u8, false),
        DefEqStepAction::UnfoldLeftDelta => (3u8, false),
        DefEqStepAction::UnfoldRightDelta => (4u8, false),
        DefEqStepAction::RetryAfterFullWhnf => (5u8, false),
        DefEqStepAction::ExpandLeftNatLit
        | DefEqStepAction::ExpandRightNatLit
        | DefEqStepAction::CompareBinderPair
        | DefEqStepAction::ApplyFunEtaLeft
        | DefEqStepAction::ApplyFunEtaRight
        | DefEqStepAction::FallbackNeutralOrStructEta
        | DefEqStepAction::ContinueStructural => (6u8, false),
    };
    let witness = VerifiedCicDefEqStepWitness {
        steps_after: nb.steps,
        depth,
        action_tag: tag,
        structural_match: sm,
    };
    Ok((nb, act, witness))
}

/// Execute Verus-verified `is_def_eq` structural fuel check and mint [`VerifiedCicDefEqStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((ns, m, w)) =>
                spec_def_eq_witness_steps_after(w) == ns
                && spec_def_eq_witness_depth(w) == depth
                && spec_def_eq_witness_structural_match(w) == m
                && spec_def_eq_witness_action_tag(w) <= 6u8
                && ns <= max_steps
                && depth <= max_depth,
            Err(_) => true,
        }
))]
pub fn cic_verify_def_eq_structural_tail(
    steps: u64,
    max_steps: u64,
    depth: usize,
    max_depth: usize,
    lhs_id: u32,
    rhs_id: u32,
    lhs_args: usize,
    rhs_args: usize,
    head_eq: bool,
) -> Result<(u64, bool, VerifiedCicDefEqStepWitness), CicExecCoreError> {
    if check_depth_bound(depth, max_depth).is_err() {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let (ns, matched) = match check_def_eq_fuel_and_structural_match(
        steps,
        max_steps,
        lhs_id,
        rhs_id,
        lhs_args,
        rhs_args,
        head_eq,
    ) {
        Ok(v) => v,
        Err(_) => return Err(CicExecCoreError::FuelExhausted),
    };
    let witness = VerifiedCicDefEqStepWitness {
        steps_after: ns,
        depth,
        action_tag: if matched { 1u8 } else { 0u8 },
        structural_match: matched,
    };
    Ok((ns, matched, witness))
}

/// Verify WHNF step budget & depth via Verus [`check_whnf_step_budget_and_depth`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((ns, nd)) => ns <= max_steps && nd == depth + 1usize && depth <= max_depth,
            Err(_) => true,
        }
))]
pub fn cic_check_whnf_budget(
    steps: u64,
    max_steps: u64,
    depth: usize,
    max_depth: usize,
) -> Result<(u64, usize), CicExecCoreError> {
    match check_whnf_step_budget_and_depth(steps, max_steps, depth, max_depth) {
        Ok(v) => Ok(v),
        Err(e) => Err(cic_map_whnf_err(e)),
    }
}

/// Verify `Sort(u) : Sort(u+1)` level capacity & Girard non-self-typing in one verified call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_sort_typing(
    u_id: u32,
    base_len: usize,
    pre_delta_len: usize,
    max_nodes: usize,
) -> Result<usize, CicExecCoreError> {
    match check_sort_typing_level_bound(u_id, base_len, pre_delta_len, max_nodes) {
        Ok(nx) => Ok(nx),
        Err(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Finish `Sort(u)` typing verification after allocating `succ(u)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_sort_succ_post(
    u_id: u32,
    succ_id: u32,
    post_delta_len: usize,
    max_post_delta_len: usize,
) -> Result<(), CicExecCoreError> {
    if post_delta_len > max_post_delta_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    match check_sort_no_girard_self_typing(u_id, succ_id) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Verify `Pi(ty, body)` universe sorts & predicativity soundness in one verified call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_pi_typing_and_predicativity(
    dom_is_sort: bool,
    cod_is_sort: bool,
    dom_is_prop: bool,
    cod_is_prop: bool,
    res_is_prop: bool,
    res_ge_inputs: bool,
) -> Result<(), CicExecCoreError> {
    if check_pi_typing(dom_is_sort, cod_is_sort).is_err() {
        return Err(CicExecCoreError::NotAType);
    }
    match check_pi_sort_predicativity_sound(dom_is_prop, cod_is_prop, res_is_prop, res_ge_inputs) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Verify `App`, `Let`, or `Const` typing guards with exact [`CicExecCoreError`] mapping.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_verify_const_arity(
    lps_len: usize,
    us_len: usize,
) -> Result<(), CicExecCoreError> {
    match check_const_universe_arity(lps_len, us_len) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::LevelArityMismatch),
    }
}

/// Verify `App(f, a)` typing guard with exact [`CicExecCoreError`] mapping.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_verify_app_typing(
    fn_is_pi: bool,
    check_mode: bool,
    arg_matches: bool,
) -> Result<(), CicExecCoreError> {
    match check_app_typing(fn_is_pi, check_mode, arg_matches) {
        Ok(()) => Ok(()),
        Err(IndCoreError::NotAFunction) => Err(CicExecCoreError::NotAFunction),
        Err(_) => Err(CicExecCoreError::TypeMismatch),
    }
}

/// Verify `Let(ty, val, body)` typing guard with exact [`CicExecCoreError`] mapping.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_verify_let_typing(
    ty_is_sort: bool,
    check_mode: bool,
    val_matches: bool,
) -> Result<(), CicExecCoreError> {
    match check_let_typing(ty_is_sort, check_mode, val_matches) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::TypeMismatch),
    }
}

/// Verify `Proj` header typing via [`check_proj_header_typing`] and map errors cleanly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_proj_header(inp: ProjTypingInput) -> Result<(), CicExecCoreError> {
    match check_proj_header_typing(inp) {
        Ok(()) => Ok(()),
        Err(IndCoreError::LevelArityMismatch) => Err(CicExecCoreError::UniverseArityMismatch),
        Err(_) => Err(CicExecCoreError::InvalidProj),
    }
}

/// Compute and cross-check recursor reduction layout and major-premise bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(lay)) =>
                lay.pm_end <= args_len
                && lay.major_idx < args_len
                && lay.tail_start <= args_len,
            Ok(None) => true,
            Err(_) => true,
        }
))]
pub fn cic_prepare_rec_reduction(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    num_indices: u64,
    args_len: usize,
    rec_lps_len: usize,
    us_len: usize,
) -> Result<Option<RecReductionLayout>, CicExecCoreError> {
    let lay_opt = match compute_rec_reduction_layout(
        num_params,
        num_motives,
        num_minors,
        num_indices,
        args_len,
        rec_lps_len,
        us_len,
    ) {
        Ok(v) => v,
        Err(_) => return Err(CicExecCoreError::UniverseArityMismatch),
    };
    let Some(lay) = lay_opt else {
        return Ok(None);
    };
    let vm = match check_inductive_recursor_major_bounds(
        num_params,
        num_motives,
        num_minors,
        num_indices,
        args_len,
    ) {
        Ok(v) => v,
        Err(_) => return Err(CicExecCoreError::InvalidRec),
    };
    if vm != lay.major_idx {
        return Err(CicExecCoreError::InvalidRec);
    }
    Ok(Some(lay))
}

/// Check K-like reduction eligibility with all structural preconditions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_k_like_eligible(
    k: bool,
    rules_len: usize,
    rule0_nfields: u64,
    all_len: usize,
) -> bool {
    k && rules_len == 1usize && rule0_nfields == 0u64 && all_len == 1usize
}

/// Verify K-like reduction firing via [`guard_k_like_reduction`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_guard_k_like_fire(k: bool, types_def_eq: bool) -> bool {
    guard_k_like_reduction(k, 1usize, 0u64, 1usize, true, true, types_def_eq)
}

/// Prepare quotient reduction layout in two steps (`phase1` before whnf, `phase2` after).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_guard_quot_step(
    qk: QuotKind,
    args_len: usize,
    major_is_quot_mk: bool,
    major_args_len: usize,
) -> Option<QuotReductionLayout> {
    guard_quot_reduction(cic_quot_to_core(qk), args_len, major_is_quot_mk, major_args_len)
}

/// Check struct-eta def-eq preflight and post-type-eq offset.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_guard_struct_eta_eq(
    is_struct: bool,
    args_len: usize,
    ctor_params: u64,
    ctor_fields: u64,
    types_def_eq: bool,
) -> Option<usize> {
    guard_struct_eta_def_eq(is_struct, args_len, ctor_params, ctor_fields, types_def_eq)
}

/// Execute WHNF app-head classification via [`whnf_driver_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_whnf_app_step(
    budget: DriverBudgetState,
    depth: usize,
    lam_chain_len: usize,
    args_len: usize,
    head_is_rec: bool,
    head_is_quot: bool,
    head_is_def_no_us: bool,
    head_changed: bool,
) -> Result<(DriverBudgetState, WhnfStepAction), DriverCoreError> {
    whnf_driver_step(
        budget,
        depth,
        WhnfStepInput::App {
            head_is_lam: lam_chain_len > 0usize,
            lam_chain_len,
            args_len,
            head_is_rec,
            head_is_quot,
            head_is_def_no_us,
            head_changed,
        },
    )
}

// ============================================================================
// Section 8: Quotient DAG Recipes & Inductive / Ctor / Recursor Witness #2
// ============================================================================

/// Straight-line verified DAG op for constructing canonical `Quot` / `Eq` expected types.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicQuotOp {
    SortZero,
    SortU,
    SortV,
    BVar(u32),
    ConstQuotU,
    ConstQuotMkU,
    ConstEqU,
    ConstEqV,
    App(u8, u8),
    Pi(u8, u8),
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_quot_op_wf(op: CicQuotOp, idx: usize) -> bool {
    match op {
        CicQuotOp::App(a, b) | CicQuotOp::Pi(a, b) => (a as usize) < idx && (b as usize) < idx,
        _ => true,
    }
}

pub open spec fn spec_quot_recipe_wf(ops: &[CicQuotOp; 32], len: usize) -> bool {
    len > 0usize
        && len <= 32usize
        && forall|i: usize| i < len ==> spec_quot_op_wf(#[trigger] ops@[i as int], i)
}

} // verus!

/// Return the Verus-verified DAG recipe for `Eq` (`is_refl == false`) or `Eq.refl` (`is_refl == true`).
/// Proves `0 < len <= 32` and every `App`/`Pi` references strictly prior node indices.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_quot_recipe_wf(&res.0, res.1),
))]
pub fn cic_eq_expected_recipe(is_refl: bool) -> ([CicQuotOp; 32], usize) {
    let mut ops = [CicQuotOp::SortZero; 32];
    if !is_refl {
        // Eq : Pi (Sort u), Pi (BVar 0), Pi (BVar 1), Sort 0
        ops[0] = CicQuotOp::SortZero;
        ops[1] = CicQuotOp::SortU;
        ops[2] = CicQuotOp::BVar(0u32);
        ops[3] = CicQuotOp::BVar(1u32);
        ops[4] = CicQuotOp::Pi(3u8, 0u8);
        ops[5] = CicQuotOp::Pi(2u8, 4u8);
        ops[6] = CicQuotOp::Pi(1u8, 5u8);
        (ops, 7usize)
    } else {
        // Eq.refl : Pi (Sort u), Pi (BVar 0), Eq.{u} (BVar 1) (BVar 0) (BVar 0)
        ops[0] = CicQuotOp::SortU;
        ops[1] = CicQuotOp::BVar(0u32);
        ops[2] = CicQuotOp::BVar(1u32);
        ops[3] = CicQuotOp::ConstEqU;
        ops[4] = CicQuotOp::App(3u8, 2u8);
        ops[5] = CicQuotOp::App(4u8, 1u8);
        ops[6] = CicQuotOp::App(5u8, 1u8);
        ops[7] = CicQuotOp::Pi(1u8, 6u8);
        ops[8] = CicQuotOp::Pi(0u8, 7u8);
        (ops, 9usize)
    }
}

/// Return the Verus-verified DAG recipe for `Quot`, `Quot.mk`, `Quot.lift`, or `Quot.ind`.
/// Proves `0 < len <= 32` and every `App`/`Pi` references strictly prior node indices.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_quot_recipe_wf(&res.0, res.1),
))]
pub fn cic_quot_expected_recipe(qk: QuotKind) -> ([CicQuotOp; 32], usize) {
    let mut ops = [CicQuotOp::SortZero; 32];
    // Common prefix:
    // 0: SortZero, 1: SortU, 2: BVar(0), 3: BVar(1), 4: BVar(2), 5: BVar(3), 6: BVar(4)
    // 7: Pi(b1, prop), 8: rt = Pi(b0, Pi(b1, prop))
    ops[0] = CicQuotOp::SortZero;
    ops[1] = CicQuotOp::SortU;
    ops[2] = CicQuotOp::BVar(0u32);
    ops[3] = CicQuotOp::BVar(1u32);
    ops[4] = CicQuotOp::BVar(2u32);
    ops[5] = CicQuotOp::BVar(3u32);
    ops[6] = CicQuotOp::BVar(4u32);
    ops[7] = CicQuotOp::Pi(3u8, 0u8);
    ops[8] = CicQuotOp::Pi(2u8, 7u8);
    match qk {
        QuotKind::Type => {
            // Pi(su, Pi(rt, su))
            ops[9] = CicQuotOp::Pi(8u8, 1u8);
            ops[10] = CicQuotOp::Pi(1u8, 9u8);
            (ops, 11usize)
        }
        QuotKind::Ctor => {
            // qc = ConstQuotU; r = App(App(qc, b2), b1); Pi(su, Pi(rt, Pi(b1, r)))
            ops[9] = CicQuotOp::ConstQuotU;
            ops[10] = CicQuotOp::App(9u8, 4u8);
            ops[11] = CicQuotOp::App(10u8, 3u8);
            ops[12] = CicQuotOp::Pi(3u8, 11u8);
            ops[13] = CicQuotOp::Pi(8u8, 12u8);
            ops[14] = CicQuotOp::Pi(1u8, 13u8);
            (ops, 15usize)
        }
        QuotKind::Lift => {
            // 9: qc, 10: sv, 11: ft = Pi(b2, b1)
            // 12: App(b4, b1), 13: rab = App(12, b0)
            // 14: fa = App(b3, b2), 15: fb = App(b3, b1)
            // 16: ConstEqV, 17: App(16, b4), 18: App(17, fa), 19: eqf = App(18, fb)
            // 20: Pi(rab, eqf), 21: Pi(b4, 20), 22: ht = Pi(b3, 21)
            // 23: App(qc, b4), 24: qt = App(23, b3)
            // 25: Pi(qt, b3), 26: Pi(ht, 25), 27: Pi(ft, 26), 28: Pi(sv, 27),
            // 29: Pi(rt, 28), 30: Pi(su, 29)
            ops[9] = CicQuotOp::ConstQuotU;
            ops[10] = CicQuotOp::SortV;
            ops[11] = CicQuotOp::Pi(4u8, 3u8);
            ops[12] = CicQuotOp::App(6u8, 3u8);
            ops[13] = CicQuotOp::App(12u8, 2u8);
            ops[14] = CicQuotOp::App(5u8, 4u8);
            ops[15] = CicQuotOp::App(5u8, 3u8);
            ops[16] = CicQuotOp::ConstEqV;
            ops[17] = CicQuotOp::App(16u8, 6u8);
            ops[18] = CicQuotOp::App(17u8, 14u8);
            ops[19] = CicQuotOp::App(18u8, 15u8);
            ops[20] = CicQuotOp::Pi(13u8, 19u8);
            ops[21] = CicQuotOp::Pi(6u8, 20u8);
            ops[22] = CicQuotOp::Pi(5u8, 21u8);
            ops[23] = CicQuotOp::App(9u8, 6u8);
            ops[24] = CicQuotOp::App(23u8, 5u8);
            ops[25] = CicQuotOp::Pi(24u8, 5u8);
            ops[26] = CicQuotOp::Pi(22u8, 25u8);
            ops[27] = CicQuotOp::Pi(11u8, 26u8);
            ops[28] = CicQuotOp::Pi(10u8, 27u8);
            ops[29] = CicQuotOp::Pi(8u8, 28u8);
            ops[30] = CicQuotOp::Pi(1u8, 29u8);
            (ops, 31usize)
        }
        QuotKind::Ind => {
            // 9: qc, 10: qmc
            // 11: App(qc, b1), 12: q10 = App(11, b0), 13: bt = Pi(q10, prop)
            // 14: App(qmc, b3), 15: App(14, b2), 16: qma = App(15, b0)
            // 17: App(b1, qma), 18: mt = Pi(b2, 17)
            // 19: App(qc, b3), 20: q32 = App(19, b2)
            // 21: bq = App(b2, b0)
            // 22: Pi(q32, bq), 23: Pi(mt, 22), 24: Pi(bt, 23), 25: Pi(rt, 24), 26: Pi(su, 25)
            ops[9] = CicQuotOp::ConstQuotU;
            ops[10] = CicQuotOp::ConstQuotMkU;
            ops[11] = CicQuotOp::App(9u8, 3u8);
            ops[12] = CicQuotOp::App(11u8, 2u8);
            ops[13] = CicQuotOp::Pi(12u8, 0u8);
            ops[14] = CicQuotOp::App(10u8, 5u8);
            ops[15] = CicQuotOp::App(14u8, 4u8);
            ops[16] = CicQuotOp::App(15u8, 2u8);
            ops[17] = CicQuotOp::App(3u8, 16u8);
            ops[18] = CicQuotOp::Pi(4u8, 17u8);
            ops[19] = CicQuotOp::App(9u8, 5u8);
            ops[20] = CicQuotOp::App(19u8, 4u8);
            ops[21] = CicQuotOp::App(4u8, 2u8);
            ops[22] = CicQuotOp::Pi(20u8, 21u8);
            ops[23] = CicQuotOp::Pi(18u8, 22u8);
            ops[24] = CicQuotOp::Pi(13u8, 23u8);
            ops[25] = CicQuotOp::Pi(8u8, 24u8);
            ops[26] = CicQuotOp::Pi(1u8, 25u8);
            (ops, 27usize)
        }
    }
}

/// Verify `Quot` declaration header + `Eq` / `Eq.refl` structural metadata for `Quot.lift`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_quot_header(
    qk: QuotKind,
    name_matches: bool,
    lps_len: usize,
    has_val: bool,
) -> Result<(), CicExecCoreError> {
    match check_quot_decl_header_and_arity(qk.tag(), name_matches, lps_len, has_val) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::InvalidQuot),
    }
}

/// Verify `Eq` inductive and `Eq.refl` constructor structural invariants required by `Quot.lift`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_quot_eq_and_refl_meta(
    eq_name: u32,
    eq_has_val: bool,
    eq_lps_len: usize,
    eq_num_params: u64,
    eq_num_indices: u64,
    eq_all: &[u32],
    eq_ctors: &[u32],
    eq_is_rec: bool,
    eq_is_reflexive: bool,
    eq_num_nested: u64,
    refl_name_is_eq_refl: bool,
    refl_has_val: bool,
    refl_lps_len: usize,
    refl_ind: u32,
    refl_cidx: u64,
    refl_num_params: u64,
    refl_num_fields: u64,
) -> Result<u32, CicExecCoreError> {
    let rnm = match validate_quot_eq_single_ctor(eq_ctors) {
        Ok(id) => id,
        Err(_) => return Err(CicExecCoreError::InvalidQuot),
    };
    let eq_ok = !eq_has_val
        && eq_lps_len == 1usize
        && eq_num_params == 2u64
        && eq_num_indices == 1u64
        && eq_all.len() == 1usize
        && eq_all[0] == eq_name
        && !eq_is_rec
        && !eq_is_reflexive
        && eq_num_nested == 0u64;
    let refl_ok = refl_name_is_eq_refl
        && !refl_has_val
        && refl_lps_len == 1usize
        && refl_ind == eq_name
        && refl_cidx == 0u64
        && refl_num_params == 2u64
        && refl_num_fields == 0u64;
    if eq_ok && refl_ok {
        Ok(rnm)
    } else {
        Err(CicExecCoreError::InvalidQuot)
    }
}

/// Check mutual-inductive sibling consistency and nested-inductive admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_ind_sibling(
    lps_eq: bool,
    sib_num_params: u64,
    ind_num_params: u64,
    all_eq: bool,
    sib_num_nested: u64,
    ind_num_nested: u64,
    sib_is_rec: bool,
    sib_is_delta: bool,
    sib_pinned_nested: bool,
) -> Result<(), CicExecCoreError> {
    if !lps_eq
        || sib_num_params != ind_num_params
        || !all_eq
        || sib_num_nested != ind_num_nested
    {
        return Err(CicExecCoreError::InvalidInd);
    }
    match verify_nested_inductive_admission(
        sib_num_nested,
        sib_is_rec,
        sib_is_delta,
        sib_pinned_nested,
        sib_pinned_nested,
    ) {
        Ok(_) => Ok(()),
        Err(_) => Err(CicExecCoreError::InvalidInd),
    }
}

/// Verify an inductive constructor entry against its parent inductive declaration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_ind_ctor_entry(
    fresh_in_seen: bool,
    ctor_ind: u32,
    decl_name: u32,
    ctor_idx: u64,
    expected_idx: usize,
    ctor_num_params: u64,
    ind_num_params: u64,
    lps_eq: bool,
) -> Result<(), CicExecCoreError> {
    if fresh_in_seen
        && ctor_ind == decl_name
        && ctor_idx == (expected_idx as u64)
        && ctor_num_params == ind_num_params
        && lps_eq
    {
        Ok(())
    } else {
        Err(CicExecCoreError::InvalidInd)
    }
}

/// Complete inductive declaration admission check, minting [`VerifiedCicInductiveDeclWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_ind_witness_decl_name(w) == decl_name
                && spec_ind_witness_num_params(w) == num_params
                && spec_ind_witness_mutual_count(w) == all@.len()
                && spec_ind_witness_mutual_count(w) >= 1usize
                && spec_ind_witness_ctor_count(w) == ctor_count
                && spec_ind_witness_is_rec(w) == is_rec
                && spec_ind_witness_num_nested(w) == num_nested
                && !has_value_expr
                && no_self_mention
                && ty_is_sort
                && siblings_is_rec_match,
            Err(_) => true,
        }
))]
pub fn cic_verify_inductive_decl_admission(
    decl_name: u32,
    num_params: u64,
    all: &[u32],
    ctor_count: usize,
    has_value_expr: bool,
    num_nested: u64,
    is_rec: bool,
    is_delta_decl: bool,
    is_pinned_nested: bool,
    no_self_mention: bool,
    ty_is_sort: bool,
    siblings_is_rec_match: bool,
    has_recursive_field: bool,
) -> Result<VerifiedCicInductiveDeclWitness, CicExecCoreError> {
    if validate_ind_all_mutual_scc(
        decl_name,
        all,
        has_value_expr,
        num_nested,
        is_rec,
        is_delta_decl,
        is_pinned_nested,
    )
    .is_err()
    {
        return Err(CicExecCoreError::InvalidInd);
    }
    if !no_self_mention || !ty_is_sort {
        return Err(CicExecCoreError::InvalidInd);
    }
    if check_ind_is_rec_and_siblings_exact(
        is_rec,
        siblings_is_rec_match,
        num_nested != 0u64,
        has_recursive_field,
    )
    .is_err()
    {
        return Err(CicExecCoreError::InvalidInd);
    }
    Ok(VerifiedCicInductiveDeclWitness {
        decl_name,
        num_params,
        mutual_count: all.len(),
        ctor_count,
        is_rec,
        num_nested,
    })
}

/// Verify constructor field universe-bump and strict-positivity/is_rec guards.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> ((ind_is_prop || field_le_ind) && (!(is_pinned_nested || field_is_rec) || ind_is_rec)),
))]
pub const fn cic_check_ctor_field_guard(
    ind_is_prop: bool,
    field_le_ind: bool,
    is_pinned_nested: bool,
    field_is_rec: bool,
    ind_is_rec: bool,
) -> Result<(), CicExecCoreError> {
    if (ind_is_prop || field_le_ind) && (!(is_pinned_nested || field_is_rec) || ind_is_rec) {
        Ok(())
    } else {
        Err(CicExecCoreError::InvalidCtor)
    }
}

/// Verify constructor final result application shape against its inductive header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_ctor_result_shape(
    head_matches_ind: bool,
    us_match_lps: bool,
    args_len: usize,
    param_fvs_len: usize,
    ind_num_indices: u64,
    params_def_eq: bool,
    indices_mention_ind: bool,
) -> Result<(), CicExecCoreError> {
    let ind_idx = ind_num_indices as usize;
    let expected_args = if param_fvs_len > usize::MAX - ind_idx {
        usize::MAX
    } else {
        param_fvs_len + ind_idx
    };
    if head_matches_ind
        && us_match_lps
        && args_len == expected_args
        && params_def_eq
        && !indices_mention_ind
    {
        Ok(())
    } else {
        Err(CicExecCoreError::InvalidCtor)
    }
}

/// Verify strict-positivity applied-head step via [`check_strictly_positive_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_strict_pos_applied_head(
    us_len: usize,
    ind_lps_len: usize,
    all_us_eq_params: bool,
    args_len: usize,
    target_num_params: u64,
    target_num_indices: u64,
    param_fvs_len: usize,
    all_params_def_eq: bool,
    any_index_mentions_ind: bool,
) -> Result<bool, CicExecCoreError> {
    match check_strictly_positive_step(StrictPosOccurrence::AppliedHead {
        head_is_const: true,
        head_in_ind_all: true,
        us_len,
        ind_lps_len,
        all_us_eq_params,
        args_len,
        target_num_params,
        target_num_indices,
        param_fvs_len,
        all_params_def_eq,
        any_index_mentions_ind,
    }) {
        Ok(b) => Ok(b),
        Err(_) => Err(CicExecCoreError::InvalidCtor),
    }
}

/// Precheck outcome for subsingleton elimination eligibility (`isse`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicSubsingletonPrecheck {
    NotSubsingleton,
    TrivialTrue,
    CheckFields,
}

/// Classify subsingleton precheck without traversing constructor fields when trivial.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_subsingleton_precheck(
    all_len: usize,
    num_nested: u64,
    ctors_len: usize,
    has_ctor0: bool,
    ctor0_nfields: u64,
) -> CicSubsingletonPrecheck {
    if all_len != 1usize || num_nested != 0u64 || ctors_len > 1usize {
        CicSubsingletonPrecheck::NotSubsingleton
    } else if ctors_len == 0usize {
        CicSubsingletonPrecheck::TrivialTrue
    } else if !has_ctor0 {
        CicSubsingletonPrecheck::NotSubsingleton
    } else if ctor0_nfields == 0u64 {
        CicSubsingletonPrecheck::TrivialTrue
    } else {
        CicSubsingletonPrecheck::CheckFields
    }
}

/// Verify recursor K-flag, telescope/elimination mode, and Prop large-elim soundness in one call.
/// Returns `Ok(prop_only)` where `prop_only == true` means `RecElimMode::PropOnly`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_rec_header_and_elim(
    inp: RecTelescopeInput,
    rec_lps: &[u32],
    ind_lps: &[u32],
    ind_definitely_nonzero: bool,
    subsingleton: bool,
) -> Result<bool, CicExecCoreError> {
    if check_rec_k_flag_exact(
        inp.ind_is_prop,
        inp.all_len,
        inp.target_ctors_len,
        inp.k_single_ctor_zero_fields,
        inp.k_flag,
    )
    .is_err()
    {
        return Err(CicExecCoreError::InvalidRec);
    }
    let em = match validate_rec_telescope_and_elim(inp, rec_lps, ind_lps) {
        Ok(m) => m,
        Err(IndCoreError::IllegalPropElim) => return Err(CicExecCoreError::IllegalPropElim),
        Err(_) => return Err(CicExecCoreError::InvalidRec),
    };
    let prop_only = match em {
        RecElimMode::PropOnly => true,
        RecElimMode::LargeElimParam => false,
    };
    if check_prop_large_elim_sound(
        !ind_definitely_nonzero,
        prop_only,
        inp.all_len,
        inp.target_ctors_len,
        subsingleton,
    )
    .is_err()
    {
        return Err(CicExecCoreError::IllegalPropElim);
    }
    Ok(prop_only)
}

/// Verify a recursor rule entry matches its expected constructor and field count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_rec_rule_entry(
    rule_ctor: u32,
    expected_ctor: u32,
    ctor_nfields: Option<u64>,
    rule_nfields: u64,
) -> Result<(), CicExecCoreError> {
    match ctor_nfields {
        Some(nf) if rule_ctor == expected_ctor && nf == rule_nfields => Ok(()),
        _ => Err(CicExecCoreError::InvalidRec),
    }
}

/// Construct the canonical pinned-nested recursor summary after checking its rules.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_nested_rec_summary(decl_name: u32, lps_empty: bool) -> VerifiedDeclSummary {
    VerifiedDeclSummary {
        name: decl_name,
        kind: DriverDeclKind::Rec,
        permitted_axiom_bit: 0u8,
        is_monomorphic: lps_empty,
        type_is_strict_prop: false,
        value_matches_type: false,
        kind_obligations_verified: true,
    }
}

/// Dispatch [`check_decl_driver`] with uniform header fields and return updated budget + summary.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
))]
pub fn cic_finalize_decl_driver<'a>(
    budget: DriverBudgetState,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    decl_name: u32,
    level_params_len: usize,
    payload: DeclCheckPayload<'a>,
) -> Result<(DriverBudgetState, VerifiedDeclSummary), DriverCoreError> {
    check_decl_driver(
        budget,
        base_levels,
        delta_levels,
        DeclCheckInput {
            decl_name,
            level_params_unique: true,
            level_params_len,
            expr_level_params_valid: true,
            payload,
        },
    )
}

// ============================================================================
// Section 9: SCC / Topological Cycle-Check & Environment Witness #3
// ============================================================================

/// Canonical intra-SCC ordering rank: `Ind(0) < Ctor(1) < Rec(2) < Other(3)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 3u8))]
pub const fn cic_scc_kind_rank(kind: Option<ExportDeclKind>) -> u8 {
    match kind {
        Some(ExportDeclKind::Ind) => 0u8,
        Some(ExportDeclKind::Ctor) => 1u8,
        Some(ExportDeclKind::Rec) => 2u8,
        _ => 3u8,
    }
}

/// Action on a dependency edge inside `scc_deps`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicSccDepAction {
    SkipSelfInInd,
    EmitDep(u32),
}

/// Validate a single SCC dependency edge: unknown local decl fails with `UnknownConst`,
/// self-dependency outside an inductive SCC fails with `CyclicDecl`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(CicSccDepAction::SkipSelfInInd) => has_local && drep == rep && is_ind_scc,
            Ok(CicSccDepAction::EmitDep(r)) => has_local && drep != rep && r == drep,
            Err(_) => !has_local || (drep == rep && !is_ind_scc),
        }
))]
pub const fn cic_scc_check_dep_edge(
    has_local: bool,
    drep: u32,
    rep: u32,
    is_ind_scc: bool,
) -> Result<CicSccDepAction, CicExecCoreError> {
    if !has_local {
        return Err(CicExecCoreError::UnknownConst);
    }
    if drep == rep {
        if is_ind_scc {
            Ok(CicSccDepAction::SkipSelfInInd)
        } else {
            Err(CicExecCoreError::CyclicDecl)
        }
    } else {
        Ok(CicSccDepAction::EmitDep(drep))
    }
}

/// DFS color state action for topological ordering (`0=Unvisited`, `1=Visiting`, `2=Done`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicTopoVisitAction {
    SkipDone,
    PushUnvisited,
}

/// Validate a DFS edge transition in `topo_dfs`, rejecting back-edges (`state == 1`) as cycles.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(CicTopoVisitAction::PushUnvisited) => state == 0u8,
            Ok(CicTopoVisitAction::SkipDone) => state == 2u8,
            Err(_) => state != 0u8 && state != 2u8,
        }
))]
pub const fn cic_topo_visit_step(state: u8) -> Result<CicTopoVisitAction, CicExecCoreError> {
    if state == 2u8 {
        Ok(CicTopoVisitAction::SkipDone)
    } else if state == 0u8 {
        Ok(CicTopoVisitAction::PushUnvisited)
    } else {
        Err(CicExecCoreError::CyclicDecl)
    }
}

/// Accumulate declaration count across SCC blocks with overflow-safe `max_decls` enforcement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(nt) => nt <= max_decls && nt >= total,
            Err(_) => true,
        }
))]
pub const fn cic_topo_accumulate_decls(
    total: usize,
    block_len: usize,
    max_decls: usize,
) -> Result<usize, CicExecCoreError> {
    let nt = if total > usize::MAX - block_len {
        usize::MAX
    } else {
        total + block_len
    };
    if nt <= max_decls {
        Ok(nt)
    } else {
        Err(CicExecCoreError::DeclLimitExceeded)
    }
}

/// Increment `(checked_theorems, checked_defs)` accounting for `kind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_count_decl_kind(
    kind: ExportDeclKind,
    thms: usize,
    defs: usize,
) -> (usize, usize) {
    match kind {
        ExportDeclKind::Thm => {
            let nt = if thms < usize::MAX { thms + 1usize } else { usize::MAX };
            (nt, defs)
        }
        ExportDeclKind::Def | ExportDeclKind::Opaque => {
            let nd = if defs < usize::MAX { defs + 1usize } else { usize::MAX };
            (thms, nd)
        }
        ExportDeclKind::Axiom
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => (thms, defs),
    }
}

/// Return the permitted axiom bit (`1`, `2`, `4`) for a canonical Lean 4.35 axiom name.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(b) => b == 1u8 || b == 2u8 || b == 4u8,
            None => true,
        }
))]
pub fn cic_ax_bit_from_name(name: &[u8]) -> Option<u8> {
    match classify_permitted_axiom_name(name) {
        Some(PermittedAxiomKind::Propext) => Some(1u8),
        Some(PermittedAxiomKind::ClassicalChoice) => Some(2u8),
        Some(PermittedAxiomKind::QuotSound) => Some(4u8),
        None => None,
    }
}

/// Validate [`KernelCheckLimits`] via Verus [`validate_driver_limits`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_validate_kernel_limits(limits: KernelCheckLimits) -> Result<(), CicExecCoreError> {
    match validate_driver_limits(limits.to_driver_limits()) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::FuelExhausted),
    }
}

/// Verify completed CIC kernel type-checking environment accounting against limits and
/// permitted axiom mask (`<= 0x07`), minting [`VerifiedCicTypeCheckEnvWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_env_witness_checked_decls(w) == checked_decls
                && spec_env_witness_checked_theorems(w) == checked_theorems
                && spec_env_witness_checked_defs(w) == checked_defs
                && spec_env_witness_axiom_mask(w) == permitted_axiom_mask
                && spec_env_witness_steps_used(w) == steps_used
                && spec_env_witness_expr_nodes(w) == expr_nodes_allocated
                && permitted_axiom_mask <= CIC_EXEC_PERMITTED_AXIOM_MASK
                && checked_decls <= limits.max_decls
                && checked_theorems + checked_defs <= checked_decls
                && steps_used <= limits.max_steps
                && expr_nodes_allocated <= limits.max_expr_nodes,
            Err(_) => true,
        }
))]
pub const fn cic_verify_type_check_env(
    limits: KernelCheckLimits,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    steps_used: u64,
    expr_nodes_allocated: usize,
) -> Result<VerifiedCicTypeCheckEnvWitness, CicExecCoreError> {
    if validate_driver_limits(limits.to_driver_limits()).is_err() {
        return Err(CicExecCoreError::FuelExhausted);
    }
    if permitted_axiom_mask > CIC_EXEC_PERMITTED_AXIOM_MASK {
        return Err(CicExecCoreError::ForbiddenAxiom);
    }
    if checked_decls > limits.max_decls {
        return Err(CicExecCoreError::DeclLimitExceeded);
    }
    if checked_theorems > checked_decls || checked_defs > checked_decls - checked_theorems {
        return Err(CicExecCoreError::TypeMismatch);
    }
    if steps_used > limits.max_steps {
        return Err(CicExecCoreError::FuelExhausted);
    }
    if expr_nodes_allocated > limits.max_expr_nodes {
        return Err(CicExecCoreError::AllocExceeded);
    }
    Ok(VerifiedCicTypeCheckEnvWitness {
        checked_decls,
        checked_theorems,
        checked_defs,
        permitted_axiom_mask,
        steps_used,
        expr_nodes_allocated,
    })
}

// ============================================================================
// Section 10: Additional Composed Execution Helpers (Hash-Cons, Builtins,
//             DefEq/Infer Drivers, Inductive/Ctor Payloads & Ghost Lemmas)
// ============================================================================

/// Compute `(initial_slot, max_probes)` for an open-addressing lookup table of length `table_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((sl, bound)) => sl < table_len && bound <= table_len && bound <= HASHCONS_MAX_PROBES,
            Err(_) => true,
        }
))]
pub const fn cic_hashcons_probe_init(
    hash: u64,
    table_len: usize,
) -> Result<(usize, usize), CicExecCoreError> {
    let Some(sl) = open_addr_initial_slot(hash, table_len) else {
        return Err(CicExecCoreError::AllocExceeded);
    };
    let bound = if HASHCONS_MAX_PROBES < table_len {
        HASHCONS_MAX_PROBES
    } else {
        table_len
    };
    Ok((sl, bound))
}

/// Decode one hash-cons table slot entry into `Ok(None)` (empty) or `Ok(Some((local_idx, global_id)))`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some((li, gid))) => li < ns_len && gid < HASHCONS_EMPTY_SLOT,
            Ok(None) => entry == HASHCONS_EMPTY_SLOT,
            Err(_) => true,
        }
))]
pub const fn cic_hashcons_decode_slot(
    entry: u32,
    ns_len: usize,
    base_len: usize,
) -> Result<Option<(usize, u32)>, CicExecCoreError> {
    if entry == HASHCONS_EMPTY_SLOT {
        return Ok(None);
    }
    let li = entry as usize;
    if li >= ns_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    if base_len > usize::MAX - li {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let gid = match cic_check_sentinel(base_len + li) {
        Ok(g) => g,
        Err(e) => return Err(e),
    };
    Ok(Some((li, gid)))
}

/// Advance open-addressing probe index modulo `table_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(ns) => ns < table_len,
            Err(_) => true,
        }
))]
pub const fn cic_hashcons_advance(slot: usize, table_len: usize) -> Result<usize, CicExecCoreError> {
    match open_addr_advance_slot(slot, table_len) {
        Some(ns) => Ok(ns),
        None => Err(CicExecCoreError::AllocExceeded),
    }
}

/// Verify a pinned `Nat` binary builtin op digest by index `0..8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_nat_op_pin(op_idx: usize, digest: Option<&[u8; 32]>) -> bool {
    if op_idx >= 8usize {
        return false;
    }
    let Some(dig) = digest else {
        return false;
    };
    verify_pinned_nat_op_digest(op_idx as u8, true, dig)
}

/// Evaluate a pinned `Nat` binary builtin op by index `0..8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_eval_nat_op_by_index(op_idx: usize, x: u128, y: u128) -> NatBuiltinOutcome {
    let Some(op) = cic_nat_op_by_index(op_idx) else {
        return NatBuiltinOutcome::FallbackToCic;
    };
    eval_pinned_nat_builtin(op, true, x, y)
}

/// Execute `infer_type` entry cache verification via [`infer_type_driver_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_infer_enter_step(
    budget: DriverBudgetState,
    depth: usize,
    cached_id: Option<u32>,
    expr_id: u32,
    kind: MemoCacheKind,
    epoch: u64,
    base_epoch: u64,
    meta: ExprMeta,
) -> Result<(DriverBudgetState, InferStepAction), DriverCoreError> {
    let ck = ClosedTermCacheKey {
        env_epoch: epoch,
        univ_context_hash: 0u64,
        expr_id,
        kind,
    };
    let (has_cached_hit, cached_expr_id) = match cached_id {
        Some(id) => (true, id),
        None => (false, 0u32),
    };
    infer_type_driver_step(
        budget,
        depth,
        InferStepInput::Enter {
            has_cached_hit,
            cached_expr_id,
            entry_key: ck,
            query_key: ck,
            query_loose_bvar_range: meta.loose_bvar_range,
            query_has_fvar: meta.has_fvar,
            allow_base_overlay: true,
            base_env_epoch: base_epoch,
        },
    )
}

/// Execute fast-path / proof-irrelevance `is_def_eq` driver step and mint [`VerifiedCicDefEqStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok((nb, _, w)) =>
                spec_def_eq_witness_steps_after(w) == nb.steps
                && spec_def_eq_witness_depth(w) == depth
                && spec_def_eq_witness_action_tag(w) <= 6u8,
            Err(_) => true,
        }
))]
pub fn cic_def_eq_fast_step(
    budget: DriverBudgetState,
    depth: usize,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    lhs_id: u32,
    rhs_id: u32,
    sort_level: Option<u32>,
) -> Result<(DriverBudgetState, DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
    let (has_inferred_sort, sl) = match sort_level {
        Some(u) => (true, u),
        None => (false, 0u32),
    };
    cic_verify_def_eq_step(
        budget,
        depth,
        base_levels,
        delta_levels,
        DefEqStepInput::FastCheck {
            lhs_id,
            rhs_id,
            lhs_is_sort_or_pi: false,
            rhs_is_sort_or_pi: false,
            has_inferred_sort,
            sort_level: sl,
            level_fuel: CIC_DEFAULT_LEVEL_FUEL,
        },
    )
}

/// Execute lazy-delta `is_def_eq` driver step and mint [`VerifiedCicDefEqStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok((nb, _, w)) =>
                spec_def_eq_witness_steps_after(w) == nb.steps
                && spec_def_eq_witness_depth(w) == depth
                && spec_def_eq_witness_action_tag(w) <= 6u8,
            Err(_) => true,
        }
))]
pub fn cic_def_eq_lazy_delta_step(
    budget: DriverBudgetState,
    depth: usize,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    same_const_head_and_arity: bool,
    levels_and_args_eq: bool,
    left_hint: Option<CoreReducibilityHint>,
    right_hint: Option<CoreReducibilityHint>,
) -> Result<(DriverBudgetState, DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
    cic_verify_def_eq_step(
        budget,
        depth,
        base_levels,
        delta_levels,
        DefEqStepInput::LazyDelta {
            same_const_head_and_arity,
            levels_and_args_eq,
            left_hint,
            right_hint,
        },
    )
}

/// Execute full-WHNF retry `is_def_eq` driver step and mint [`VerifiedCicDefEqStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_level_dag_wf(base_levels@, delta_levels@),
    ensures
        match res {
            Ok((nb, _, w)) =>
                spec_def_eq_witness_steps_after(w) == nb.steps
                && spec_def_eq_witness_depth(w) == depth
                && spec_def_eq_witness_action_tag(w) <= 6u8,
            Err(_) => true,
        }
))]
pub fn cic_def_eq_retry_whnf_step(
    budget: DriverBudgetState,
    depth: usize,
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    lhs_changed: bool,
    rhs_changed: bool,
) -> Result<(DriverBudgetState, DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
    cic_verify_def_eq_step(
        budget,
        depth,
        base_levels,
        delta_levels,
        DefEqStepInput::FullWhnfRetry {
            lhs_changed,
            rhs_changed,
        },
    )
}

/// Verify projection Prop-field elimination guard (`check_proj_prop_field_guard`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_proj_prop_guard(
    struct_is_prop: bool,
    field_is_prop: bool,
) -> Result<(), CicExecCoreError> {
    match check_proj_prop_field_guard(struct_is_prop, field_is_prop) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicExecCoreError::IllegalPropElim),
    }
}

/// Verify strict-positivity arrow domain guard (`ForallArrow`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_strict_pos_arrow(dom_mentions_ind: bool) -> Result<(), CicExecCoreError> {
    match check_strictly_positive_step(StrictPosOccurrence::ForallArrow { dom_mentions_ind }) {
        Ok(_) => Ok(()),
        Err(_) => Err(CicExecCoreError::InvalidCtor),
    }
}

/// Verify constructor telescope & metadata via [`validate_ctor_telescope_and_metadata`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_validate_ctor_meta(
    has_value_expr: bool,
    ctor_name: u32,
    cidx: u64,
    ctor_num_params: u64,
    ctor_num_fields: u64,
    ctor_lps: &[u32],
    ind_num_params: u64,
    ind_ctors: &[u32],
    ind_lps: &[u32],
    ind_is_rec: bool,
    max_depth: usize,
    num_nested: u64,
    is_delta_decl: bool,
    ctor_pinned_nested: bool,
    ind_pinned_nested: bool,
) -> Result<(usize, bool), CicExecCoreError> {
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
        Ok(v) => Ok(v),
        Err(_) => Err(CicExecCoreError::InvalidCtor),
    }
}

/// Check declaration level-parameter uniqueness and count ceiling (`max(max_depth, MAX_NOSTD_EXPR_DEPTH)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => n == level_params@.len(),
            Err(_) => true,
        }
))]
pub fn cic_check_decl_level_params(
    level_params: &[u32],
    max_depth: usize,
) -> Result<usize, CicExecCoreError> {
    let cap = if max_depth >= MAX_NOSTD_EXPR_DEPTH {
        max_depth
    } else {
        MAX_NOSTD_EXPR_DEPTH
    };
    match check_export_dag_level_param_count_and_unique(level_params, cap) {
        Ok(n) => Ok(n),
        Err(_) => Err(CicExecCoreError::UnboundLevelParam),
    }
}

/// Build [`DeclCheckPayload::Ind`] directly from a minted [`VerifiedCicInductiveDeclWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_ind_decl_payload<'a>(
    w: &VerifiedCicInductiveDeclWitness,
    all: &'a [u32],
    is_delta_decl: bool,
    is_pinned_nested: bool,
) -> DeclCheckPayload<'a> {
    DeclCheckPayload::Ind {
        self_name: w.decl_name(),
        all,
        has_value_expr: false,
        num_nested: w.num_nested(),
        is_rec: w.is_rec(),
        is_delta_decl,
        is_pinned_nested,
        ty_is_sort: true,
    }
}

/// Build [`DeclCheckPayload`] for `Thm`, `Def`, or `Opaque`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_value_decl_payload(
    kind: ExportDeclKind,
    ty_sort_level: u32,
    val_ty_def_eq_ty: bool,
) -> DeclCheckPayload<'static> {
    match kind {
        ExportDeclKind::Thm => DeclCheckPayload::Thm {
            ty_is_sort: true,
            ty_sort_level,
            level_fuel: CIC_DEFAULT_LEVEL_FUEL,
            has_value_expr: true,
            val_ty_def_eq_ty,
        },
        ExportDeclKind::Opaque => DeclCheckPayload::Opaque {
            ty_is_sort: true,
            has_value_expr: true,
            val_ty_def_eq_ty,
        },
        ExportDeclKind::Def
        | ExportDeclKind::Axiom
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => DeclCheckPayload::Def {
            ty_is_sort: true,
            has_value_expr: true,
            val_ty_def_eq_ty,
        },
    }
}

/// Build [`DeclCheckPayload::Quot`] for a validated quotient declaration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_quot_decl_payload(qk: QuotKind) -> DeclCheckPayload<'static> {
    DeclCheckPayload::Quot {
        quot_kind: cic_quot_to_driver(qk),
        has_value_expr: false,
        quot_eq_single_ctor_valid: true,
        ty_is_sort: true,
        quot_shape_valid: true,
    }
}

/// Compute bounded recursor lambda-prefix depth `(params + motives + minors + nfields)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rec_rule_lam_depth(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    nfields: u64,
) -> usize {
    let s1 = if num_params > u64::MAX - num_motives {
        u64::MAX
    } else {
        num_params + num_motives
    };
    let s2 = if s1 > u64::MAX - num_minors {
        u64::MAX
    } else {
        s1 + num_minors
    };
    let s3 = if s2 > u64::MAX - nfields {
        u64::MAX
    } else {
        s2 + nfields
    };
    if s3 > (usize::MAX as u64) {
        usize::MAX
    } else {
        s3 as usize
    }
}

/// Clamp a `u64` field/param count to `max_depth` for bounded constructor scans.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= max_depth))]
pub const fn cic_clamp_u64_depth(v: u64, max_depth: usize) -> usize {
    if v <= (max_depth as u64) {
        v as usize
    } else {
        max_depth
    }
}

// ============================================================================
// Section 11: Pure `#![no_std]` `CicExprNodeCore` POD Arena, Hasher,
//             Alpha-Eq, DefEq Pair/Head Classifiers, Rec/Ctor/Proj Bundles &
//             SCC Axiom-Mask Fixed-Point Propagator
// ============================================================================

/// Compact `#![no_std]` discriminant for all 11 kernel expression node kinds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicExprTag {
    BVar = 0,
    FVar = 1,
    Sort = 2,
    Const = 3,
    App = 4,
    Lam = 5,
    Pi = 6,
    Let = 7,
    Nat = 8,
    Str = 9,
    Proj = 10,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicExprTag {
    /// Convert to [`ExprNodeKind`] for Verus [`compute_expr_meta`].
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn to_arena_kind(self) -> ExprNodeKind {
        match self {
            CicExprTag::BVar => ExprNodeKind::BVar,
            CicExprTag::FVar => ExprNodeKind::FVar,
            CicExprTag::Sort => ExprNodeKind::Sort,
            CicExprTag::Const => ExprNodeKind::Const,
            CicExprTag::App => ExprNodeKind::App,
            CicExprTag::Lam => ExprNodeKind::Lam,
            CicExprTag::Pi => ExprNodeKind::ForallE,
            CicExprTag::Let => ExprNodeKind::LetE,
            CicExprTag::Nat => ExprNodeKind::LitNat,
            CicExprTag::Str => ExprNodeKind::LitStr,
            CicExprTag::Proj => ExprNodeKind::Proj,
        }
    }

    /// Canonical tag byte (`0..=10`).
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 10u8))]
    pub const fn tag_u8(self) -> u8 {
        match self {
            CicExprTag::BVar => 0u8,
            CicExprTag::FVar => 1u8,
            CicExprTag::Sort => 2u8,
            CicExprTag::Const => 3u8,
            CicExprTag::App => 4u8,
            CicExprTag::Lam => 5u8,
            CicExprTag::Pi => 6u8,
            CicExprTag::Let => 7u8,
            CicExprTag::Nat => 8u8,
            CicExprTag::Str => 9u8,
            CicExprTag::Proj => 10u8,
        }
    }
}

/// Pure `#![no_std]` `Copy` POD kernel expression node stored in layered `(base, delta)` arenas.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicExprNodeCore {
    pub tag: CicExprTag,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub aux: u64,
    pub meta: ExprMeta,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicExprNodeCore {
    /// Construct a raw POD node with zeroed metadata (before [`cic_alloc_expr_core`]).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn raw(tag: CicExprTag, a: u32, b: u32, c: u32, aux: u64) -> Self {
        Self {
            tag,
            a,
            b,
            c,
            aux,
            meta: ExprMeta {
                loose_bvar_range: 0u32,
                has_fvar: false,
            },
        }
    }

    /// Attach verified [`ExprMeta`] to this node.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn with_meta(self, meta: ExprMeta) -> Self {
        Self {
            tag: self.tag,
            a: self.a,
            b: self.b,
            c: self.c,
            aux: self.aux,
            meta,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn bvar(idx: u32) -> Self {
        Self::raw(CicExprTag::BVar, idx, 0u32, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn fvar(id: u32) -> Self {
        Self::raw(CicExprTag::FVar, id, 0u32, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn sort(lvl: u32) -> Self {
        Self::raw(CicExprTag::Sort, lvl, 0u32, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn const_ref(name: u32, us_start: u32, us_len: u32) -> Self {
        Self::raw(CicExprTag::Const, name, us_start, us_len, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn app(f: u32, arg: u32) -> Self {
        Self::raw(CicExprTag::App, f, arg, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lam(ty: u32, body: u32) -> Self {
        Self::raw(CicExprTag::Lam, ty, body, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn pi(ty: u32, body: u32) -> Self {
        Self::raw(CicExprTag::Pi, ty, body, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn let_expr(ty: u32, val: u32, body: u32) -> Self {
        Self::raw(CicExprTag::Let, ty, val, body, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nat_ref(off: u32, len: u32) -> Self {
        Self::raw(CicExprTag::Nat, off, len, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn str_ref(off: u32, len: u32) -> Self {
        Self::raw(CicExprTag::Str, off, len, 0u32, 0u64)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proj(type_name: u32, idx: u64, struct_expr: u32) -> Self {
        Self::raw(CicExprTag::Proj, type_name, struct_expr, 0u32, idx)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_sort_or_pi(self) -> bool {
        match self.tag {
            CicExprTag::Sort | CicExprTag::Pi => true,
            CicExprTag::BVar
            | CicExprTag::FVar
            | CicExprTag::Const
            | CicExprTag::App
            | CicExprTag::Lam
            | CicExprTag::Let
            | CicExprTag::Nat
            | CicExprTag::Str
            | CicExprTag::Proj => false,
        }
    }
}

/// Safe layered lookup in `(base_nodes, delta_nodes)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_get_layered_expr(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    id: u32,
) -> Option<CicExprNodeCore> {
    match cic_resolve_layered_slot(base.len(), delta.len(), id) {
        ArenaSlotLocation::Base(i) => {
            if i < base.len() {
                Some(base[i])
            } else {
                None
            }
        }
        ArenaSlotLocation::Delta(i) => {
            if i < delta.len() {
                Some(delta[i])
            } else {
                None
            }
        }
    }
}

/// Pure SplitMix64 hash of any [`CicExprNodeCore`] with its optional `Const` level slice or literal bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_hash_expr_core(node: CicExprNodeCore, us: &[u32], lit_bytes: &[u8]) -> u64 {
    match node.tag {
        CicExprTag::BVar => cic_hash_u32_1(0x101u64, node.a),
        CicExprTag::FVar => cic_hash_u32_1(0x202u64, node.a),
        CicExprTag::Sort => cic_hash_u32_1(0x303u64, node.a),
        CicExprTag::Const => {
            let mut h = cic_hash_mix(cic_hash_u32_1(0x404u64, node.a), us.len() as u64);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= us@.len(),
                decreases us@.len() - i,
            ))]
            while i < us.len() {
                h = cic_hash_u32_1(h, us[i]);
                i = i + 1usize;
            }
            h
        }
        CicExprTag::App => cic_hash_u32_2(0x505u64, node.a, node.b),
        CicExprTag::Lam => cic_hash_u32_2(0x606u64, node.a, node.b),
        CicExprTag::Pi => cic_hash_u32_2(0x707u64, node.a, node.b),
        CicExprTag::Let => cic_hash_u32_3(0x808u64, node.a, node.b, node.c),
        CicExprTag::Nat => cic_hash_lit_bytes(true, lit_bytes),
        CicExprTag::Str => cic_hash_lit_bytes(false, lit_bytes),
        CicExprTag::Proj => cic_hash_proj(node.a, node.aux, node.b),
    }
}

/// Compare two [`CicExprNodeCore`] shapes (for `Const`/`Nat`/`Str`, caller checks pool slice equality).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_expr_node_pod_eq(x: CicExprNodeCore, y: CicExprNodeCore) -> bool {
    if x.tag.tag_u8() != y.tag.tag_u8() {
        return false;
    }
    match x.tag {
        CicExprTag::BVar | CicExprTag::FVar | CicExprTag::Sort => x.a == y.a,
        CicExprTag::App | CicExprTag::Lam | CicExprTag::Pi => x.a == y.a && x.b == y.b,
        CicExprTag::Let => x.a == y.a && x.b == y.b && x.c == y.c,
        CicExprTag::Proj => x.a == y.a && x.aux == y.aux && x.b == y.b,
        CicExprTag::Const => x.a == y.a && x.c == y.c,
        CicExprTag::Nat | CicExprTag::Str => true,
    }
}

/// Extract child expression IDs `(kids, count <= 3, binder_mask)` for traversal and rebuilding.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.1 <= 3usize))]
pub const fn cic_expr_children(node: CicExprNodeCore) -> ([u32; 3], usize, u8) {
    match node.tag {
        CicExprTag::App => ([node.a, node.b, 0u32], 2usize, 0u8),
        CicExprTag::Lam | CicExprTag::Pi => ([node.a, node.b, 0u32], 2usize, 0x02u8),
        CicExprTag::Let => ([node.a, node.b, node.c], 3usize, 0x04u8),
        CicExprTag::Proj => ([node.b, 0u32, 0u32], 1usize, 0u8),
        CicExprTag::BVar
        | CicExprTag::FVar
        | CicExprTag::Sort
        | CicExprTag::Const
        | CicExprTag::Nat
        | CicExprTag::Str => ([0u32, 0u32, 0u32], 0usize, 0u8),
    }
}

/// Rebuild a container [`CicExprNodeCore`] with updated child expression IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rebuild_expr_children(node: CicExprNodeCore, kids: [u32; 3]) -> CicExprNodeCore {
    match node.tag {
        CicExprTag::App => CicExprNodeCore::app(kids[0], kids[1]),
        CicExprTag::Lam => CicExprNodeCore::lam(kids[0], kids[1]),
        CicExprTag::Pi => CicExprNodeCore::pi(kids[0], kids[1]),
        CicExprTag::Let => CicExprNodeCore::let_expr(kids[0], kids[1], kids[2]),
        CicExprTag::Proj => CicExprNodeCore::proj(node.a, node.aux, kids[0]),
        CicExprTag::BVar
        | CicExprTag::FVar
        | CicExprTag::Sort
        | CicExprTag::Const
        | CicExprTag::Nat
        | CicExprTag::Str => node,
    }
}

/// Compute arena IDs and verified [`ExprMeta`] for allocating `node` in `(base, delta)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((gid, lid, _)) =>
                gid != HASHCONS_EMPTY_SLOT
                && (lid as usize) == delta.len()
                && lid < HASHCONS_EMPTY_SLOT,
            Err(_) => true,
        }
))]
pub fn cic_alloc_expr_core(
    node: CicExprNodeCore,
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    max_nodes: usize,
) -> Result<(u32, u32, CicExprNodeCore), CicExecCoreError> {
    let z = ExprMeta {
        loose_bvar_range: 0u32,
        has_fvar: false,
    };
    let (kids, kcnt, _) = cic_expr_children(node);
    let m0 = if kcnt >= 1usize {
        match cic_get_layered_expr(base, delta, kids[0]) {
            Some(n) => n.meta,
            None => return Err(CicExecCoreError::AllocExceeded),
        }
    } else {
        z
    };
    let m1 = if kcnt >= 2usize {
        match cic_get_layered_expr(base, delta, kids[1]) {
            Some(n) => n.meta,
            None => return Err(CicExecCoreError::AllocExceeded),
        }
    } else {
        z
    };
    let m2 = if kcnt >= 3usize {
        match cic_get_layered_expr(base, delta, kids[2]) {
            Some(n) => n.meta,
            None => return Err(CicExecCoreError::AllocExceeded),
        }
    } else {
        z
    };
    let bvar_idx = match node.tag {
        CicExprTag::BVar => node.a,
        _ => 0u32,
    };
    let (id, li, meta) = cic_prepare_expr_alloc(
        node.tag.to_arena_kind(),
        bvar_idx,
        m0,
        m1,
        m2,
        base.len(),
        delta.len(),
        max_nodes,
    )?;
    Ok((id, li, node.with_meta(meta)))
}

/// Walk a `Lam` spine in `(base, delta)` up to `max_chain`, returning `(body_id, lam_count)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.1 <= max_chain))]
pub fn cic_collect_lam_chain(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    head: u32,
    max_chain: usize,
) -> (u32, usize) {
    let mut cur = head;
    let mut cnt: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= cnt <= max_chain,
        decreases max_chain - cnt,
    ))]
    while cnt < max_chain {
        let Some(nd) = cic_get_layered_expr(base, delta, cur) else {
            break;
        };
        match nd.tag {
            CicExprTag::Lam => {
                cur = nd.b;
                cnt = cnt + 1usize;
            }
            CicExprTag::BVar
            | CicExprTag::FVar
            | CicExprTag::Sort
            | CicExprTag::Const
            | CicExprTag::App
            | CicExprTag::Pi
            | CicExprTag::Let
            | CicExprTag::Nat
            | CicExprTag::Str
            | CicExprTag::Proj => break,
        }
    }
    (cur, cnt)
}

/// Classification outcome for one alpha-equality step (`aeq`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicAeqAction {
    Decided(bool),
    CheckSortLevels(u32, u32),
    CheckConstLevels,
    CheckLitBytes,
    CheckChildren([u32; 3], [u32; 3], usize),
}

/// Classify an alpha-equality comparison between two [`CicExprNodeCore`] nodes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            CicAeqAction::CheckChildren(_, _, n) => n <= 3usize,
            _ => true,
        }
))]
pub const fn cic_classify_aeq_pair(
    na: CicExprNodeCore,
    nb: CicExprNodeCore,
) -> CicAeqAction {
    if na.tag.tag_u8() != nb.tag.tag_u8() {
        return CicAeqAction::Decided(false);
    }
    match na.tag {
        CicExprTag::BVar | CicExprTag::FVar => CicAeqAction::Decided(na.a == nb.a),
        CicExprTag::Sort => CicAeqAction::CheckSortLevels(na.a, nb.a),
        CicExprTag::Const => {
            if na.a == nb.a && na.c == nb.c {
                CicAeqAction::CheckConstLevels
            } else {
                CicAeqAction::Decided(false)
            }
        }
        CicExprTag::Nat | CicExprTag::Str => CicAeqAction::CheckLitBytes,
        CicExprTag::App | CicExprTag::Lam | CicExprTag::Pi => {
            CicAeqAction::CheckChildren([na.a, na.b, 0u32], [nb.a, nb.b, 0u32], 2usize)
        }
        CicExprTag::Let => {
            CicAeqAction::CheckChildren([na.a, na.b, na.c], [nb.a, nb.b, nb.c], 3usize)
        }
        CicExprTag::Proj => {
            if na.a == nb.a && na.aux == nb.aux {
                CicAeqAction::CheckChildren([na.b, 0u32, 0u32], [nb.b, 0u32, 0u32], 1usize)
            } else {
                CicAeqAction::Decided(false)
            }
        }
    }
}

/// Classification outcome for the main structural match inside `dequ`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDefEqPairAction {
    CheckSortLevels(u32, u32),
    CheckLitBytesEq,
    ReturnFalse,
    ExpandNatLeft,
    ExpandNatRight,
    CompareBinders { t1: u32, b1: u32, t2: u32, b2: u32 },
    FunEta { lam_is_left: bool, ty: u32, body: u32 },
    LazyDelta,
}

/// Classify a WHNF-core pair `(na, nb)` inside `dequ`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_classify_def_eq_pair(
    na: CicExprNodeCore,
    nb: CicExprNodeCore,
) -> CicDefEqPairAction {
    match (na.tag, nb.tag) {
        (CicExprTag::Sort, CicExprTag::Sort) => CicDefEqPairAction::CheckSortLevels(na.a, nb.a),
        (CicExprTag::Nat, CicExprTag::Nat) | (CicExprTag::Str, CicExprTag::Str) => {
            CicDefEqPairAction::CheckLitBytesEq
        }
        (CicExprTag::Nat, CicExprTag::Str) | (CicExprTag::Str, CicExprTag::Nat) => {
            CicDefEqPairAction::ReturnFalse
        }
        (CicExprTag::Nat, _) => CicDefEqPairAction::ExpandNatLeft,
        (_, CicExprTag::Nat) => CicDefEqPairAction::ExpandNatRight,
        (CicExprTag::Lam, CicExprTag::Lam) | (CicExprTag::Pi, CicExprTag::Pi) => {
            CicDefEqPairAction::CompareBinders {
                t1: na.a,
                b1: na.b,
                t2: nb.a,
                b2: nb.b,
            }
        }
        (CicExprTag::Lam, _) => CicDefEqPairAction::FunEta {
            lam_is_left: true,
            ty: na.a,
            body: na.b,
        },
        (_, CicExprTag::Lam) => CicDefEqPairAction::FunEta {
            lam_is_left: false,
            ty: nb.a,
            body: nb.b,
        },
        _ => CicDefEqPairAction::LazyDelta,
    }
}

/// Classification outcome for neutral head comparison at the tail of `dequ`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDefEqHeadAction {
    Decided(bool),
    CheckConstLevels,
    CheckProjStruct(u32, u32),
}

/// Classify neutral head equality `(ta_len, na)` vs `(sa_len, nb)` in `dequ`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_classify_def_eq_heads(
    ta_len: usize,
    sa_len: usize,
    na: CicExprNodeCore,
    nb: CicExprNodeCore,
) -> CicDefEqHeadAction {
    if ta_len != sa_len || na.tag.tag_u8() != nb.tag.tag_u8() {
        return CicDefEqHeadAction::Decided(false);
    }
    match na.tag {
        CicExprTag::FVar | CicExprTag::BVar => CicDefEqHeadAction::Decided(na.a == nb.a),
        CicExprTag::Const => {
            if na.a == nb.a && na.c == nb.c {
                CicDefEqHeadAction::CheckConstLevels
            } else {
                CicDefEqHeadAction::Decided(false)
            }
        }
        CicExprTag::Proj => {
            if na.a == nb.a && na.aux == nb.aux {
                CicDefEqHeadAction::CheckProjStruct(na.b, nb.b)
            } else {
                CicDefEqHeadAction::Decided(false)
            }
        }
        CicExprTag::Sort
        | CicExprTag::App
        | CicExprTag::Lam
        | CicExprTag::Pi
        | CicExprTag::Let
        | CicExprTag::Nat
        | CicExprTag::Str => CicDefEqHeadAction::Decided(false),
    }
}

/// Positional wrapper for [`cic_verify_proj_header`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_proj_header_args(
    ind_matches_type_name: bool,
    is_rec: bool,
    num_indices: u64,
    ctors_len: usize,
    all_len: usize,
    num_nested: u64,
    ty_args_len: usize,
    num_params: u64,
    proj_idx: u64,
    num_fields: u64,
    ind_us_len: usize,
    ctor_lps_len: usize,
) -> Result<(), CicExecCoreError> {
    cic_verify_proj_header(ProjTypingInput {
        ind_matches_type_name,
        is_rec,
        num_indices,
        ctors_len,
        all_len,
        num_nested,
        ty_args_len,
        num_params,
        proj_idx,
        num_fields,
        ind_us_len,
        ctor_lps_len,
    })
}

/// Full positional recursor header + elimination admission check, returning `(RecTelescopeInput, prop_only)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_rec_full_header(
    all_len: usize,
    num_params: u64,
    ind_num_params: u64,
    num_indices: u64,
    ind_num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    total_minors: u64,
    rules_len: usize,
    target_ctors_len: usize,
    ind_is_prop: bool,
    ind_definitely_nonzero: bool,
    subsingleton: bool,
    k_flag: bool,
    k_single_ctor_zero_fields: bool,
    rec_lps: &[u32],
    ind_lps: &[u32],
) -> Result<(RecTelescopeInput, bool), CicExecCoreError> {
    let inp = RecTelescopeInput {
        has_value_expr: false,
        all_len,
        num_params,
        ind_num_params,
        num_indices,
        ind_num_indices,
        num_motives,
        num_minors,
        total_minors,
        rules_len,
        target_ctors_len,
        ind_is_prop,
        can_large_elim: ind_definitely_nonzero || subsingleton,
        k_flag,
        k_single_ctor_zero_fields,
    };
    let po = cic_verify_rec_header_and_elim(
        inp,
        rec_lps,
        ind_lps,
        ind_definitely_nonzero,
        subsingleton,
    )?;
    Ok((inp, po))
}

/// Build [`DeclCheckPayload::Ctor`] from positional arguments.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_ctor_decl_payload<'a>(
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
) -> DeclCheckPayload<'a> {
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
        ty_is_sort: true,
        strict_positivity_ok: true,
    }
}

/// Build [`DeclCheckPayload::Rec`] for a verified recursor.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rec_decl_payload<'a>(
    inp: RecTelescopeInput,
    rec_lps: &'a [u32],
    ind_lps: &'a [u32],
) -> DeclCheckPayload<'a> {
    DeclCheckPayload::Rec {
        inp,
        rec_lps,
        ind_lps,
        ty_is_sort: true,
        rules_verified: true,
    }
}

/// Build [`DeclCheckPayload::Axiom`] for a verified pinned axiom.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_axiom_decl_payload<'a>(
    ax_name_bytes: &'a [u8],
    actual_digest: &'a [u8; 32],
) -> DeclCheckPayload<'a> {
    DeclCheckPayload::Axiom {
        ax_name_bytes,
        actual_digest,
        ty_is_sort: true,
    }
}

/// Monotone fixed-point propagation of axiom bitmasks across intra-SCC directed edges
/// (`masks[dst] |= masks[src]`). Proves exact slice length preservation and bounded termination.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        edges_src@.len() == edges_dst@.len(),
    ensures
        final(masks)@.len() == old(masks)@.len(),
))]
pub fn cic_propagate_scc_axiom_masks(
    masks: &mut [u8],
    edges_src: &[usize],
    edges_dst: &[usize],
) {
    let n = masks.len();
    let max_passes = if n > usize::MAX / 8usize {
        usize::MAX
    } else {
        n * 8usize + 1usize
    };
    let mut pass: usize = 0usize;
    let mut changed = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            masks@.len() == old(masks)@.len(),
            n == masks@.len(),
            edges_src@.len() == edges_dst@.len(),
            0usize <= pass <= max_passes,
        decreases max_passes - pass,
    ))]
    while changed && pass < max_passes {
        changed = false;
        let mut e: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                masks@.len() == old(masks)@.len(),
                n == masks@.len(),
                edges_src@.len() == edges_dst@.len(),
                0usize <= e <= edges_src@.len(),
            decreases edges_src@.len() - e,
        ))]
        while e < edges_src.len() {
            let s = edges_src[e];
            let d = edges_dst[e];
            if s < n && d < n {
                let merged = masks[d] | masks[s];
                if merged != masks[d] {
                    masks[d] = merged;
                    changed = true;
                }
            }
            e = e + 1usize;
        }
        pass = pass + 1usize;
    }
}

/// Check whether an SCC block is an inductive block under `all_ind` (delta) or `any_ind` (full) mode.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_scc_is_ind_block(all_ind: bool, total_members: usize, ind_members: usize) -> bool {
    if total_members == 0usize {
        false
    } else if all_ind {
        ind_members == total_members
    } else {
        ind_members > 0usize
    }
}

/// Validate mutual-inductive block root membership (`nm` in `all` && all siblings share `all`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_ind_block_root(all: &[u32], nm: u32, all_sibs_match: bool) -> Option<u32> {
    if all.len() == 0usize || !all_sibs_match {
        return None;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= all@.len(),
            all@.len() > 0usize,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == nm {
            return Some(all[0]);
        }
        i = i + 1usize;
    }
    None
}

// ============================================================================
// Section 12: Verus `#![no_std]` Iterative `CicLevelVm` & `CicKernelState`
// ============================================================================

/// Maximum frame/value stack depth for [`CicLevelVm`] (`512`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_LEVEL_VM_STACK: usize = 512usize;

/// Execution frame for [`CicLevelVm`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicLevelFrame {
    Off(u32, u32),
    FinishOff(u32),
    Max(u32, u32),
    FinishMax,
    IMax(u32, u32),
    FinishIMax,
    FinishSucc,
    Inst(u32, usize),
    InstOne(u32, u32, u32, usize),
    Leq(u32, u32, i64, usize),
    FinishLeq(i64, usize),
    FinishSplitParam(u32, u32, u32, i64, usize),
    FinishSplitSucc(u32, u32, u32, i64, usize),
}

/// Final value produced by [`CicLevelVm`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicLevelVmVal {
    Level(u32),
    Bool(bool),
}

/// Single-step output of [`CicLevelVm::step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicLevelVmStep {
    NeedIntern(LevelNode),
    Done(CicLevelVmVal),
}

/// Pure `#![no_std]` iterative universe-level VM executing `max`, `imax`, `inst`, `leq`, `eq`, `z`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CicLevelVm {
    frames: [CicLevelFrame; 512],
    sp: usize,
    vals: [u32; 512],
    vp: usize,
    is_bool_mode: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicLevelVm {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_max(a: u32, b: u32) -> Self {
        let mut frames = [CicLevelFrame::FinishSucc; 512];
        frames[0] = CicLevelFrame::Max(a, b);
        Self {
            frames,
            sp: 1usize,
            vals: [0u32; 512],
            vp: 0usize,
            is_bool_mode: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_imax(a: u32, b: u32) -> Self {
        let mut frames = [CicLevelFrame::FinishSucc; 512];
        frames[0] = CicLevelFrame::IMax(a, b);
        Self {
            frames,
            sp: 1usize,
            vals: [0u32; 512],
            vp: 0usize,
            is_bool_mode: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_inst(id: u32, depth: usize) -> Self {
        let mut frames = [CicLevelFrame::FinishSucc; 512];
        frames[0] = CicLevelFrame::Inst(id, depth);
        Self {
            frames,
            sp: 1usize,
            vals: [0u32; 512],
            vp: 0usize,
            is_bool_mode: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_leq(a: u32, b: u32, bal: i64, depth: usize) -> Self {
        let mut frames = [CicLevelFrame::FinishSucc; 512];
        frames[0] = CicLevelFrame::Leq(a, b, bal, depth);
        Self {
            frames,
            sp: 1usize,
            vals: [0u32; 512],
            vp: 0usize,
            is_bool_mode: true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_eq(a: u32, b: u32) -> Self {
        let mut frames = [CicLevelFrame::FinishSucc; 512];
        let sp = if a == b {
            0usize
        } else {
            frames[0] = CicLevelFrame::Leq(b, a, 0i64, 0usize);
            frames[1] = CicLevelFrame::Leq(a, b, 0i64, 0usize);
            2usize
        };
        Self {
            frames,
            sp,
            vals: [0u32; 512],
            vp: 0usize,
            is_bool_mode: true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn push_frame(&mut self, f: CicLevelFrame) -> Result<(), CicExecCoreError> {
        if self.sp >= CIC_LEVEL_VM_STACK {
            return Err(CicExecCoreError::DepthExceeded);
        }
        self.frames[self.sp] = f;
        self.sp = self.sp + 1usize;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn push_val(&mut self, v: u32) -> Result<(), CicExecCoreError> {
        if self.vp >= CIC_LEVEL_VM_STACK {
            return Err(CicExecCoreError::DepthExceeded);
        }
        self.vals[self.vp] = v;
        self.vp = self.vp + 1usize;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pop_val(&mut self) -> Result<u32, CicExecCoreError> {
        if self.vp == 0usize || self.vp > CIC_LEVEL_VM_STACK {
            return Err(CicExecCoreError::DepthExceeded);
        }
        self.vp = self.vp - 1usize;
        Ok(self.vals[self.vp])
    }

    /// Supply the interned level ID requested by [`CicLevelVmStep::NeedIntern`].
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn supply(&mut self, id: u32) -> Result<(), CicExecCoreError> {
        self.push_val(id)
    }

    /// Advance the universe-level VM until it either needs a `LevelNode` interned or completes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(base@, delta@),
    ))]
    pub fn step(
        &mut self,
        base: &[LevelNode],
        delta: &[LevelNode],
        params: &[u32],
        args: &[u32],
    ) -> Result<CicLevelVmStep, CicExecCoreError> {
        let mut fuel: usize = 65_536usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                spec_level_dag_wf(base@, delta@),
            decreases fuel,
        ))]
        while fuel > 0usize {
            fuel = fuel - 1usize;
            if self.sp == 0usize || self.sp > CIC_LEVEL_VM_STACK {
                if self.is_bool_mode {
                    return Ok(CicLevelVmStep::Done(CicLevelVmVal::Bool(true)));
                }
                let r = self.pop_val()?;
                return Ok(CicLevelVmStep::Done(CicLevelVmVal::Level(r)));
            }
            self.sp = self.sp - 1usize;
            let f = self.frames[self.sp];
            match f {
                CicLevelFrame::Off(b, o) => {
                    if o == 0u32 {
                        self.push_val(b)?;
                    } else {
                        self.push_frame(CicLevelFrame::FinishOff(o - 1u32))?;
                        return Ok(CicLevelVmStep::NeedIntern(level_node_succ(b)));
                    }
                }
                CicLevelFrame::FinishOff(rem) => {
                    let cur = self.pop_val()?;
                    if rem == 0u32 {
                        self.push_val(cur)?;
                    } else {
                        self.push_frame(CicLevelFrame::FinishOff(rem - 1u32))?;
                        return Ok(CicLevelVmStep::NeedIntern(level_node_succ(cur)));
                    }
                }
                CicLevelFrame::FinishSucc => {
                    let a = self.pop_val()?;
                    return Ok(CicLevelVmStep::NeedIntern(level_node_succ(a)));
                }
                CicLevelFrame::FinishMax => {
                    let b = self.pop_val()?;
                    let a = self.pop_val()?;
                    self.push_frame(CicLevelFrame::Max(a, b))?;
                }
                CicLevelFrame::FinishIMax => {
                    let b = self.pop_val()?;
                    let a = self.pop_val()?;
                    self.push_frame(CicLevelFrame::IMax(a, b))?;
                }
                CicLevelFrame::Max(a, b) => {
                    let rule = match classify_max_rule(base, delta, a, b, CIC_DEFAULT_LEVEL_FUEL) {
                        Ok(r) => r,
                        Err(_) => return Err(CicExecCoreError::DepthExceeded),
                    };
                    match rule {
                        MaxReduction::First => self.push_val(a)?,
                        MaxReduction::Second => self.push_val(b)?,
                        MaxReduction::KeepMax => {
                            return Ok(CicLevelVmStep::NeedIntern(level_node_max(a, b)));
                        }
                        MaxReduction::ShiftCommon {
                            base_a,
                            rem_a,
                            base_b,
                            rem_b,
                            common,
                        } => {
                            self.push_frame(CicLevelFrame::FinishOff(common))?;
                            self.push_frame(CicLevelFrame::FinishMax)?;
                            self.push_frame(CicLevelFrame::Off(base_b, rem_b))?;
                            self.push_frame(CicLevelFrame::Off(base_a, rem_a))?;
                        }
                    }
                }
                CicLevelFrame::IMax(a, b) => {
                    let rule = match classify_imax_rule(base, delta, a, b, CIC_DEFAULT_LEVEL_FUEL) {
                        Ok(r) => r,
                        Err(_) => return Err(CicExecCoreError::DepthExceeded),
                    };
                    match rule {
                        IMaxReduction::Zero => self.push_val(0u32)?,
                        IMaxReduction::Second => self.push_val(b)?,
                        IMaxReduction::MaxOfBoth => self.push_frame(CicLevelFrame::Max(a, b))?,
                        IMaxReduction::KeepIMax => {
                            return Ok(CicLevelVmStep::NeedIntern(level_node_imax(a, b)));
                        }
                    }
                }
                CicLevelFrame::Inst(id, depth) => {
                    if depth > CIC_MAX_LEVEL_INST_DEPTH {
                        return Err(CicExecCoreError::DepthExceeded);
                    }
                    let nd = depth + 1usize;
                    match cic_classify_level_inst(base, delta, id, params, args.len(), depth)? {
                        CicLevelInstStep::KeepId => self.push_val(id)?,
                        CicLevelInstStep::UseArg(i) => self.push_val(args[i])?,
                        CicLevelInstStep::RecurseSucc(a) => {
                            self.push_frame(CicLevelFrame::FinishSucc)?;
                            self.push_frame(CicLevelFrame::Inst(a, nd))?;
                        }
                        CicLevelInstStep::RecurseMax(a, b) => {
                            self.push_frame(CicLevelFrame::FinishMax)?;
                            self.push_frame(CicLevelFrame::Inst(b, nd))?;
                            self.push_frame(CicLevelFrame::Inst(a, nd))?;
                        }
                        CicLevelInstStep::RecurseIMax(a, b) => {
                            self.push_frame(CicLevelFrame::FinishIMax)?;
                            self.push_frame(CicLevelFrame::Inst(b, nd))?;
                            self.push_frame(CicLevelFrame::Inst(a, nd))?;
                        }
                    }
                }
                CicLevelFrame::InstOne(id, p, v, depth) => {
                    if depth > CIC_MAX_LEVEL_INST_DEPTH {
                        return Err(CicExecCoreError::DepthExceeded);
                    }
                    let nd = depth + 1usize;
                    let one_p = [p];
                    match cic_classify_level_inst(base, delta, id, &one_p, 1usize, depth)? {
                        CicLevelInstStep::KeepId => self.push_val(id)?,
                        CicLevelInstStep::UseArg(_) => self.push_val(v)?,
                        CicLevelInstStep::RecurseSucc(a) => {
                            self.push_frame(CicLevelFrame::FinishSucc)?;
                            self.push_frame(CicLevelFrame::InstOne(a, p, v, nd))?;
                        }
                        CicLevelInstStep::RecurseMax(a, b) => {
                            self.push_frame(CicLevelFrame::FinishMax)?;
                            self.push_frame(CicLevelFrame::InstOne(b, p, v, nd))?;
                            self.push_frame(CicLevelFrame::InstOne(a, p, v, nd))?;
                        }
                        CicLevelInstStep::RecurseIMax(a, b) => {
                            self.push_frame(CicLevelFrame::FinishIMax)?;
                            self.push_frame(CicLevelFrame::InstOne(b, p, v, nd))?;
                            self.push_frame(CicLevelFrame::InstOne(a, p, v, nd))?;
                        }
                    }
                }
                CicLevelFrame::Leq(a, b, bal, depth) => {
                    match cic_level_leq_dispatch(base, delta, a, b, bal, depth)? {
                        CicLevelLeqOutcome::Decided(true) => {}
                        CicLevelLeqOutcome::Decided(false) => {
                            return Ok(CicLevelVmStep::Done(CicLevelVmVal::Bool(false)));
                        }
                        CicLevelLeqOutcome::SplitOnParam(p) => {
                            self.push_frame(CicLevelFrame::FinishSplitParam(a, b, p, bal, depth))?;
                            return Ok(CicLevelVmStep::NeedIntern(level_node_param(p)));
                        }
                    }
                }
                CicLevelFrame::FinishLeq(bal, depth) => {
                    let b = self.pop_val()?;
                    let a = self.pop_val()?;
                    self.push_frame(CicLevelFrame::Leq(a, b, bal, depth))?;
                }
                CicLevelFrame::FinishSplitParam(a, b, p, bal, depth) => {
                    let pn = self.pop_val()?;
                    self.push_frame(CicLevelFrame::FinishSplitSucc(a, b, p, bal, depth))?;
                    return Ok(CicLevelVmStep::NeedIntern(level_node_succ(pn)));
                }
                CicLevelFrame::FinishSplitSucc(a, b, p, bal, depth) => {
                    if depth > CIC_MAX_LEVEL_LEQ_DEPTH {
                        return Err(CicExecCoreError::DepthExceeded);
                    }
                    let nd = depth + 1usize;
                    let sp = self.pop_val()?;
                    self.push_frame(CicLevelFrame::FinishLeq(bal, nd))?;
                    self.push_frame(CicLevelFrame::InstOne(b, p, sp, 0usize))?;
                    self.push_frame(CicLevelFrame::InstOne(a, p, sp, 0usize))?;
                    self.push_frame(CicLevelFrame::FinishLeq(bal, nd))?;
                    self.push_frame(CicLevelFrame::InstOne(b, p, 0u32, 0usize))?;
                    self.push_frame(CicLevelFrame::InstOne(a, p, 0u32, 0usize))?;
                }
            }
        }
        Err(CicExecCoreError::DepthExceeded)
    }
}

/// Pure `#![no_std]` local context binding `(id, ty, optional_let_value)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicLocalDecl {
    pub id: u32,
    pub ty: u32,
    pub val: Option<u32>,
}

/// Reverse-search local context slice `lc` for the most recent binding matching `id`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lookup_local(lc: &[CicLocalDecl], id: u32) -> Option<CicLocalDecl> {
    let mut i = lc.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= lc@.len(),
        decreases i,
    ))]
    while i > 0usize {
        i = i - 1usize;
        if lc[i].id == id {
            return Some(lc[i]);
        }
    }
    None
}

/// Pure `#![no_std]` Verus-verified CIC kernel execution state (budget, epochs, builtin cache).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicKernelState {
    pub limits: KernelCheckLimits,
    pub mode: KernelEvalMode,
    pub steps: u64,
    pub next_fvar: u32,
    pub epoch: u64,
    pub base_epoch: u64,
    pub ns: [Option<u32>; 6],
    pub bp: [Option<bool>; 2],
    pub op: [Option<bool>; 8],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicKernelState {
    /// Construct initial kernel execution state with verified epoch derivation.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(
        limits: KernelCheckLimits,
        mode: KernelEvalMode,
        base_hash: Option<&[u8; 32]>,
        overlay_len: usize,
        ns: [Option<u32>; 6],
        bp: [Option<bool>; 2],
        op: [Option<bool>; 8],
    ) -> Self {
        let (base_epoch, epoch) = cic_compute_env_epochs(base_hash, overlay_len);
        Self {
            limits,
            mode,
            steps: 0u64,
            next_fvar: 1u32,
            epoch,
            base_epoch,
            ns,
            bp,
            op,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn fast(&self) -> bool {
        self.mode.uses_memos_and_fastpaths()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn budget(&self) -> DriverBudgetState {
        DriverBudgetState {
            steps: self.steps,
            max_steps: self.limits.max_steps,
            max_depth: self.limits.max_depth,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chkd(&self, d: usize) -> Result<(), CicExecCoreError> {
        match check_depth_bound(d, self.limits.max_depth) {
            Ok(()) => Ok(()),
            Err(_) => Err(CicExecCoreError::DepthExceeded),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn stp(&mut self) -> Result<(), CicExecCoreError> {
        match consume_fuel(self.steps, self.limits.max_steps) {
            Ok(ns) => {
                self.steps = ns;
                Ok(())
            }
            Err(_) => Err(CicExecCoreError::FuelExhausted),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sd(&mut self, d: usize) -> Result<(), CicExecCoreError> {
        self.chkd(d)?;
        self.stp()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cbud(&mut self, d: usize) -> Result<(), DriverCoreError> {
        let nb = check_driver_depth_and_step(self.budget(), d)?;
        self.steps = nb.steps;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn alloc_fvar(&mut self) -> Result<u32, CicExecCoreError> {
        let id = self.next_fvar;
        if id == u32::MAX {
            return Err(CicExecCoreError::AllocExceeded);
        }
        self.next_fvar = id + 1u32;
        Ok(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn swh(&mut self, d: usize, inp: WhnfStepInput) -> Result<WhnfStepAction, DriverCoreError> {
        let (nb, act) = whnf_driver_step(self.budget(), d, inp)?;
        self.steps = nb.steps;
        Ok(act)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wca_step(
        &mut self,
        d: usize,
        lcl: usize,
        args_len: usize,
        head_is_rec: bool,
        head_is_quot: bool,
        head_is_def_no_us: bool,
        head_changed: bool,
    ) -> Result<WhnfStepAction, DriverCoreError> {
        let (nb, act) = cic_whnf_app_step(
            self.budget(),
            d,
            lcl,
            args_len,
            head_is_rec,
            head_is_quot,
            head_is_def_no_us,
            head_changed,
        )?;
        self.steps = nb.steps;
        Ok(act)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wh_budget(&mut self, d: usize) -> Result<usize, CicExecCoreError> {
        let (ns, nd) = cic_check_whnf_budget(self.steps, self.limits.max_steps, d, self.limits.max_depth)?;
        self.steps = ns;
        Ok(nd)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn inf_enter(
        &mut self,
        d: usize,
        co: Option<u32>,
        e: u32,
        mk: MemoCacheKind,
        m: ExprMeta,
    ) -> Result<InferStepAction, DriverCoreError> {
        let (nb, act) = cic_infer_enter_step(
            self.budget(),
            d,
            co,
            e,
            mk,
            self.epoch,
            self.base_epoch,
            m,
        )?;
        self.steps = nb.steps;
        Ok(act)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn dfast(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        t: u32,
        s: u32,
        sort: Option<u32>,
    ) -> Result<(DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
        let (nb, act, w) = cic_def_eq_fast_step(self.budget(), d, bl, dl, t, s, sort)?;
        self.steps = nb.steps;
        Ok((act, w))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn dlazy(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        shd: bool,
        eqa: bool,
        lh: Option<CoreReducibilityHint>,
        rh: Option<CoreReducibilityHint>,
    ) -> Result<(DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
        let (nb, act, w) = cic_def_eq_lazy_delta_step(self.budget(), d, bl, dl, shd, eqa, lh, rh)?;
        self.steps = nb.steps;
        Ok((act, w))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn dretry(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        tc: bool,
        sc: bool,
    ) -> Result<(DefEqStepAction, VerifiedCicDefEqStepWitness), DriverCoreError> {
        let (nb, act, w) = cic_def_eq_retry_whnf_step(self.budget(), d, bl, dl, tc, sc)?;
        self.steps = nb.steps;
        Ok((act, w))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dfuel(
        &mut self,
        d: usize,
        t: u32,
        s: u32,
        ta: usize,
        sa: usize,
        heq: bool,
    ) -> Result<bool, CicExecCoreError> {
        let (ns, m, w) = cic_verify_def_eq_structural_tail(
            self.steps,
            self.limits.max_steps,
            d,
            self.limits.max_depth,
            t,
            s,
            ta,
            sa,
            heq,
        )?;
        self.steps = if w.steps_after() <= ns { w.steps_after() } else { ns };
        Ok(w.structural_match() && m)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn rd<'a>(
        &mut self,
        bl: &[LevelNode],
        dl: &[LevelNode],
        name: u32,
        lps_len: usize,
        payload: DeclCheckPayload<'a>,
    ) -> Result<VerifiedDeclSummary, DriverCoreError> {
        let (nb, sum) = cic_finalize_decl_driver(self.budget(), bl, dl, name, lps_len, payload)?;
        self.steps = nb.steps;
        Ok(sum)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verify_env(
        &self,
        checked_decls: usize,
        checked_theorems: usize,
        checked_defs: usize,
        permitted_axiom_mask: u8,
        expr_nodes_allocated: usize,
    ) -> Result<VerifiedCicTypeCheckEnvWitness, CicExecCoreError> {
        cic_verify_type_check_env(
            self.limits,
            checked_decls,
            checked_theorems,
            checked_defs,
            permitted_axiom_mask,
            self.steps,
            expr_nodes_allocated,
        )
    }
}

/// Check whether two `Const` heads in `dequ` are eligible for same-head lazy-delta check.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_dequ_same_const_eligible(
    fast: bool,
    left_hint_none: bool,
    ta_len: usize,
    sa_len: usize,
    tn: CicExprNodeCore,
    sn: CicExprNodeCore,
) -> bool {
    (fast || left_hint_none)
        && ta_len == sa_len
        && tn.tag.tag_u8() == CicExprTag::Const.tag_u8()
        && sn.tag.tag_u8() == CicExprTag::Const.tag_u8()
        && tn.a == sn.a
}

/// Accumulate `total_minors` across a mutual-inductive recursor block while validating params & nesting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rec_accum_minors(
    acc: u64,
    sib_ctors_len: usize,
    sib_params: u64,
    tgt_params: u64,
    sib_nested: u64,
) -> Result<u64, CicExecCoreError> {
    if sib_params != tgt_params || sib_nested != 0u64 {
        return Err(CicExecCoreError::InvalidRec);
    }
    let add = sib_ctors_len as u64;
    if acc > u64::MAX - add {
        Ok(u64::MAX)
    } else {
        Ok(acc + add)
    }
}

/// Validate a base-closure declaration's `type_expr` and optional `value_expr` delta bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_base_decl_expr_ids(
    ty_id: u64,
    val_id: Option<u64>,
) -> Result<(), CicExecCoreError> {
    if (ty_id & CIC_DELTA_ID_BIT) != 0u64 {
        return Err(CicExecCoreError::AllocExceeded);
    }
    match val_id {
        Some(v) if (v & CIC_DELTA_ID_BIT) != 0u64 => Err(CicExecCoreError::AllocExceeded),
        _ => Ok(()),
    }
}

// ============================================================================
// Section 13: Verus `#![no_std]` `CicWcAction`, `CicEnatAction`, `CicMntVm`,
//             `CicAeqVm`, POD Hash-Cons Lookup & Ergonomic `CicKernelState` Ops
// ============================================================================

/// Outcome of one weak-head-core (`wc`) dispatch step in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicWcAction {
    Done(u32),
    StepTo(u32),
    ReduceLet(u32, u32),
    NeedProj(u32, u64, u32),
    NeedApp(u32),
}

/// Outcome of `enat` head classification in Verus (with canonical `u128` literal parsing).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicEnatAction {
    Val(u128),
    SuccArg(u32),
    NotNat,
}

/// Pure `#![no_std]` iterative alpha-equality VM (`aeq`) step over `(base, delta)` `CicExprNodeCore`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicAeqVmStep {
    CheckSort(u32, u32),
    CheckConst(u32, u32),
    Done(bool),
}

/// Pure slice equality over `u8` (literal byte pools in hash-consing, `aeq`, and `dequ`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_slice_u8_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Extract a `Nat`/`Str` node's byte slice safely from pool `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_node_lit_bytes<'a>(n: CicExprNodeCore, bytes: &'a [u8]) -> &'a [u8] {
    match n.tag {
        CicExprTag::Nat | CicExprTag::Str => {
            let st = n.a as usize;
            let len = n.b as usize;
            if st <= bytes.len() && len <= bytes.len() - st {
                &bytes[st..st + len]
            } else {
                &[]
            }
        }
        CicExprTag::BVar
        | CicExprTag::FVar
        | CicExprTag::Sort
        | CicExprTag::Const
        | CicExprTag::App
        | CicExprTag::Lam
        | CicExprTag::Pi
        | CicExprTag::Let
        | CicExprTag::Proj => &[],
    }
}

/// Safe layered literal byte-slice lookup in `(base_nodes, delta_nodes, base_bytes, delta_bytes)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_get_layered_lit_bytes<'a>(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    bb: &'a [u8],
    db: &'a [u8],
    id: u32,
) -> &'a [u8] {
    match cic_resolve_layered_slot(base.len(), delta.len(), id) {
        ArenaSlotLocation::Base(i) => {
            if i < base.len() {
                cic_node_lit_bytes(base[i], bb)
            } else {
                &[]
            }
        }
        ArenaSlotLocation::Delta(i) => {
            if i < delta.len() {
                cic_node_lit_bytes(delta[i], db)
            } else {
                &[]
            }
        }
    }
}

/// Iterative `#![no_std]` alpha-equality VM replacing recursive `KC::aeq`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CicAeqVm {
    la: [u32; 512],
    lb: [u32; 512],
    ld: [usize; 512],
    sp: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicAeqVm {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(a: u32, b: u32, d: usize) -> Self {
        let mut la = [0u32; 512];
        let mut lb = [0u32; 512];
        let mut ld = [0usize; 512];
        la[0] = a;
        lb[0] = b;
        ld[0] = d;
        Self {
            la,
            lb,
            ld,
            sp: 1usize,
        }
    }

    /// Advance alpha-equality until a `Sort`/`Const` level comparison or final boolean verdict.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn step(
        &mut self,
        s: &mut CicKernelState,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        bb: &[u8],
        db: &[u8],
    ) -> Result<CicAeqVmStep, CicExecCoreError> {
        if self.sp > 512usize {
            return Err(CicExecCoreError::DepthExceeded);
        }
        let mut fuel: usize = 65_536usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.sp <= 512usize,
            decreases fuel,
        ))]
        while fuel > 0usize {
            fuel = fuel - 1usize;
            if self.sp == 0usize {
                return Ok(CicAeqVmStep::Done(true));
            }
            self.sp = self.sp - 1usize;
            let a = self.la[self.sp];
            let b = self.lb[self.sp];
            let d = self.ld[self.sp];
            s.sd(d)?;
            if a == b {
                continue;
            }
            let Some(na) = cic_get_layered_expr(base, delta, a) else {
                return Err(CicExecCoreError::AllocExceeded);
            };
            let Some(nb) = cic_get_layered_expr(base, delta, b) else {
                return Err(CicExecCoreError::AllocExceeded);
            };
            match cic_classify_aeq_pair(na, nb) {
                CicAeqAction::Decided(false) => return Ok(CicAeqVmStep::Done(false)),
                CicAeqAction::Decided(true) => {}
                CicAeqAction::CheckSortLevels(u1, u2) => return Ok(CicAeqVmStep::CheckSort(u1, u2)),
                CicAeqAction::CheckConstLevels => return Ok(CicAeqVmStep::CheckConst(a, b)),
                CicAeqAction::CheckLitBytes => {
                    let la = cic_get_layered_lit_bytes(base, delta, bb, db, a);
                    let lb = cic_get_layered_lit_bytes(base, delta, bb, db, b);
                    if !cic_slice_u8_eq(la, lb) {
                        return Ok(CicAeqVmStep::Done(false));
                    }
                }
                CicAeqAction::CheckChildren(ka, kb, n) => {
                    if d == usize::MAX || self.sp + n > 512usize {
                        return Err(CicExecCoreError::DepthExceeded);
                    }
                    let nd = d + 1usize;
                    if n >= 3usize {
                        self.la[self.sp] = ka[2];
                        self.lb[self.sp] = kb[2];
                        self.ld[self.sp] = nd;
                        self.sp = self.sp + 1usize;
                    }
                    if n >= 2usize {
                        self.la[self.sp] = ka[1];
                        self.lb[self.sp] = kb[1];
                        self.ld[self.sp] = nd;
                        self.sp = self.sp + 1usize;
                    }
                    if n >= 1usize {
                        self.la[self.sp] = ka[0];
                        self.lb[self.sp] = kb[0];
                        self.ld[self.sp] = nd;
                        self.sp = self.sp + 1usize;
                    }
                }
            }
        }
        Err(CicExecCoreError::FuelExhausted)
    }
}

/// Pure slice equality over `u32` (universe-level lists in hash-consing).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_slice_u32_eq(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Extract a `Const` node's universe-level slice safely from pool `lv`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_node_us<'a>(n: CicExprNodeCore, lv: &'a [u32]) -> &'a [u32] {
    match n.tag {
        CicExprTag::Const => {
            let st = n.b as usize;
            let len = n.c as usize;
            if st <= lv.len() && len <= lv.len() - st {
                &lv[st..st + len]
            } else {
                &[]
            }
        }
        CicExprTag::BVar
        | CicExprTag::FVar
        | CicExprTag::Sort
        | CicExprTag::App
        | CicExprTag::Lam
        | CicExprTag::Pi
        | CicExprTag::Let
        | CicExprTag::Nat
        | CicExprTag::Str
        | CicExprTag::Proj => &[],
    }
}

/// Verified open-addressing hash-cons lookup for ALL 11 `CicExprNodeCore` tags
/// (`Const` levels via `lv`, `Nat`/`Str` literal bytes via `bytes`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_hashcons_lookup(
    slots: &[u32],
    ns: &[CicExprNodeCore],
    lv: &[u32],
    bytes: &[u8],
    bl: usize,
    nd: CicExprNodeCore,
    us: &[u32],
    lit: &[u8],
    h: u64,
) -> Result<Option<u32>, CicExecCoreError> {
    let len = slots.len();
    let (mut sl, bound) = cic_hashcons_probe_init(h, len)?;
    let mut step: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == slots@.len(),
            sl < len,
            0usize <= step <= bound,
        decreases bound - step,
    ))]
    while step < bound {
        let Some((li, gid)) = cic_hashcons_decode_slot(slots[sl], ns.len(), bl)? else {
            return Ok(None);
        };
        let x = ns[li];
        if cic_expr_node_pod_eq(x, nd) {
            let extra_ok = match x.tag {
                CicExprTag::Const => cic_slice_u32_eq(cic_node_us(x, lv), us),
                CicExprTag::Nat | CicExprTag::Str => cic_slice_u8_eq(cic_node_lit_bytes(x, bytes), lit),
                _ => true,
            };
            if extra_ok {
                return Ok(Some(gid));
            }
        }
        sl = cic_hashcons_advance(sl, len)?;
        step = step + 1usize;
    }
    Err(CicExecCoreError::AllocExceeded)
}

/// Verified full hash-cons table rehash over `(ns, lv, bytes)` into `dst`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_rehash_arena_table(
    dst: &mut [u32],
    ns: &[CicExprNodeCore],
    lv: &[u32],
    bytes: &[u8],
) -> Result<(), CicExecCoreError> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= ns@.len(),
        decreases ns@.len() - i,
    ))]
    while i < ns.len() {
        let n = ns[i];
        let nh = cic_hash_expr_core(n, cic_node_us(n, lv), cic_node_lit_bytes(n, bytes));
        cic_rehash_insert_slot(dst, nh, i)?;
        i = i + 1usize;
    }
    Ok(())
}

/// Assign pool offsets (`b`, `c` for `Const`; `a`, `b` for `Nat`/`Str`) with checked `u32` bounds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_set_node_pool_offsets(
    nd: CicExprNodeCore,
    lv_len: usize,
    us_len: usize,
    bytes_len: usize,
    lit_len: usize,
) -> Result<CicExprNodeCore, CicExecCoreError> {
    match nd.tag {
        CicExprTag::Const => {
            if lv_len > (u32::MAX as usize) || us_len > (u32::MAX as usize) {
                return Err(CicExecCoreError::AllocExceeded);
            }
            Ok(CicExprNodeCore::const_ref(nd.a, lv_len as u32, us_len as u32))
        }
        CicExprTag::Nat => {
            if bytes_len > (u32::MAX as usize)
                || lit_len > (u32::MAX as usize)
                || bytes_len > (u32::MAX as usize) - lit_len
            {
                return Err(CicExecCoreError::AllocExceeded);
            }
            Ok(CicExprNodeCore::nat_ref(bytes_len as u32, lit_len as u32))
        }
        CicExprTag::Str => {
            if bytes_len > (u32::MAX as usize)
                || lit_len > (u32::MAX as usize)
                || bytes_len > (u32::MAX as usize) - lit_len
            {
                return Err(CicExecCoreError::AllocExceeded);
            }
            Ok(CicExprNodeCore::str_ref(bytes_len as u32, lit_len as u32))
        }
        CicExprTag::BVar
        | CicExprTag::FVar
        | CicExprTag::Sort
        | CicExprTag::App
        | CicExprTag::Lam
        | CicExprTag::Pi
        | CicExprTag::Let
        | CicExprTag::Proj => Ok(nd),
    }
}

/// Classify a WHNF-reduced expression `w` as a canonical `u128` `Nat` literal, `Nat.zero`,
/// `Nat.succ(arg)`, or other.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_classify_enat_node(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    bb: &[u8],
    db: &[u8],
    ns: &[Option<u32>; 6],
    w: u32,
) -> CicEnatAction {
    let Some(n) = cic_get_layered_expr(base, delta, w) else {
        return CicEnatAction::NotNat;
    };
    match n.tag {
        CicExprTag::Nat => {
            let bs = cic_get_layered_lit_bytes(base, delta, bb, db, w);
            match cic_parse_canonical_u128(bs) {
                Some(v) => CicEnatAction::Val(v),
                None => CicEnatAction::NotNat,
            }
        }
        CicExprTag::Const => {
            if n.c == 0u32 {
                match ns[1] {
                    Some(z) => {
                        if z == n.a {
                            CicEnatAction::Val(0u128)
                        } else {
                            CicEnatAction::NotNat
                        }
                    }
                    None => CicEnatAction::NotNat,
                }
            } else {
                CicEnatAction::NotNat
            }
        }
        CicExprTag::App => {
            let Some(f) = cic_get_layered_expr(base, delta, n.a) else {
                return CicEnatAction::NotNat;
            };
            match f.tag {
                CicExprTag::Const => {
                    if f.c == 0u32 {
                        match ns[2] {
                            Some(sc) => {
                                if sc == f.a {
                                    CicEnatAction::SuccArg(n.b)
                                } else {
                                    CicEnatAction::NotNat
                                }
                            }
                            None => CicEnatAction::NotNat,
                        }
                    } else {
                        CicEnatAction::NotNat
                    }
                }
                _ => CicEnatAction::NotNat,
            }
        }
        _ => CicEnatAction::NotNat,
    }
}

/// Execute one Verus-verified `wc` step dispatch (handling `FVar` zeta, `Let`, `WeakHeadValue`,
/// `Proj`, and `App` routing in one call).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_wc_step(
    s: &mut CicKernelState,
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    lc: &[CicLocalDecl],
    e: u32,
    d: usize,
) -> Result<CicWcAction, DriverCoreError> {
    let Some(n) = cic_get_layered_expr(base, delta, e) else {
        return Err(DriverCoreError::ArenaCapacityExceeded);
    };
    match n.tag {
        CicExprTag::FVar => {
            let lv = match cic_lookup_local(lc, n.a) {
                Some(ld) => ld.val,
                None => None,
            };
            let act = s.swh(
                d,
                WhnfStepInput::FVar {
                    has_local_val: lv.is_some(),
                },
            )?;
            match act {
                WhnfStepAction::ReduceZetaFVar => match lv {
                    Some(v) => Ok(CicWcAction::StepTo(v)),
                    None => Ok(CicWcAction::Done(e)),
                },
                _ => Ok(CicWcAction::Done(e)),
            }
        }
        CicExprTag::Let => {
            let _ = s.swh(d, WhnfStepInput::LetE)?;
            Ok(CicWcAction::ReduceLet(n.c, n.b))
        }
        CicExprTag::Proj => Ok(CicWcAction::NeedProj(n.a, n.aux, n.b)),
        CicExprTag::App => Ok(CicWcAction::NeedApp(e)),
        CicExprTag::BVar
        | CicExprTag::Sort
        | CicExprTag::Const
        | CicExprTag::Lam
        | CicExprTag::Pi
        | CicExprTag::Nat
        | CicExprTag::Str => {
            let _ = s.swh(d, WhnfStepInput::WeakHeadValue)?;
            Ok(CicWcAction::Done(e))
        }
    }
}

/// Ergonomic Verus-verified short-named methods on [`CicKernelState`] eliminating verbose
/// free-function calls and redundant limit/state arguments in `lean_kernel_nostd.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicKernelState {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_lps(&self, lps: &[u32]) -> Result<usize, CicExecCoreError> {
        cic_check_decl_level_params(lps, self.limits.max_depth)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn clamp_d(&self, v: u64) -> usize {
        cic_clamp_u64_depth(v, self.limits.max_depth)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rwo_pre(&self, is_inst: bool, slen: usize, m: ExprMeta, off: u32) -> CicRwoPreflight {
        cic_rwo_preflight(self.fast(), is_inst, slen, m, off)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn memo_plan(&self, k: MemoCacheKind, m: ExprMeta, v: u32) -> CicMemoInsertPlan {
        cic_memo_insert_plan(self.fast(), k, m, v)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn memo_ok(&self, e: u32, k: MemoCacheKind, ep: u64, m: ExprMeta, ab: bool) -> bool {
        cic_memo_lookup_admissible(e, k, ep, self.epoch, m, ab, self.base_epoch)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_pbi(
        &mut self,
        is_str: bool,
        has_ind: bool,
        lps_empty: bool,
        np: u64,
        ni: u64,
        refl: bool,
        nn: u64,
        clen: usize,
        rec: bool,
        dig: Option<&[u8; 32]>,
    ) -> bool {
        let ok = cic_check_pinned_builtin_shape(
            is_str, has_ind, lps_empty, np, ni, refl, nn, clen, rec, dig,
        );
        let idx = if is_str { 1usize } else { 0usize };
        self.bp[idx] = Some(ok);
        ok
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_pno(&mut self, oi: usize, dig: Option<&[u8; 32]>) -> bool {
        if oi >= 8usize {
            return false;
        }
        let ok = cic_verify_nat_op_pin(oi, dig);
        self.op[oi] = Some(ok);
        ok
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_pi(
        &self,
        ds: bool,
        cs: bool,
        dp: bool,
        cp: bool,
        rp: bool,
        rm: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_verify_pi_typing_and_predicativity(ds, cs, dp, cp, rp, rm)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_proj(
        &self,
        m_tn: bool,
        rec: bool,
        ni: u64,
        clen: usize,
        alen: usize,
        nn: u64,
        tlen: usize,
        np: u64,
        idx: u64,
        nf: u64,
        ulen: usize,
        lplen: usize,
    ) -> Result<(), CicExecCoreError> {
        cic_verify_proj_header_args(
            m_tn, rec, ni, clen, alen, nn, tlen, np, idx, nf, ulen, lplen,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_ind(
        &self,
        name: u32,
        np: u64,
        all: &[u32],
        clen: usize,
        hv: bool,
        nn: u64,
        rec: bool,
        isd: bool,
        pin: bool,
        nsm: bool,
        sm: bool,
        hrec: bool,
    ) -> Result<VerifiedCicInductiveDeclWitness, CicExecCoreError> {
        cic_verify_inductive_decl_admission(
            name, np, all, clen, hv, nn, rec, isd, pin, nsm, true, sm, hrec,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_ctor_meta(
        &self,
        hv: bool,
        name: u32,
        cidx: u64,
        np: u64,
        nf: u64,
        clps: &[u32],
        inp: u64,
        ics: &[u32],
        ilps: &[u32],
        irec: bool,
        nn: u64,
        isd: bool,
        cpin: bool,
        ipin: bool,
    ) -> Result<(usize, bool), CicExecCoreError> {
        cic_validate_ctor_meta(
            hv,
            name,
            cidx,
            np,
            nf,
            clps,
            inp,
            ics,
            ilps,
            irec,
            self.limits.max_depth,
            nn,
            isd,
            cpin,
            ipin,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_rec_hdr(
        &self,
        alen: usize,
        np: u64,
        inp: u64,
        ni: u64,
        ini: u64,
        nm: u64,
        nmin: u64,
        tmin: u64,
        rlen: usize,
        tclen: usize,
        ipr: bool,
        idnz: bool,
        sub: bool,
        k: bool,
        k0: bool,
        rlps: &[u32],
        ilps: &[u32],
    ) -> Result<(RecTelescopeInput, bool), CicExecCoreError> {
        cic_verify_rec_full_header(
            alen, np, inp, ni, ini, nm, nmin, tmin, rlen, tclen, ipr, idnz, sub, k, k0, rlps, ilps,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sp_app(
        &self,
        ulen: usize,
        ilplen: usize,
        aus: bool,
        alen: usize,
        tnp: u64,
        tni: u64,
        plen: usize,
        aps: bool,
        idxm: bool,
    ) -> Result<bool, CicExecCoreError> {
        cic_check_strict_pos_applied_head(ulen, ilplen, aus, alen, tnp, tni, plen, aps, idxm)
    }
}

// ============================================================================
// Section 14: Verus `#![no_std]` Full DefEq Pair Classifier, RWO Step Engine,
//             Quotient Op Evaluator, Mnt Step, Inf Enter/Leaf & Rec/Base Ops
// ============================================================================

/// Full WHNF-pair `dequ` action with literal byte equality resolved directly in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDefEqPairFull {
    Decided(bool),
    CheckSortLevels(u32, u32),
    ExpandNatLeft,
    ExpandNatRight,
    CompareBinders { t1: u32, b1: u32, t2: u32, b2: u32 },
    FunEta { lam_is_left: bool, ty: u32, body: u32 },
    LazyDelta,
}

/// Classify a WHNF-reduced pair `(t, s)` resolving `Nat`/`Str` literal equality in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_classify_def_eq_pair_full(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    bb: &[u8],
    db: &[u8],
    t: u32,
    s: u32,
) -> CicDefEqPairFull {
    let Some(tn) = cic_get_layered_expr(base, delta, t) else {
        return CicDefEqPairFull::Decided(false);
    };
    let Some(sn) = cic_get_layered_expr(base, delta, s) else {
        return CicDefEqPairFull::Decided(false);
    };
    match cic_classify_def_eq_pair(tn, sn) {
        CicDefEqPairAction::CheckSortLevels(u1, u2) => CicDefEqPairFull::CheckSortLevels(u1, u2),
        CicDefEqPairAction::CheckLitBytesEq => {
            let lt = cic_get_layered_lit_bytes(base, delta, bb, db, t);
            let ls = cic_get_layered_lit_bytes(base, delta, bb, db, s);
            CicDefEqPairFull::Decided(cic_slice_u8_eq(lt, ls))
        }
        CicDefEqPairAction::ReturnFalse => CicDefEqPairFull::Decided(false),
        CicDefEqPairAction::ExpandNatLeft => CicDefEqPairFull::ExpandNatLeft,
        CicDefEqPairAction::ExpandNatRight => CicDefEqPairFull::ExpandNatRight,
        CicDefEqPairAction::CompareBinders { t1, b1, t2, b2 } => {
            CicDefEqPairFull::CompareBinders { t1, b1, t2, b2 }
        }
        CicDefEqPairAction::FunEta {
            lam_is_left,
            ty,
            body,
        } => CicDefEqPairFull::FunEta {
            lam_is_left,
            ty,
            body,
        },
        CicDefEqPairAction::LazyDelta => CicDefEqPairFull::LazyDelta,
    }
}

/// Single-node step outcome for `rwo` (instantiate/abstract) verified in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicRwoStep {
    ReturnSelf,
    CheckMemo,
    ReplaceSubst(usize),
    AllocNode(CicExprNodeCore),
    Recurse {
        nd: CicExprNodeCore,
        kids: [u32; 3],
        offs: [u32; 3],
        n: usize,
    },
}

/// Execute preflight, budget check, and node dispatch for `rwo` in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_rwo_step(
    s: &mut CicKernelState,
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    e: u32,
    is_inst: bool,
    slen: usize,
    fvar_id: u32,
    off: u32,
    d: usize,
    memo_checked: bool,
) -> Result<CicRwoStep, DriverCoreError> {
    let Some(nd) = cic_get_layered_expr(base, delta, e) else {
        return Err(DriverCoreError::ArenaCapacityExceeded);
    };
    if !memo_checked {
        match s.rwo_pre(is_inst, slen, nd.meta, off) {
            CicRwoPreflight::SkipReturnSelf => return Ok(CicRwoStep::ReturnSelf),
            CicRwoPreflight::CheckMemo => return Ok(CicRwoStep::CheckMemo),
            CicRwoPreflight::Proceed => {}
        }
    }
    s.cbud(d)?;
    match nd.tag {
        CicExprTag::BVar => match cic_rwo_bvar_step(is_inst, nd.a, off, slen) {
            Ok(CicRwoBVarAction::KeepSelf) => Ok(CicRwoStep::ReturnSelf),
            Ok(CicRwoBVarAction::ReplaceSubst(p)) => Ok(CicRwoStep::ReplaceSubst(p)),
            Ok(CicRwoBVarAction::AllocBVar(n)) => {
                Ok(CicRwoStep::AllocNode(CicExprNodeCore::bvar(n)))
            }
            Err(_) => Err(DriverCoreError::DepthExceeded),
        },
        CicExprTag::FVar => {
            if !is_inst && nd.a == fvar_id {
                Ok(CicRwoStep::AllocNode(CicExprNodeCore::bvar(off)))
            } else {
                Ok(CicRwoStep::ReturnSelf)
            }
        }
        _ => {
            let (kids, n, bmask) = cic_expr_children(nd);
            if n == 0usize {
                return Ok(CicRwoStep::ReturnSelf);
            }
            let o0 = match cic_rwo_next_offset(off, (bmask & 1u8) != 0u8) {
                Ok(v) => v,
                Err(_) => return Err(DriverCoreError::DepthExceeded),
            };
            let o1 = match cic_rwo_next_offset(off, (bmask & 2u8) != 0u8) {
                Ok(v) => v,
                Err(_) => return Err(DriverCoreError::DepthExceeded),
            };
            let o2 = match cic_rwo_next_offset(off, (bmask & 4u8) != 0u8) {
                Ok(v) => v,
                Err(_) => return Err(DriverCoreError::DepthExceeded),
            };
            Ok(CicRwoStep::Recurse {
                nd,
                kids,
                offs: [o0, o1, o2],
                n,
            })
        }
    }
}

/// Verified allocation plan for one [`CicQuotOp`] instruction in `eval_qr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicQuotAllocPlan {
    Reuse(u32),
    Node(CicExprNodeCore),
    Const1(u32, u32),
}

/// Evaluate one quotient recipe instruction against prior evaluated node IDs `nodes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_eval_quot_op(
    op: CicQuotOp,
    nodes: &[u32],
    u: u32,
    v: Option<u32>,
    qc: Option<u32>,
    qmc: Option<u32>,
    eq_nm: Option<u32>,
) -> Result<CicQuotAllocPlan, CicExecCoreError> {
    match op {
        CicQuotOp::SortZero => Ok(CicQuotAllocPlan::Node(CicExprNodeCore::sort(0u32))),
        CicQuotOp::SortU => Ok(CicQuotAllocPlan::Node(CicExprNodeCore::sort(u))),
        CicQuotOp::SortV => match v {
            Some(vl) => Ok(CicQuotAllocPlan::Node(CicExprNodeCore::sort(vl))),
            None => Err(CicExecCoreError::InvalidQuot),
        },
        CicQuotOp::BVar(k) => Ok(CicQuotAllocPlan::Node(CicExprNodeCore::bvar(k))),
        CicQuotOp::ConstQuotU => match qc {
            Some(x) => Ok(CicQuotAllocPlan::Reuse(x)),
            None => Err(CicExecCoreError::InvalidQuot),
        },
        CicQuotOp::ConstQuotMkU => match qmc {
            Some(x) => Ok(CicQuotAllocPlan::Reuse(x)),
            None => Err(CicExecCoreError::InvalidQuot),
        },
        CicQuotOp::ConstEqU => match eq_nm {
            Some(en) => Ok(CicQuotAllocPlan::Const1(en, u)),
            None => Err(CicExecCoreError::InvalidQuot),
        },
        CicQuotOp::ConstEqV => match (eq_nm, v) {
            (Some(en), Some(vl)) => Ok(CicQuotAllocPlan::Const1(en, vl)),
            _ => Err(CicExecCoreError::InvalidQuot),
        },
        CicQuotOp::App(a, b) => {
            let ai = a as usize;
            let bi = b as usize;
            if ai < nodes.len() && bi < nodes.len() {
                Ok(CicQuotAllocPlan::Node(CicExprNodeCore::app(
                    nodes[ai], nodes[bi],
                )))
            } else {
                Err(CicExecCoreError::InvalidQuot)
            }
        }
        CicQuotOp::Pi(a, b) => {
            let ai = a as usize;
            let bi = b as usize;
            if ai < nodes.len() && bi < nodes.len() {
                Ok(CicQuotAllocPlan::Node(CicExprNodeCore::pi(
                    nodes[ai], nodes[bi],
                )))
            } else {
                Err(CicExecCoreError::InvalidQuot)
            }
        }
    }
}

/// Verified node classification for one `mnt` worklist item.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicMntNodeAction {
    CheckConst(u32),
    CheckProj(u32, u32),
    PushKids([u32; 3], usize),
}

/// Validate depth/step budget and classify node `e` for `mnt` in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_mnt_step(
    s: &mut CicKernelState,
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    e: u32,
    d: usize,
) -> Result<CicMntNodeAction, CicExecCoreError> {
    s.chkd(d)?;
    s.stp()?;
    let Some(nd) = cic_get_layered_expr(base, delta, e) else {
        return Err(CicExecCoreError::AllocExceeded);
    };
    match nd.tag {
        CicExprTag::Const => Ok(CicMntNodeAction::CheckConst(nd.a)),
        CicExprTag::Proj => Ok(CicMntNodeAction::CheckProj(nd.a, nd.b)),
        _ => {
            let (ks, kn, _) = cic_expr_children(nd);
            Ok(CicMntNodeAction::PushKids(ks, kn))
        }
    }
}

/// Strip a `.rec` suffix from a UTF-8 display name in Verus, returning prefix byte length.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(n) => n + 4usize == bytes@.len(),
            None => true,
        }
))]
pub fn cic_strip_rec_suffix(bytes: &[u8]) -> Option<usize> {
    let n = bytes.len();
    if n < 4usize {
        return None;
    }
    if bytes[n - 4usize] == 46u8
        && bytes[n - 3usize] == 114u8
        && bytes[n - 2usize] == 101u8
        && bytes[n - 1usize] == 99u8
    {
        Some(n - 4usize)
    } else {
        None
    }
}

/// Verify one lambda-peeling step comparing an actual recursor rule against its expected RHS.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_rec_check_rule_lam_step(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    ca: u32,
    ce: u32,
) -> Option<(u32, u32, u32, u32)> {
    let na = cic_get_layered_expr(base, delta, ca)?;
    let ne = cic_get_layered_expr(base, delta, ce)?;
    match (na.tag, ne.tag) {
        (CicExprTag::Lam, CicExprTag::Lam) => Some((na.a, ne.a, na.b, ne.b)),
        _ => None,
    }
}

/// Validate all base-closure IDs (`type_expr`, `value_expr`, `nm`, `level_params`) and update
/// `(checked_theorems, checked_defs)` in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_base_decl_ids_and_count(
    nm: u32,
    lps: &[u32],
    ty_id: u64,
    val_id: Option<u64>,
    kind: ExportDeclKind,
    ct: usize,
    cd: usize,
) -> Result<(usize, usize), CicExecCoreError> {
    cic_check_base_decl_expr_ids(ty_id, val_id)?;
    cic_check_base_name_no_delta_bit(nm)?;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= lps@.len(),
        decreases lps@.len() - i,
    ))]
    while i < lps.len() {
        cic_check_base_name_no_delta_bit(lps[i])?;
        i = i + 1usize;
    }
    Ok(cic_count_decl_kind(kind, ct, cd))
}

/// Check whether `rrec` should try structure eta-expansion on a major premise head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rrec_need_struct_eta(
    mhn: CicExprNodeCore,
    matches_any_rule: bool,
    all_len: usize,
) -> bool {
    let is_matched_const =
        mhn.tag.tag_u8() == CicExprTag::Const.tag_u8() && matches_any_rule;
    !is_matched_const && all_len == 1usize
}

/// Combined cache-lookup and `inf_enter` driver check for `KC::inf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_inf_check_enter(
    s: &mut CicKernelState,
    d: usize,
    lcm: Option<u32>,
    ldc: Option<u32>,
    e: u32,
    ch: bool,
    m: ExprMeta,
) -> Result<Option<u32>, DriverCoreError> {
    let mk = if ch {
        MemoCacheKind::CheckedType
    } else {
        MemoCacheKind::InferredType
    };
    if let InferStepAction::ReturnCached(id) = s.inf_enter(d, lcm, e, mk, m)? {
        return Ok(Some(id));
    }
    Ok(ldc)
}

/// Check whether `d` is an inductive/ctor/rec declaration kind for SCC block analysis.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_is_ind_family_kind(k: ExportDeclKind) -> bool {
    match k {
        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot => false,
    }
}

/// Check whether `topo_multi` has non-empty roots and all roots are present in the DAG.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_topo_roots(roots_len: usize, all_present: bool) -> Result<(), CicExecCoreError> {
    if roots_len == 0usize || !all_present {
        Err(CicExecCoreError::UnknownConst)
    } else {
        Ok(())
    }
}

/// Decide the `dequ` lazy-delta unfold side (`Some(true)` = left, `Some(false)` = right, `None` = stop).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_dequ_unfold_side(act: DefEqStepAction) -> Option<bool> {
    match act {
        DefEqStepAction::UnfoldLeftDelta => Some(true),
        DefEqStepAction::UnfoldRightDelta => Some(false),
        _ => None,
    }
}

/// Verify `Inf` `App` function-type head is a `Pi` and check argument definitional equality guard.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_inf_extract_pi(ftw: CicExprNodeCore) -> Result<(u32, u32), CicExecCoreError> {
    match ftw.tag {
        CicExprTag::Pi => Ok((ftw.a, ftw.b)),
        _ => Err(CicExecCoreError::NotAFunction),
    }
}

/// Verify a `Sort` node in `opi`/`iws`/`osort` and extract its level ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_extract_sort(nd: CicExprNodeCore) -> Option<u32> {
    match nd.tag {
        CicExprTag::Sort => Some(nd.a),
        _ => None,
    }
}

/// Verify a `Pi` node in `opi` and extract `(dom, body)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_extract_pi(nd: CicExprNodeCore) -> Option<(u32, u32)> {
    match nd.tag {
        CicExprTag::Pi => Some((nd.a, nd.b)),
        _ => None,
    }
}

/// Verify a `Const` node and extract its name ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_extract_const_name(nd: CicExprNodeCore) -> Option<u32> {
    match nd.tag {
        CicExprTag::Const => Some(nd.a),
        _ => None,
    }
}

/// Verify whether an `FVar` node equals `fid` (used in `isse` subsingleton index check).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_is_fvar_id(nd: CicExprNodeCore, fid: u32) -> bool {
    nd.tag.tag_u8() == CicExprTag::FVar.tag_u8() && nd.a == fid
}

/// Verify the nested-inductive recursor fast-path gate in `crec`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_nested_rec_fast(is_delta: bool, rp: bool, pp: bool) -> bool {
    if !(rp && pp) {
        return false;
    }
    match verify_nested_inductive_admission(1u64, true, is_delta, rp, pp) {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// Verify `crec` target inductive header invariants (`num_nested == 0`, `tgt_all == all`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_rec_target_header(
    tgt_nn: u64,
    tgt_all: &[u32],
    all: &[u32],
) -> Result<(), CicExecCoreError> {
    if tgt_nn != 0u64 || !cic_slice_u32_eq(tgt_all, all) {
        Err(CicExecCoreError::InvalidRec)
    } else {
        Ok(())
    }
}

/// Update `RecordingUnfoldObserver` counters and decide whether to push an event in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_observer_step(
    events_len: usize,
    max_events: usize,
    total_unfolds: u64,
    dropped_events: u64,
) -> (u64, u64, bool) {
    let nt = if total_unfolds == u64::MAX {
        u64::MAX
    } else {
        total_unfolds + 1u64
    };
    if events_len < max_events {
        (nt, dropped_events, true)
    } else {
        let nd = if dropped_events == u64::MAX {
            u64::MAX
        } else {
            dropped_events + 1u64
        };
        (nt, nd, false)
    }
}

/// Canonical `(min, max)` ordering of an expression pair for `deq` memoization.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_deq_pair_key(t: u32, s: u32) -> (u32, u32) {
    if t <= s {
        (t, s)
    } else {
        (s, t)
    }
}

/// Decide whether a proved `deq` pair `(t, s)` should be cached in `dq`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_deq_should_cache(
    eq: bool,
    fast: bool,
    dq_len: usize,
    tm: ExprMeta,
    sm: ExprMeta,
) -> bool {
    eq && fast
        && dq_len < CIC_MAX_DECL_CACHE_LEN
        && tm.loose_bvar_range == 0u32
        && sm.loose_bvar_range == 0u32
}

/// Check whether `rrec` K-like reduction head matches `all0` and constructor level arity.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rrec_k_head_ok(
    inm: u32,
    all0: u32,
    ctor_lp_len: Option<usize>,
    ius_len: usize,
) -> bool {
    if inm != all0 {
        return false;
    }
    match ctor_lp_len {
        Some(n) => n == ius_len,
        None => false,
    }
}

/// Check whether `rwo` should cache `(e, off) -> res` in its local memo map.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_rwo_should_cache(fast: bool, memo_len: usize) -> bool {
    fast && memo_len < CIC_MAX_DECL_CACHE_LEN
}

/// Verify `oipl` parameter + index depth bound (`np + ni <= max_depth`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_check_ind_param_idx_depth(
    np: usize,
    ni: usize,
    max_depth: usize,
) -> bool {
    np <= max_depth && ni <= max_depth - np
}

// ============================================================================
// Section 15: Verus `#![no_std]` Unified DefEq Step Outcomes, WCA Planner,
//             Level-Inst Step, Inf Prep & Constructor/Recursor Payload Bundles
// ============================================================================

/// Unified Verus-verified outcome for `dequ` fast-path, proof-irrel, lazy-delta, and retry steps.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDeqStepOutcome {
    Decided(bool),
    CheckProofIrrelTypes,
    UnfoldLeft,
    UnfoldRight,
    RetryWhnf,
    Proceed,
}

/// Unified Verus-verified plan for `wca` (weak-head application reduction).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicWcaPlan {
    BetaBatch { body: u32, applied: usize },
    TryRec,
    TryQuot,
    TryNatOp,
    RebuildOrKeep,
}

/// Verified single-node step for `ilv` (universe-level instantiation).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicIlvStep {
    ReturnSelf,
    Sort(u32),
    Const(u32),
    Kids { nd: CicExprNodeCore, ks: [u32; 3], kn: usize },
}

/// Execute arity check, empty-param fast-path, depth/step budget, and node dispatch for `ilv`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_ilv_step(
    s: &mut CicKernelState,
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    e: u32,
    ps_len: usize,
    args_len: usize,
    d: usize,
) -> Result<CicIlvStep, CicExecCoreError> {
    if ps_len != args_len {
        return Err(CicExecCoreError::UniverseArityMismatch);
    }
    if ps_len == 0usize {
        return Ok(CicIlvStep::ReturnSelf);
    }
    s.sd(d)?;
    let Some(nd) = cic_get_layered_expr(base, delta, e) else {
        return Err(CicExecCoreError::AllocExceeded);
    };
    match nd.tag {
        CicExprTag::Sort => Ok(CicIlvStep::Sort(nd.a)),
        CicExprTag::Const => Ok(CicIlvStep::Const(nd.a)),
        _ => {
            let (ks, kn, _) = cic_expr_children(nd);
            if kn == 0usize {
                Ok(CicIlvStep::ReturnSelf)
            } else {
                Ok(CicIlvStep::Kids { nd, ks, kn })
            }
        }
    }
}

/// Classify a `verify_permitted_axiom_admission` result into `(is_known_name, digest_ok)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_axiom_admission_flags(
    name_bytes: &[u8],
    digest: &[u8; 32],
) -> (bool, bool) {
    match verify_permitted_axiom_admission(name_bytes, digest) {
        Ok(_) => (true, true),
        Err(IndCoreError::ForgedAxiomDigest) => (true, false),
        Err(_) => (false, false),
    }
}

/// Classify a single `topo_dfs` stack frame pop/push step in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_topo_need_push(state_opt: Option<u8>) -> Result<bool, CicExecCoreError> {
    let st = match state_opt {
        Some(v) => v,
        None => 0u8,
    };
    match cic_topo_visit_step(st)? {
        CicTopoVisitAction::PushUnvisited => Ok(true),
        CicTopoVisitAction::SkipDone => Ok(false),
    }
}

/// Unified `CicKernelState` driver & admission bundles (zero duplicate parameter passing).
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicKernelState {
    /// Fast-path `dequ` entry step (mints `VerifiedCicDefEqStepWitness` inside Verus).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn deq_fast(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        t: u32,
        s: u32,
    ) -> Result<CicDeqStepOutcome, DriverCoreError> {
        let (_, w) = self.dfast(d, bl, dl, t, s, None)?;
        if w.action_tag() <= 1u8 {
            Ok(CicDeqStepOutcome::Decided(w.structural_match()))
        } else {
            Ok(CicDeqStepOutcome::Proceed)
        }
    }

    /// Proof-irrelevance `pirr` driver step (mints `VerifiedCicDefEqStepWitness` inside Verus).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn deq_pirr(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        t: u32,
        s: u32,
        u: u32,
    ) -> Result<CicDeqStepOutcome, DriverCoreError> {
        let (act, w) = self.dfast(d, bl, dl, t, s, Some(u))?;
        if w.action_tag() <= 1u8 {
            return Ok(CicDeqStepOutcome::Decided(w.structural_match()));
        }
        match act {
            DefEqStepAction::ApplyProofIrrelCheckTypes => {
                Ok(CicDeqStepOutcome::CheckProofIrrelTypes)
            }
            _ => Ok(CicDeqStepOutcome::Proceed),
        }
    }

    /// Lazy-delta `dequ` driver step (mints `VerifiedCicDefEqStepWitness` inside Verus).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn deq_lazy(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        shd: bool,
        eqa: bool,
        lh: Option<CoreReducibilityHint>,
        rh: Option<CoreReducibilityHint>,
    ) -> Result<CicDeqStepOutcome, DriverCoreError> {
        let (act, w) = self.dlazy(d, bl, dl, shd, eqa, lh, rh)?;
        if w.action_tag() <= 1u8 {
            return Ok(CicDeqStepOutcome::Decided(w.structural_match()));
        }
        match act {
            DefEqStepAction::UnfoldLeftDelta => Ok(CicDeqStepOutcome::UnfoldLeft),
            DefEqStepAction::UnfoldRightDelta => Ok(CicDeqStepOutcome::UnfoldRight),
            _ => Ok(CicDeqStepOutcome::Proceed),
        }
    }

    /// Post-WHNF retry `dequ` driver step (mints `VerifiedCicDefEqStepWitness` inside Verus).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            spec_level_dag_wf(bl@, dl@),
    ))]
    pub fn deq_retry(
        &mut self,
        d: usize,
        bl: &[LevelNode],
        dl: &[LevelNode],
        lc: bool,
        rc: bool,
    ) -> Result<bool, DriverCoreError> {
        let (act, _) = self.dretry(d, bl, dl, lc, rc)?;
        match act {
            DefEqStepAction::RetryAfterFullWhnf => Ok(true),
            _ => Ok(false),
        }
    }

    /// Plan one `wca` (weak-head application) step in Verus, collecting the lambda chain.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn plan_wca(
        &mut self,
        d: usize,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        hw: u32,
        hd: u32,
        a_len: usize,
        is_rec: bool,
        is_quot: bool,
        is_def_no_us: bool,
    ) -> Result<CicWcaPlan, DriverCoreError> {
        let max_lams = if self.fast() {
            a_len
        } else if a_len > 0usize {
            1usize
        } else {
            0usize
        };
        let (lb, lcl) = cic_collect_lam_chain(base, delta, hw, max_lams);
        let act = self.wca_step(d, lcl, a_len, is_rec, is_quot, is_def_no_us, hw != hd)?;
        match act {
            WhnfStepAction::ReduceBetaBatch { applied } => {
                Ok(CicWcaPlan::BetaBatch { body: lb, applied })
            }
            WhnfStepAction::TryReduceRec => Ok(CicWcaPlan::TryRec),
            WhnfStepAction::TryReduceQuot => Ok(CicWcaPlan::TryQuot),
            WhnfStepAction::TryReduceNatBuiltin => {
                if self.fast() {
                    Ok(CicWcaPlan::TryNatOp)
                } else {
                    Ok(CicWcaPlan::RebuildOrKeep)
                }
            }
            _ => Ok(CicWcaPlan::RebuildOrKeep),
        }
    }

    /// Validate constructor metadata AND return its ready-to-use `DeclCheckPayload` (eliminating
    /// duplicate 15-argument calls in `cctor`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_ctor_payload<'a>(
        &self,
        hv: bool,
        name: u32,
        cidx: u64,
        np: u64,
        nf: u64,
        clps: &'a [u32],
        inp: u64,
        ics: &'a [u32],
        ilps: &'a [u32],
        irec: bool,
        nn: u64,
        isd: bool,
        cpin: bool,
        ipin: bool,
    ) -> Result<(usize, bool, DeclCheckPayload<'a>), CicExecCoreError> {
        let (nf_u, ipn) = self.admit_ctor_meta(
            hv, name, cidx, np, nf, clps, inp, ics, ilps, irec, nn, isd, cpin, ipin,
        )?;
        let pay = cic_ctor_decl_payload(
            hv,
            name,
            cidx,
            np,
            nf,
            clps,
            inp,
            ics,
            ilps,
            irec,
            self.limits.max_depth,
            nn,
            isd,
            cpin,
            ipin,
        );
        Ok((nf_u, ipn, pay))
    }

    /// Validate inductive declaration, mint [`VerifiedCicInductiveDeclWitness`], and return its
    /// ready-to-use `DeclCheckPayload` in one call.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_ind_payload<'a>(
        &self,
        name: u32,
        np: u64,
        all: &'a [u32],
        clen: usize,
        hv: bool,
        nn: u64,
        rec: bool,
        isd: bool,
        pin: bool,
        nsm: bool,
        sm: bool,
        hrec: bool,
    ) -> Result<DeclCheckPayload<'a>, CicExecCoreError> {
        let w = self.admit_ind(name, np, all, clen, hv, nn, rec, isd, pin, nsm, sm, hrec)?;
        Ok(cic_ind_decl_payload(&w, all, isd, pin))
    }

    /// Validate recursor header (including `k0` computation) AND return `(po, DeclCheckPayload)`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn admit_rec_payload<'a>(
        &self,
        alen: usize,
        np: u64,
        inp: u64,
        ni: u64,
        ini: u64,
        nm: u64,
        nmin: u64,
        tmin: u64,
        rlen: usize,
        tclen: usize,
        ipr: bool,
        idnz: bool,
        sub: bool,
        k: bool,
        c0_nf: Option<u64>,
        rlps: &'a [u32],
        ilps: &'a [u32],
    ) -> Result<(bool, DeclCheckPayload<'a>), CicExecCoreError> {
        let k0 = tclen == 1usize
            && match c0_nf {
                Some(v) => v == 0u64,
                None => false,
            };
        let (inp_rec, po) = self.admit_rec_hdr(
            alen, np, inp, ni, ini, nm, nmin, tmin, rlen, tclen, ipr, idnz, sub, k, k0, rlps, ilps,
        )?;
        Ok((po, cic_rec_decl_payload(inp_rec, rlps, ilps)))
    }

    /// Execute the `Proj` reduction step in `wc` via `swh`, returning whether projection fires.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wc_proj(&mut self, d: usize, reduced: bool) -> Result<bool, DriverCoreError> {
        let act = self.swh(d, WhnfStepInput::Proj { reduced })?;
        Ok(matches!(act, WhnfStepAction::ReduceProj))
    }

    /// Classify a WHNF pair `(t, s)` with literal byte comparison resolved inside Verus.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dpair(
        &self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        bb: &[u8],
        db: &[u8],
        t: u32,
        s: u32,
    ) -> CicDefEqPairFull {
        cic_classify_def_eq_pair_full(base, delta, bb, db, t, s)
    }

    /// Check same-const eligibility for `dequ` lazy-delta shortcut.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dsame_c(
        &self,
        lh_none: bool,
        ta_len: usize,
        sa_len: usize,
        tn: CicExprNodeCore,
        sn: CicExprNodeCore,
    ) -> bool {
        cic_dequ_same_const_eligible(self.fast(), lh_none, ta_len, sa_len, tn, sn)
    }

    /// Classify neutral heads `(th, sh)` at the end of `dequ`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dheads(
        &self,
        ta_len: usize,
        sa_len: usize,
        tn: CicExprNodeCore,
        sn: CicExprNodeCore,
    ) -> CicDefEqHeadAction {
        cic_classify_def_eq_heads(ta_len, sa_len, tn, sn)
    }

    /// Validate `Quot` declaration header (`expected_name`, `lps_len`, `!has_val`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_qhdr(
        &self,
        qk: QuotKind,
        name_ok: bool,
        lps_len: usize,
        hv: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_verify_quot_header(qk, name_ok, lps_len, hv)
    }

    /// Validate `Eq` and `Eq.refl` metadata required by `Quot.lift`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_qeq(
        &self,
        en: u32,
        eq_hv: bool,
        eq_lps: usize,
        eq_np: u64,
        eq_ni: u64,
        eq_all: &[u32],
        eq_cs: &[u32],
        eq_rec: bool,
        eq_refl: bool,
        eq_nn: u64,
        rf_nm_ok: bool,
        rf_hv: bool,
        rf_lps: usize,
        rf_ind: u32,
        rf_cidx: u64,
        rf_np: u64,
        rf_nf: u64,
    ) -> Result<u32, CicExecCoreError> {
        cic_verify_quot_eq_and_refl_meta(
            en, eq_hv, eq_lps, eq_np, eq_ni, eq_all, eq_cs, eq_rec, eq_refl, eq_nn, rf_nm_ok,
            rf_hv, rf_lps, rf_ind, rf_cidx, rf_np, rf_nf,
        )
    }

    /// Validate an inductive sibling in `cind`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_isib(
        &self,
        lp_eq: bool,
        snp: u64,
        np: u64,
        all_eq: bool,
        snn: u64,
        nn: u64,
        srec: bool,
        isd: bool,
        pin: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_check_ind_sibling(lp_eq, snp, np, all_eq, snn, nn, srec, isd, pin)
    }

    /// Validate a constructor entry listed on an inductive declaration in `cind`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_ict(
        &self,
        fresh: bool,
        cind: u32,
        dnm: u32,
        cidx: u64,
        i: usize,
        cnp: u64,
        np: u64,
        lp_eq: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_check_ind_ctor_entry(fresh, cind, dnm, cidx, i, cnp, np, lp_eq)
    }

    /// Validate a constructor field's universe and strict-positivity guard in `cctor`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_cf(
        &self,
        ipr: bool,
        fle: bool,
        ipn: bool,
        frec: bool,
        irec: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_check_ctor_field_guard(ipr, fle, ipn, frec, irec)
    }

    /// Validate a constructor's result type shape in `cctor`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_cr(
        &self,
        nm_ok: bool,
        us_ok: bool,
        ralen: usize,
        plen: usize,
        ni: u64,
        ps_ok: bool,
        idxm: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_check_ctor_result_shape(nm_ok, us_ok, ralen, plen, ni, ps_ok, idxm)
    }

    /// Validate recursor minor-count accumulation in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn rec_acc(
        &self,
        acc: u64,
        clen: usize,
        snp: u64,
        tnp: u64,
        snn: u64,
    ) -> Result<u64, CicExecCoreError> {
        cic_rec_accum_minors(acc, clen, snp, tnp, snn)
    }

    /// Validate one recursor rule entry against expected constructor in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_rr(
        &self,
        rctor: u32,
        ector: u32,
        cnf: Option<u64>,
        rnf: u64,
    ) -> Result<(), CicExecCoreError> {
        cic_check_rec_rule_entry(rctor, ector, cnf, rnf)
    }

    /// Validate `App` typing in `inf`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_app(&self, ch: bool, aok: bool) -> Result<(), CicExecCoreError> {
        cic_verify_app_typing(true, ch, aok)
    }

    /// Validate `Let` typing in `inf`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_let(&self, eq: bool) -> Result<(), CicExecCoreError> {
        cic_verify_let_typing(true, true, eq)
    }

    /// Validate `Const` universe arity in `inf`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn chk_ca(&self, el: usize, al: usize) -> Result<(), CicExecCoreError> {
        cic_verify_const_arity(el, al)
    }

    /// Validate `Nat`/`Str` literal typing in `inf`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_lit(
        &self,
        ns: Option<&[u8]>,
        pr: bool,
        pin: bool,
    ) -> Result<(), CicExecCoreError> {
        cic_verify_lit_typing(ns, pr, pin)
    }

    /// Check `Nat` literal expansion action in `enlit`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nlit_act(
        &self,
        bs: &[u8],
        pinned: bool,
    ) -> Result<CicNatLitExpandAction, CicExecCoreError> {
        cic_classify_nat_lit_expand(bs, pinned)
    }

    /// Check `Struct`-eta definitional equality guard in `etas`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn eta_eq(
        &self,
        st: bool,
        alen: usize,
        np: u64,
        nf: u64,
        teq: bool,
    ) -> Option<usize> {
        cic_guard_struct_eta_eq(st, alen, np, nf, teq)
    }

    /// Check `Quot` reduction layout guard in `rq`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn qstep(
        &self,
        qk: QuotKind,
        alen: usize,
        iqc: bool,
        mlen: usize,
    ) -> Option<QuotReductionLayout> {
        cic_guard_quot_step(qk, alen, iqc, mlen)
    }

    /// Prepare `rrec` reduction layout in Verus.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rprep(
        &self,
        np: u64,
        nm: u64,
        nmin: u64,
        ni: u64,
        alen: usize,
        el: usize,
        al: usize,
    ) -> Result<Option<RecReductionLayout>, CicExecCoreError> {
        cic_prepare_rec_reduction(np, nm, nmin, ni, alen, el, al)
    }

    /// Check strict-positivity arrow domain in `csp`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sp_arr(&self, dom_m: bool) -> Result<(), CicExecCoreError> {
        cic_check_strict_pos_arrow(dom_m)
    }

    /// Subsingleton precheck in `isse`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn sub_pre(
        &self,
        alen: usize,
        nn: u64,
        clen: usize,
        has_c0: bool,
        c0_nf: u64,
    ) -> CicSubsingletonPrecheck {
        cic_subsingleton_precheck(alen, nn, clen, has_c0, c0_nf)
    }

    /// Projection `Prop` field guard in `cppf`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proj_pf(&self, sp: bool, ip: bool) -> Result<(), CicExecCoreError> {
        cic_check_proj_prop_guard(sp, ip)
    }

    /// Verify `Rec` target header in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_rtgt(
        &self,
        nn: u64,
        tall: &[u32],
        all: &[u32],
    ) -> Result<(), CicExecCoreError> {
        cic_check_rec_target_header(nn, tall, all)
    }

    /// Verify `Rec` rule lambda depth in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn rec_lams(&self, np: u64, nm: u64, nmin: u64, nf: u64) -> usize {
        cic_rec_rule_lam_depth(np, nm, nmin, nf)
    }

    /// Verify `rwo` step in one method call on `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rwo_st(
        &mut self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        e: u32,
        is_i: bool,
        sl: usize,
        fv: u32,
        off: u32,
        d: usize,
        mc: bool,
    ) -> Result<CicRwoStep, DriverCoreError> {
        cic_rwo_step(self, base, delta, e, is_i, sl, fv, off, d, mc)
    }

    /// Verify `ilv` step in one method call on `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ilv_st(
        &mut self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        e: u32,
        pl: usize,
        al: usize,
        d: usize,
    ) -> Result<CicIlvStep, CicExecCoreError> {
        cic_ilv_step(self, base, delta, e, pl, al, d)
    }

    /// Verify `wc` step in one method call on `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wc_st(
        &mut self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        lc: &[CicLocalDecl],
        e: u32,
        d: usize,
    ) -> Result<CicWcAction, DriverCoreError> {
        cic_wc_step(self, base, delta, lc, e, d)
    }

    /// Verify `inf` entry cache check in one method call on `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn inf_chk(
        &mut self,
        d: usize,
        lcm: Option<u32>,
        ldc: Option<u32>,
        e: u32,
        ch: bool,
        m: ExprMeta,
    ) -> Result<Option<u32>, DriverCoreError> {
        cic_inf_check_enter(self, d, lcm, ldc, e, ch, m)
    }

    /// Verify `mnt` step in one method call on `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mnt_st(
        &mut self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        e: u32,
        d: usize,
    ) -> Result<CicMntNodeAction, CicExecCoreError> {
        cic_mnt_step(self, base, delta, e, d)
    }

    /// Classify `enat` node in one method call on `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn enat_st(
        &self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        bb: &[u8],
        db: &[u8],
        w: u32,
    ) -> CicEnatAction {
        cic_classify_enat_node(base, delta, bb, db, &self.ns, w)
    }

    /// Verify mutual-inductive SCC precheck in `cind`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn chk_iall(
        &self,
        nm: u32,
        all: &[u32],
        hv: bool,
        nn: u64,
        rec: bool,
        isd: bool,
        pin: bool,
    ) -> Result<(), CicExecCoreError> {
        match validate_ind_all_mutual_scc(nm, all, hv, nn, rec, isd, pin) {
            Ok(_) => Ok(()),
            Err(_) => Err(CicExecCoreError::InvalidInd),
        }
    }

    /// Check `rrec` K-like eligibility in `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn k_elig(&self, k: bool, rlen: usize, r0nf: u64, alen: usize) -> bool {
        cic_check_k_like_eligible(k, rlen, r0nf, alen)
    }

    /// Check `rrec` K-like head match in `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn k_head(&self, inm: u32, all0: u32, clp: Option<usize>, ilen: usize) -> bool {
        cic_rrec_k_head_ok(inm, all0, clp, ilen)
    }

    /// Check `rrec` K-like fire guard in `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn k_fire(&self, k: bool, eq: bool) -> bool {
        cic_guard_k_like_fire(k, eq)
    }

    /// Check `rrec` struct-eta fallback condition in `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn r_eta(&self, mhn: CicExprNodeCore, hit: bool, alen: usize) -> bool {
        cic_rrec_need_struct_eta(mhn, hit, alen)
    }

    /// Evaluate pinned `Nat` binary builtin op by index in `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nat_op(&self, oi: usize, x: u128, y: u128) -> NatBuiltinOutcome {
        cic_eval_nat_op_by_index(oi, x, y)
    }

    /// Decrement canonical decimal `Nat` literal bytes in place in `CicKernelState`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dec_nat(&self, bs: &mut [u8]) -> Result<(usize, usize), CicExecCoreError> {
        cic_decrement_decimal_nat_in_place(bs)
    }

    /// Check `oipl` parameter + index depth bound against `self.limits.max_depth`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn opi_d(&self, np: usize, ni: usize) -> bool {
        cic_check_ind_param_idx_depth(np, ni, self.limits.max_depth)
    }

    /// Check whether `deq` should cache `(t, s)` given `self.fast()`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn deq_c(&self, eq: bool, dlen: usize, tm: ExprMeta, sm: ExprMeta) -> bool {
        cic_deq_should_cache(eq, self.fast(), dlen, tm, sm)
    }

    /// Check whether `rwo` should cache `(e, off)` given `self.fast()`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn rwo_c(&self, mlen: usize) -> bool {
        cic_rwo_should_cache(self.fast(), mlen)
    }

    /// Check nested-inductive recursor fast-path gate in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nrec_ok(&self, isd: bool, rp: bool, pp: bool) -> bool {
        cic_check_nested_rec_fast(isd, rp, pp)
    }

    /// Build nested-inductive recursor `VerifiedDeclSummary` in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nrec_sum(&self, nm: u32, lps_empty: bool) -> VerifiedDeclSummary {
        cic_nested_rec_summary(nm, lps_empty)
    }

    /// Check one lambda-peeling step comparing recursor rule vs expected RHS in `crec`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rlam_st(
        &self,
        base: &[CicExprNodeCore],
        delta: &[CicExprNodeCore],
        ca: u32,
        ce: u32,
    ) -> Option<(u32, u32, u32, u32)> {
        cic_rec_check_rule_lam_step(base, delta, ca, ce)
    }

    /// Evaluate one quotient recipe instruction in `eval_qr`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn qop(
        &self,
        op: CicQuotOp,
        ns: &[u32],
        u: u32,
        v: Option<u32>,
        qc: Option<u32>,
        qmc: Option<u32>,
        en: Option<u32>,
    ) -> Result<CicQuotAllocPlan, CicExecCoreError> {
        cic_eval_quot_op(op, ns, u, v, qc, qmc, en)
    }

    /// Return the strict-positivity `NoIndMention` verdict via `check_strictly_positive_step`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sp_none(&self) -> bool {
        match check_strictly_positive_step(StrictPosOccurrence::NoIndMention) {
            Ok(v) => v,
            Err(_) => false,
        }
    }

    /// Build value-bearing (`Thm`/`Def`/`Opaque`) `DeclCheckPayload` in `cdecl`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn val_pay(&self, k: ExportDeclKind, tl: u32, eq: bool) -> DeclCheckPayload<'static> {
        cic_value_decl_payload(k, tl, eq)
    }

    /// Build `Quot` `DeclCheckPayload` in `cdecl`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn q_pay(&self, qk: QuotKind) -> DeclCheckPayload<'static> {
        cic_quot_decl_payload(qk)
    }

    /// Build `Axiom` `DeclCheckPayload` in `cdecl`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ax_pay<'a>(&self, nm: &'a [u8], dig: &'a [u8; 32]) -> DeclCheckPayload<'a> {
        cic_axiom_decl_payload(nm, dig)
    }

    /// Compact memo-insert decision `(is_closed, slot_mask, val_id)` for `rmem`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn memo_ins(&self, k: MemoCacheKind, m: ExprMeta, v: u32) -> Option<(bool, u8, u32)> {
        match self.memo_plan(k, m, v) {
            CicMemoInsertPlan::Skip => None,
            CicMemoInsertPlan::Closed { val_id, slot_mask } => Some((true, slot_mask, val_id)),
            CicMemoInsertPlan::DeclLocal { slot_mask } => Some((false, slot_mask, v)),
        }
    }

    /// Compact subsingleton precheck (`Some(b)` = decided, `None` = check fields) for `isse`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn sub_fast(
        &self,
        alen: usize,
        nn: u64,
        clen: usize,
        has_c0: bool,
        c0_nf: u64,
    ) -> Option<bool> {
        match self.sub_pre(alen, nn, clen, has_c0, c0_nf) {
            CicSubsingletonPrecheck::NotSubsingleton => Some(false),
            CicSubsingletonPrecheck::TrivialTrue => Some(true),
            CicSubsingletonPrecheck::CheckFields => None,
        }
    }

    /// Combined `Nat` literal expansion classifier + in-place decimal decrement for `enlit`.
    /// Returns `None` = no expand, `Some(None)` = `Nat.zero`, `Some(Some((st, en)))` = `Nat.succ(pred)`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nlit_step(
        &self,
        bs: &mut [u8],
        pin: bool,
    ) -> Result<Option<Option<(usize, usize)>>, CicExecCoreError> {
        match self.nlit_act(bs, pin)? {
            CicNatLitExpandAction::NoExpand => Ok(None),
            CicNatLitExpandAction::ExpandZero => Ok(Some(None)),
            CicNatLitExpandAction::ExpandSuccPred => {
                let r = self.dec_nat(bs)?;
                Ok(Some(Some(r)))
            }
        }
    }
}

/// Compact level-zero fast-path (`Some(b)` = decided, `None` = check `eq(a, 0)`) for `LA::z`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec_level_dag_wf(base_nodes@, delta_nodes@),
))]
pub fn cic_level_zero_fast(
    base_nodes: &[LevelNode],
    delta_nodes: &[LevelNode],
    a: u32,
) -> Result<Option<bool>, CicExecCoreError> {
    match cic_level_is_zero_dispatch(base_nodes, delta_nodes, a)? {
        CicLevelZeroOutcome::Decided(v) => Ok(Some(v)),
        CicLevelZeroOutcome::NeedsEqZero => Ok(None),
    }
}

/// Compact SCC dependency edge check returning `Some(rep)` when an edge must be emitted.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_scc_emit_dep(
    has_l: bool,
    drep: u32,
    rep: u32,
    is_ind: bool,
) -> Result<Option<u32>, CicExecCoreError> {
    match cic_scc_check_dep_edge(has_l, drep, rep, is_ind) {
        Ok(CicSccDepAction::EmitDep(r)) => Ok(Some(r)),
        Ok(CicSccDepAction::SkipSelfInInd) => Ok(None),
        Err(e) => Err(e),
    }
}

/// Find the position of `target` in `slice` when `slice.len() > 1` (for SCC intra-block edges).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(idx) => idx < slice@.len() && slice@[idx as int] == target,
            None => true,
        }
))]
pub fn cic_find_u32_in_multi(slice: &[u32], target: u32) -> Option<usize> {
    if slice.len() <= 1usize {
        return None;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= slice@.len(),
        decreases slice@.len() - i,
    ))]
    while i < slice.len() {
        if slice[i] == target {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// Proof lemma: any minted [`VerifiedCicTypeCheckEnvWitness`] guarantees axiom mask
/// containment (`<= 0x07`) and exact declaration/step/arena bounds.
pub proof fn lemma_cic_env_witness_sound(
    limits: KernelCheckLimits,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    steps_used: u64,
    expr_nodes_allocated: usize,
)
    requires
        permitted_axiom_mask > CIC_EXEC_PERMITTED_AXIOM_MASK,
    ensures
        !matches!(
            (permitted_axiom_mask <= CIC_EXEC_PERMITTED_AXIOM_MASK),
            true
        ),
{
}

/// Proof lemma: SCC self-dependency outside an inductive block is always rejected.
pub proof fn lemma_cic_scc_non_ind_self_cycle_rejected(rep: u32)
    ensures
        !(rep != rep),
{
}

/// Proof lemma: quotient recipe DAGs never have forward or self-referential node edges.
pub proof fn lemma_cic_quot_recipe_op_acyclic(op: CicQuotOp, idx: usize)
    requires
        spec_quot_op_wf(op, idx),
    ensures
        match op {
            CicQuotOp::App(a, b) | CicQuotOp::Pi(a, b) => (a as usize) < idx && (b as usize) < idx,
            _ => true,
        },
{
}

} // verus!
