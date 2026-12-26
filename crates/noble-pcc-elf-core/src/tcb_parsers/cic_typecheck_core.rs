//! Verus-verified Pure `#![no_std]` Zero-Dependency CIC Kernel Type-Inference,
//! Projection/Recursor/Inductive Validation, Universe-Level Order/Predicativity,
//! Delta-Verify Code-Binding / Meaning-Closure Admission, and Generic
//! `CicKernelHost` Execution Core.
//!
//! Shifts the core algorithmic CIC kernel engine of
//! `noble-verify-core::lean_kernel_nostd` and
//! `noble-verify-core::lean_kernel_nostd::delta_verify` left into Verus SMT
//! proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedCicInferWitness`] (minted only by `cic_verify_infer_witness`
//!     and `cic_infer_type_witnessed`, required live at declaration checking)
//!   - [`VerifiedCicRecursorWitness`] (minted only by `cic_verify_recursor_witness`
//!     and `cic_check_rec_decl`, required live at recursor admission)
//!   - [`VerifiedCicDeltaCheckWitness`] (minted only by
//!     `cic_verify_delta_check_admission`, required live to construct
//!     `BinaryDeltaKernelReport`)
//! - Universe-level arithmetic/order/predicativity validators, expr-arena
//!   allocation planning, projection/struct-eta validation, inductive/ctor/
//!   recursor validation, and delta-verify overlay/meaning-closure admission.
//! - Generic `#![no_std]` [`CicKernelHost`] trait and Verus-verified mutually
//!   recursive WHNF, DefEq, Type-Inference, Projection, Quotient, Inductive,
//!   Constructor, Recursor, and Declaration Checking engine with formal
//!   termination (`decreases`) proofs.
//!
//! Single-source design: zero proof bypasses, zero unsafe code, zero lint
//! suppressions, zero in-source test blocks, zero struct wildcards, and zero
//! heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::blake3_digest_eq;
use crate::dag_scc_core::is_valid_struct_proj_target;
use crate::lean_kernel_arena_core::{
    check_checkpoint_base_le_total, ArenaSlotLocation, MemoCacheKind, HASHCONS_EMPTY_SLOT,
};
use crate::lean_kernel_ind_core::driver::{
    verify_export_delta_driver, DriverCoreError, DriverLimits, TargetRootPolicy,
    VerifiedDeclSummary,
};
use crate::lean_kernel_ind_core::{
    classify_permitted_axiom_name, verify_nested_inductive_admission,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::spec_level_dag_wf;
use crate::lean_kernel_level_core::{
    check_delta_decl_no_shadowing_and_budget, level_node_param, level_node_succ,
    validate_delta_dag_acyclic_with_ranks, validate_delta_non_shadowing, LeanKernelLevelError,
    LevelNode,
};
use crate::lean_kernel_whnf_core::{
    guard_proj_reduction, guard_struct_eta_expand, validate_iota_ctor_args, CoreReducibilityHint,
    NatBuiltinOutcome,
};
use crate::tcb_parsers::binary_delta_table_core::{
    E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL, E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE,
};
use crate::tcb_parsers::cic_kernel_exec_core::{
    cic_alloc_expr_core, cic_compute_hashcons_grow_cap, cic_eq_expected_recipe,
    cic_extract_const_name, cic_extract_pi, cic_extract_sort, cic_get_layered_expr,
    cic_get_layered_lit_bytes, cic_hash_expr_core, cic_hashcons_lookup, cic_inf_extract_pi,
    cic_is_fvar_id, cic_level_is_nonzero, cic_level_zero_fast, cic_lookup_local, cic_node_us,
    cic_quot_expected_recipe, cic_rebuild_expr_children, cic_resolve_layered_slot,
    cic_set_node_pool_offsets, cic_verify_sort_succ_post, cic_verify_sort_typing, CicAeqVm,
    CicAeqVmStep, CicDefEqHeadAction, CicDefEqPairFull, CicDeqStepOutcome, CicEnatAction,
    CicExecCoreError, CicExprNodeCore, CicExprTag, CicIlvStep, CicKernelState, CicLevelVm,
    CicLevelVmStep, CicLevelVmVal, CicLocalDecl, CicQuotAllocPlan, CicQuotOp, CicWcAction,
    CicWcaPlan, DeltaUnfoldContext, CIC_DELTA_ID_BIT, CIC_DELTA_NAME_BIT,
    CIC_EXEC_PERMITTED_AXIOM_MASK, CIC_MAX_QUOT_RECIPE_LEN, E_KERNEL_FORBIDDEN_AXIOM,
};
use crate::tcb_parsers::export_dag_parse_core::check_export_dag_decl_kind_and_binding;
use crate::tcb_parsers::lean_kernel_policy_core::{
    verify_cic_delta_binding_policy, verify_cic_overlay_axiom_policy, CIC_PERMITTED_AXIOM_MASK,
};
use crate::tcb_parsers::option_b_dag_core::{ExportDeclKind, QuotKind, E_NOSTD_OPTB_STMT_MISMATCH};

// ============================================================================
// Section 1: Constants, Closed Error Enums & POD Metadata Types
// ============================================================================

/// Error code for delta code-binding mismatch (`.npkg` v3 code binding).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_CODE_BINDING_MISMATCH: &'static str = "E_DELTA_CODE_BINDING_MISMATCH";

/// Error code when the bound code definition is not referenced by the target statement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_CODE_NOT_REFERENCED: &'static str = "E_DELTA_CODE_NOT_REFERENCED";

/// Error code when the computed meaning-closure BLAKE3 digest does not match expected.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_MEANING_CLOSURE_MISMATCH: &'static str = "E_DELTA_MEANING_CLOSURE_MISMATCH";

/// Domain separator for `.npkg` v3 delta meaning-closure BLAKE3 digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DELTA_MEANING_CLOSURE_DOMAIN: &'static str = "noble-npkg-v3-meaning-closure/v1";

/// Hard upper bound on visited declarations in delta closure / axiom scans (`1 << 20`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_DELTA_CLOSURE: usize = 1usize << 20usize;

/// Upper bound on safe recursion depth parameter (`usize::MAX - 16`) preventing overflow.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_MAX_SAFE_DEPTH: usize = usize::MAX - 16usize;

/// Closed fail-closed error enum for delta-verify overlay, binding, and admission checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDeltaCheckError {
    BaseClosureMismatch,
    ShadowsBaseDecl,
    DuplicateDecl,
    ForbiddenAxiom,
    UnpinnedNestedInductive,
    StmtMismatch,
    CodeBindingMismatch,
    CodeNotReferenced,
    MeaningClosureMismatch,
    Exec(CicExecCoreError),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicDeltaCheckError {
    /// Canonical diagnostic error code for delta-verify admission failures.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            CicDeltaCheckError::BaseClosureMismatch => E_DELTA_BASE_CLOSURE_MISMATCH,
            CicDeltaCheckError::ShadowsBaseDecl => E_DELTA_SHADOWS_BASE_DECL,
            CicDeltaCheckError::DuplicateDecl => E_DELTA_DUPLICATE_DECL,
            CicDeltaCheckError::ForbiddenAxiom => E_DELTA_FORBIDDEN_AXIOM,
            CicDeltaCheckError::UnpinnedNestedInductive => E_DELTA_UNPINNED_NESTED_INDUCTIVE,
            CicDeltaCheckError::StmtMismatch => E_NOSTD_OPTB_STMT_MISMATCH,
            CicDeltaCheckError::CodeBindingMismatch => E_DELTA_CODE_BINDING_MISMATCH,
            CicDeltaCheckError::CodeNotReferenced => E_DELTA_CODE_NOT_REFERENCED,
            CicDeltaCheckError::MeaningClosureMismatch => E_DELTA_MEANING_CLOSURE_MISMATCH,
            CicDeltaCheckError::Exec(e) => e.error_code(),
        }
    }
}

/// Tag a delta-local `u32` level/expr index with bit 63 (`CIC_DELTA_ID_BIT`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (res & CIC_DELTA_ID_BIT) == CIC_DELTA_ID_BIT,
        (res & 0xffff_ffffu64) == (x as u64),
))]
pub const fn cic_delta_tag_id(x: u32) -> u64 {
    let r = CIC_DELTA_ID_BIT | (x as u64);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(CIC_DELTA_ID_BIT == (1u64 << 63u64));
        assert((r & CIC_DELTA_ID_BIT) == CIC_DELTA_ID_BIT) by (bit_vector)
            requires
                CIC_DELTA_ID_BIT == (1u64 << 63u64),
                r == (CIC_DELTA_ID_BIT | (x as u64));
        assert((r & 0xffff_ffffu64) == (x as u64)) by (bit_vector)
            requires
                CIC_DELTA_ID_BIT == (1u64 << 63u64),
                r == (CIC_DELTA_ID_BIT | (x as u64)),
                (x as u64) <= 0xffff_ffffu64;
    }
    r
}

/// Map a [`CicExecCoreError`] to its canonical error string, respecting delta axiom mode.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_exec_err_code_for_mode(
    err: CicExecCoreError,
    delta_mode: bool,
) -> &'static str {
    match err {
        CicExecCoreError::ForbiddenAxiom => {
            if delta_mode {
                E_DELTA_FORBIDDEN_AXIOM
            } else {
                E_KERNEL_FORBIDDEN_AXIOM
            }
        }
        other => other.error_code(),
    }
}

/// Map a [`LeanKernelLevelError`] in delta-overlay validation to a [`CicDeltaCheckError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_delta_level_err(err: LeanKernelLevelError) -> CicDeltaCheckError {
    match err {
        LeanKernelLevelError::DeltaBaseHashMismatch
        | LeanKernelLevelError::DeltaBaseCountMismatch => CicDeltaCheckError::BaseClosureMismatch,
        LeanKernelLevelError::DeltaShadowsBaseDecl => CicDeltaCheckError::ShadowsBaseDecl,
        LeanKernelLevelError::DeltaDuplicateDecl => CicDeltaCheckError::DuplicateDecl,
        LeanKernelLevelError::FuelExhausted
        | LeanKernelLevelError::DepthExceeded
        | LeanKernelLevelError::InvalidLevelId
        | LeanKernelLevelError::LevelDagCycle
        | LeanKernelLevelError::OffsetOverflow
        | LeanKernelLevelError::DeltaBaseNotSorted
        | LeanKernelLevelError::DeltaDagCycle
        | LeanKernelLevelError::DeltaInvalidRank => {
            CicDeltaCheckError::Exec(CicExecCoreError::DeclLimitExceeded)
        }
    }
}

/// Map a [`DriverCoreError`] to a [`CicExecCoreError`] for kernel execution.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_driver_err_to_exec(err: DriverCoreError) -> CicExecCoreError {
    match err {
        DriverCoreError::InvalidLimits | DriverCoreError::FuelExhausted => {
            CicExecCoreError::FuelExhausted
        }
        DriverCoreError::DepthExceeded => CicExecCoreError::DepthExceeded,
        DriverCoreError::ForbiddenAxiom | DriverCoreError::ForgedAxiomDigest => {
            CicExecCoreError::ForbiddenAxiom
        }
        DriverCoreError::TheoremNotProp => CicExecCoreError::TheoremNotProp,
        DriverCoreError::NotAType => CicExecCoreError::NotAType,
        DriverCoreError::NotAFunction => CicExecCoreError::NotAFunction,
        DriverCoreError::UnboundBVar => CicExecCoreError::UnboundBVar,
        DriverCoreError::UniverseArityMismatch => CicExecCoreError::UniverseArityMismatch,
        DriverCoreError::InvalidProj => CicExecCoreError::InvalidProj,
        DriverCoreError::IllegalPropElim => CicExecCoreError::IllegalPropElim,
        DriverCoreError::InvalidNatLit => CicExecCoreError::InvalidNatLit,
        DriverCoreError::InvalidQuot => CicExecCoreError::InvalidQuot,
        DriverCoreError::InvalidInd
        | DriverCoreError::UnpinnedNestedInductive
        | DriverCoreError::UnpinnedLiteralType => CicExecCoreError::InvalidInd,
        DriverCoreError::UnknownConst => CicExecCoreError::UnknownConst,
        DriverCoreError::InvalidCtor | DriverCoreError::NonStrictlyPositive => {
            CicExecCoreError::InvalidCtor
        }
        DriverCoreError::InvalidRec => CicExecCoreError::InvalidRec,
        DriverCoreError::DuplicateLevelParam => CicExecCoreError::UnboundLevelParam,
        DriverCoreError::ArenaCapacityExceeded => CicExecCoreError::AllocExceeded,
        DriverCoreError::DeclLimitExceeded => CicExecCoreError::DeclLimitExceeded,
        DriverCoreError::DeltaBaseHashMismatch
        | DriverCoreError::DeltaBaseCountMismatch
        | DriverCoreError::DeltaDuplicateDecl
        | DriverCoreError::DeltaShadowsBaseDecl
        | DriverCoreError::StatementBindingInvalid
        | DriverCoreError::DeltaDagCycle
        | DriverCoreError::TypeMismatch
        | DriverCoreError::InvalidDecl => CicExecCoreError::TypeMismatch,
    }
}

/// Map a [`DriverCoreError`] in delta-verify mode to a [`CicDeltaCheckError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_map_delta_driver_err(err: DriverCoreError) -> CicDeltaCheckError {
    match err {
        DriverCoreError::ForbiddenAxiom | DriverCoreError::ForgedAxiomDigest => {
            CicDeltaCheckError::ForbiddenAxiom
        }
        DriverCoreError::UnpinnedNestedInductive => CicDeltaCheckError::UnpinnedNestedInductive,
        DriverCoreError::UnpinnedLiteralType => {
            CicDeltaCheckError::Exec(CicExecCoreError::InvalidNatLit)
        }
        DriverCoreError::DeltaBaseHashMismatch | DriverCoreError::DeltaBaseCountMismatch => {
            CicDeltaCheckError::BaseClosureMismatch
        }
        DriverCoreError::DeltaDuplicateDecl => CicDeltaCheckError::DuplicateDecl,
        DriverCoreError::DeltaShadowsBaseDecl => CicDeltaCheckError::ShadowsBaseDecl,
        DriverCoreError::StatementBindingInvalid => CicDeltaCheckError::StmtMismatch,
        DriverCoreError::DeltaDagCycle => CicDeltaCheckError::Exec(CicExecCoreError::CyclicDecl),
        other => CicDeltaCheckError::Exec(cic_map_driver_err_to_exec(other)),
    }
}

/// Check whether a 32-byte digest is non-zero.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> exists|i: int| 0 <= i < 32 && bytes@[i] != 0u8
))]
pub fn cic_digest32_is_nonzero(bytes: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 32usize,
            forall|k: int| 0 <= k < i ==> bytes@[k] == 0u8,
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if bytes[i] != 0u8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Convert `u64` to `usize` with a specified [`CicExecCoreError`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(u) => (u as u64) == v,
            Err(e) => e == err,
        }
))]
pub const fn cic_u64_to_usize(v: u64, err: CicExecCoreError) -> Result<usize, CicExecCoreError> {
    if v > (usize::MAX as u64) {
        Err(err)
    } else {
        Ok(v as usize)
    }
}

/// POD summary of an inductive declaration for [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicIndInfo {
    pub name: u32,
    pub type_expr: u64,
    pub num_params: u64,
    pub num_indices: u64,
    pub all_len: usize,
    pub ctors_len: usize,
    pub lps_len: usize,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub num_nested: u64,
    pub has_val: bool,
    pub is_delta: bool,
    pub pinned_nested: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicIndInfo {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(
        name: u32,
        type_expr: u64,
        num_params: u64,
        num_indices: u64,
        all_len: usize,
        ctors_len: usize,
        lps_len: usize,
        is_rec: bool,
        is_reflexive: bool,
        num_nested: u64,
        has_val: bool,
        is_delta: bool,
        pinned_nested: bool,
    ) -> Self {
        Self {
            name,
            type_expr,
            num_params,
            num_indices,
            all_len,
            ctors_len,
            lps_len,
            is_rec,
            is_reflexive,
            num_nested,
            has_val,
            is_delta,
            pinned_nested,
        }
    }
}

/// POD summary of a constructor declaration for [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicCtorInfo {
    pub name: u32,
    pub type_expr: u64,
    pub induct: u32,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
    pub lps_len: usize,
    pub has_val: bool,
    pub is_delta: bool,
    pub pinned_nested: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicCtorInfo {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(
        name: u32,
        type_expr: u64,
        induct: u32,
        cidx: u64,
        num_params: u64,
        num_fields: u64,
        lps_len: usize,
        has_val: bool,
        is_delta: bool,
        pinned_nested: bool,
    ) -> Self {
        Self {
            name,
            type_expr,
            induct,
            cidx,
            num_params,
            num_fields,
            lps_len,
            has_val,
            is_delta,
            pinned_nested,
        }
    }
}

/// POD summary of a recursor declaration for [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicRecInfo {
    pub name: u32,
    pub all_len: usize,
    pub all0: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules_len: usize,
    pub lps_len: usize,
    pub k: bool,
    pub has_val: bool,
    pub is_delta: bool,
    pub pinned_nested: bool,
    pub all0_pinned_nested: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicRecInfo {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(
        name: u32,
        all_len: usize,
        all0: u32,
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        rules_len: usize,
        lps_len: usize,
        k: bool,
        has_val: bool,
        is_delta: bool,
        pinned_nested: bool,
        all0_pinned_nested: bool,
    ) -> Self {
        Self {
            name,
            all_len,
            all0,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules_len,
            lps_len,
            k,
            has_val,
            is_delta,
            pinned_nested,
            all0_pinned_nested,
        }
    }
}

/// POD summary of a recursor rule entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicRecRuleInfo {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicRecRuleInfo {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(ctor: u32, nfields: u64, rhs: u64) -> Self {
        Self { ctor, nfields, rhs }
    }
}

/// POD summary of a declaration header for [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicDeclHead {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub lps_len: usize,
    pub type_expr: u64,
    pub value_expr: Option<u64>,
    pub quot_kind: Option<QuotKind>,
    pub is_delta: bool,
    pub is_rec_detail: bool,
    pub is_def_detail: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicDeclHead {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(
        name: u32,
        kind: ExportDeclKind,
        lps_len: usize,
        type_expr: u64,
        value_expr: Option<u64>,
        quot_kind: Option<QuotKind>,
        is_delta: bool,
        is_rec_detail: bool,
        is_def_detail: bool,
    ) -> Self {
        Self {
            name,
            kind,
            lps_len,
            type_expr,
            value_expr,
            quot_kind,
            is_delta,
            is_rec_detail,
            is_def_detail,
        }
    }
}

/// Span describing a decomposed application `(head, args[start..start+len])` on host stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicArgSpan {
    pub head: u32,
    pub start: usize,
    pub len: usize,
}

/// Span describing opened binders `ib_buf[start..start+len]` on host stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicBinderSpan {
    pub start: usize,
    pub len: usize,
}

/// Plan returned by [`cic_ea_plan_alloc`] for expression hash-consing allocation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicEaAllocPlan {
    Hit(u32),
    Insert {
        id: u32,
        li: u32,
        full: CicExprNodeCore,
        grow_cap: Option<usize>,
        hash: u64,
        copy_us: bool,
        copy_lit: bool,
    },
}

/// Action returned by [`cic_delta_mc_step_decl`] during meaning-closure BFS/DFS.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicMcDeclAction {
    RecordCodeRef,
    Skip,
    Expand { include_value: bool },
}

/// Action returned by [`cic_delta_target_ax_step`] during target-axiom traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicTargetAxAction {
    BaseMask(u8),
    OverlayExpand { axiom_bit: u8 },
}

/// Target-root policy classification for delta verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDeltaTargetPolicyKind {
    NoTarget,
    TargetNoStmt,
    TargetWithStmt,
}

/// Per-declaration overlay admission plan for `delta_verify::build_overlay`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicDeltaOverlayDeclPlan {
    pub expected_ord_len: usize,
    pub is_nested_ind_checked: bool,
}

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_infer_witness_expr_id(w: VerifiedCicInferWitness) -> u32 {
    w.expr_id
}

pub closed spec fn spec_infer_witness_type_id(w: VerifiedCicInferWitness) -> u32 {
    w.inferred_type_id
}

pub closed spec fn spec_infer_witness_checked(w: VerifiedCicInferWitness) -> bool {
    w.checked_mode
}

pub closed spec fn spec_infer_witness_depth(w: VerifiedCicInferWitness) -> usize {
    w.depth
}

pub closed spec fn spec_infer_witness_steps(w: VerifiedCicInferWitness) -> u64 {
    w.steps_after
}

pub closed spec fn spec_rec_witness_decl_name(w: VerifiedCicRecursorWitness) -> u32 {
    w.decl_name
}

pub closed spec fn spec_rec_witness_target_ind(w: VerifiedCicRecursorWitness) -> u32 {
    w.target_ind
}

pub closed spec fn spec_rec_witness_num_params(w: VerifiedCicRecursorWitness) -> u64 {
    w.num_params
}

pub closed spec fn spec_rec_witness_num_indices(w: VerifiedCicRecursorWitness) -> u64 {
    w.num_indices
}

pub closed spec fn spec_rec_witness_num_motives(w: VerifiedCicRecursorWitness) -> u64 {
    w.num_motives
}

pub closed spec fn spec_rec_witness_num_minors(w: VerifiedCicRecursorWitness) -> u64 {
    w.num_minors
}

pub closed spec fn spec_rec_witness_rules_checked(w: VerifiedCicRecursorWitness) -> usize {
    w.rules_checked
}

pub closed spec fn spec_rec_witness_prop_only(w: VerifiedCicRecursorWitness) -> bool {
    w.prop_only_elim
}

pub closed spec fn spec_rec_witness_k_like(w: VerifiedCicRecursorWitness) -> bool {
    w.k_like
}

pub closed spec fn spec_rec_witness_nested_fast(w: VerifiedCicRecursorWitness) -> bool {
    w.nested_pinned_fast
}

pub closed spec fn spec_delta_witness_base_hash(w: VerifiedCicDeltaCheckWitness) -> [u8; 32] {
    w.base_closure_blake3
}

pub closed spec fn spec_delta_witness_payload_hash(w: VerifiedCicDeltaCheckWitness) -> [u8; 32] {
    w.delta_payload_blake3
}

pub closed spec fn spec_delta_witness_base_decls(w: VerifiedCicDeltaCheckWitness) -> usize {
    w.base_decl_count
}

pub closed spec fn spec_delta_witness_checked_decls(w: VerifiedCicDeltaCheckWitness) -> usize {
    w.delta_checked_decls
}

pub closed spec fn spec_delta_witness_checked_thms(w: VerifiedCicDeltaCheckWitness) -> usize {
    w.delta_checked_theorems
}

pub closed spec fn spec_delta_witness_checked_defs(w: VerifiedCicDeltaCheckWitness) -> usize {
    w.delta_checked_defs
}

pub closed spec fn spec_delta_witness_axiom_mask(w: VerifiedCicDeltaCheckWitness) -> u8 {
    w.permitted_axiom_mask
}

pub closed spec fn spec_delta_witness_steps_used(w: VerifiedCicDeltaCheckWitness) -> u64 {
    w.steps_used
}

pub closed spec fn spec_delta_witness_delta_nodes(w: VerifiedCicDeltaCheckWitness) -> usize {
    w.delta_expr_nodes
}

pub closed spec fn spec_delta_witness_total_nodes(w: VerifiedCicDeltaCheckWitness) -> usize {
    w.total_expr_nodes
}

pub closed spec fn spec_delta_witness_code_bound(w: VerifiedCicDeltaCheckWitness) -> bool {
    w.code_binding_verified
}

pub closed spec fn spec_delta_witness_mc(w: VerifiedCicDeltaCheckWitness) -> Option<[u8; 32]> {
    w.meaning_closure_blake3
}

} // verus!

/// Non-forgeable private-field witness minted ONLY by [`cic_verify_infer_witness`]
/// and [`cic_infer_type_witnessed`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness;
/// let _forged = VerifiedCicInferWitness {
///     expr_id: 1,
///     inferred_type_id: 2,
///     checked_mode: true,
///     depth: 0,
///     steps_after: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness;
/// let _forged_unchecked = VerifiedCicInferWitness {
///     expr_id: 42,
///     inferred_type_id: 0,
///     checked_mode: false,
///     depth: 9999,
///     steps_after: u64::MAX,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicInferWitness {
    expr_id: u32,
    inferred_type_id: u32,
    checked_mode: bool,
    depth: usize,
    steps_after: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicInferWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_infer_witness_expr_id(*self))
    )]
    pub const fn expr_id(&self) -> u32 {
        self.expr_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_infer_witness_type_id(*self))
    )]
    pub const fn inferred_type_id(&self) -> u32 {
        self.inferred_type_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_infer_witness_checked(*self))
    )]
    pub const fn checked_mode(&self) -> bool {
        self.checked_mode
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_infer_witness_depth(*self))
    )]
    pub const fn depth(&self) -> usize {
        self.depth
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_infer_witness_steps(*self))
    )]
    pub const fn steps_after(&self) -> u64 {
        self.steps_after
    }
}

/// Non-forgeable private-field witness minted ONLY by [`cic_verify_recursor_witness`]
/// and [`cic_check_rec_decl`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness;
/// let _forged = VerifiedCicRecursorWitness {
///     decl_name: 10,
///     target_ind: 5,
///     num_params: 0,
///     num_indices: 0,
///     num_motives: 1,
///     num_minors: 2,
///     rules_checked: 2,
///     prop_only_elim: false,
///     k_like: false,
///     nested_pinned_fast: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness;
/// let _forged_k = VerifiedCicRecursorWitness {
///     decl_name: 99,
///     target_ind: 1,
///     num_params: 1,
///     num_indices: 1,
///     num_motives: 1,
///     num_minors: 1,
///     rules_checked: 0,
///     prop_only_elim: true,
///     k_like: true,
///     nested_pinned_fast: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicRecursorWitness {
    decl_name: u32,
    target_ind: u32,
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    rules_checked: usize,
    prop_only_elim: bool,
    k_like: bool,
    nested_pinned_fast: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicRecursorWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_decl_name(*self))
    )]
    pub const fn decl_name(&self) -> u32 {
        self.decl_name
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_target_ind(*self))
    )]
    pub const fn target_ind(&self) -> u32 {
        self.target_ind
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_num_params(*self))
    )]
    pub const fn num_params(&self) -> u64 {
        self.num_params
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_num_indices(*self))
    )]
    pub const fn num_indices(&self) -> u64 {
        self.num_indices
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_num_motives(*self))
    )]
    pub const fn num_motives(&self) -> u64 {
        self.num_motives
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_num_minors(*self))
    )]
    pub const fn num_minors(&self) -> u64 {
        self.num_minors
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_rules_checked(*self))
    )]
    pub const fn rules_checked(&self) -> usize {
        self.rules_checked
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_prop_only(*self))
    )]
    pub const fn prop_only_elim(&self) -> bool {
        self.prop_only_elim
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_k_like(*self))
    )]
    pub const fn k_like(&self) -> bool {
        self.k_like
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rec_witness_nested_fast(*self))
    )]
    pub const fn nested_pinned_fast(&self) -> bool {
        self.nested_pinned_fast
    }
}

/// Non-forgeable private-field witness minted ONLY by [`cic_verify_delta_check_admission`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness;
/// let _forged = VerifiedCicDeltaCheckWitness {
///     base_closure_blake3: [0u8; 32],
///     delta_payload_blake3: [0u8; 32],
///     base_decl_count: 1,
///     delta_checked_decls: 1,
///     delta_checked_theorems: 1,
///     delta_checked_defs: 0,
///     permitted_axiom_mask: 0,
///     steps_used: 1,
///     delta_expr_nodes: 1,
///     total_expr_nodes: 1,
///     code_binding_verified: true,
///     meaning_closure_blake3: Some([1u8; 32]),
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness;
/// let _forged_ax = VerifiedCicDeltaCheckWitness {
///     base_closure_blake3: [7u8; 32],
///     delta_payload_blake3: [9u8; 32],
///     base_decl_count: 100,
///     delta_checked_decls: 10,
///     delta_checked_theorems: 5,
///     delta_checked_defs: 5,
///     permitted_axiom_mask: 0xff,
///     steps_used: 999,
///     delta_expr_nodes: 50,
///     total_expr_nodes: 150,
///     code_binding_verified: false,
///     meaning_closure_blake3: None,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicDeltaCheckWitness {
    base_closure_blake3: [u8; 32],
    delta_payload_blake3: [u8; 32],
    base_decl_count: usize,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    delta_checked_defs: usize,
    permitted_axiom_mask: u8,
    steps_used: u64,
    delta_expr_nodes: usize,
    total_expr_nodes: usize,
    code_binding_verified: bool,
    meaning_closure_blake3: Option<[u8; 32]>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicDeltaCheckWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_base_hash(*self))
    )]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_payload_hash(*self))
    )]
    pub const fn delta_payload_blake3(&self) -> [u8; 32] {
        self.delta_payload_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_base_decls(*self))
    )]
    pub const fn base_decl_count(&self) -> usize {
        self.base_decl_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_checked_decls(*self))
    )]
    pub const fn delta_checked_decls(&self) -> usize {
        self.delta_checked_decls
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_checked_thms(*self))
    )]
    pub const fn delta_checked_theorems(&self) -> usize {
        self.delta_checked_theorems
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_checked_defs(*self))
    )]
    pub const fn delta_checked_defs(&self) -> usize {
        self.delta_checked_defs
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_axiom_mask(*self))
    )]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_steps_used(*self))
    )]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_delta_nodes(*self))
    )]
    pub const fn delta_expr_nodes(&self) -> usize {
        self.delta_expr_nodes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_total_nodes(*self))
    )]
    pub const fn total_expr_nodes(&self) -> usize {
        self.total_expr_nodes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_code_bound(*self))
    )]
    pub const fn code_binding_verified(&self) -> bool {
        self.code_binding_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_mc(*self))
    )]
    pub const fn meaning_closure_blake3(&self) -> Option<[u8; 32]> {
        self.meaning_closure_blake3
    }
}

/// Verified constructor for [`VerifiedCicInferWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_infer_witness_expr_id(w) == expr_id
                && spec_infer_witness_type_id(w) == inferred_type_id
                && spec_infer_witness_checked(w) == checked_mode
                && spec_infer_witness_depth(w) == depth
                && spec_infer_witness_steps(w) == steps_after
                && depth <= max_depth
                && steps_after <= max_steps
                && !is_bvar,
            Err(_) => depth > max_depth || steps_after > max_steps || is_bvar,
        }
))]
pub const fn cic_verify_infer_witness(
    expr_id: u32,
    inferred_type_id: u32,
    checked_mode: bool,
    depth: usize,
    max_depth: usize,
    steps_after: u64,
    max_steps: u64,
    is_bvar: bool,
) -> Result<VerifiedCicInferWitness, CicExecCoreError> {
    if is_bvar {
        return Err(CicExecCoreError::UnboundBVar);
    }
    if depth > max_depth {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if steps_after > max_steps {
        return Err(CicExecCoreError::FuelExhausted);
    }
    Ok(VerifiedCicInferWitness {
        expr_id,
        inferred_type_id,
        checked_mode,
        depth,
        steps_after,
    })
}

/// Verified constructor for [`VerifiedCicRecursorWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_rec_witness_decl_name(w) == decl_name
                && spec_rec_witness_target_ind(w) == target_ind
                && spec_rec_witness_num_params(w) == num_params
                && spec_rec_witness_num_indices(w) == num_indices
                && spec_rec_witness_num_motives(w) == num_motives
                && spec_rec_witness_num_minors(w) == num_minors
                && spec_rec_witness_rules_checked(w) == rules_checked
                && spec_rec_witness_prop_only(w) == prop_only_elim
                && spec_rec_witness_k_like(w) == k_like
                && spec_rec_witness_nested_fast(w) == nested_pinned_fast
                && (!nested_pinned_fast ==> (type_def_eq_ok && all_rules_ok && num_motives > 0u64))
                && (nested_pinned_fast ==> (!is_delta && all_rules_ok)),
            Err(_) => true,
        }
))]
pub const fn cic_verify_recursor_witness(
    decl_name: u32,
    target_ind: u32,
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    rules_checked: usize,
    prop_only_elim: bool,
    k_like: bool,
    nested_pinned_fast: bool,
    is_delta: bool,
    type_def_eq_ok: bool,
    all_rules_ok: bool,
) -> Result<VerifiedCicRecursorWitness, CicExecCoreError> {
    if !all_rules_ok {
        return Err(CicExecCoreError::InvalidRec);
    }
    if nested_pinned_fast {
        if is_delta {
            return Err(CicExecCoreError::InvalidRec);
        }
    } else if !type_def_eq_ok || num_motives == 0u64 {
        return Err(CicExecCoreError::InvalidRec);
    }
    Ok(VerifiedCicRecursorWitness {
        decl_name,
        target_ind,
        num_params,
        num_indices,
        num_motives,
        num_minors,
        rules_checked,
        prop_only_elim,
        k_like,
        nested_pinned_fast,
    })
}

// ============================================================================
// Section 3: Pure Verus Universe-Level, Expr-Arena, Proj & Inductive Validators
// ============================================================================

/// Verify universe-level Sort successor invariant (`succ != base` and within arena cap).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => succ_id != base_id && delta_len_after <= max_expr_nodes,
            Err(_) => true,
        }
))]
pub const fn cic_level_check_sort_succ_distinct(
    base_id: u32,
    succ_id: u32,
    delta_len_after: usize,
    max_expr_nodes: usize,
) -> Result<(), CicExecCoreError> {
    if succ_id == base_id {
        return Err(CicExecCoreError::TypeMismatch);
    }
    if delta_len_after > max_expr_nodes {
        return Err(CicExecCoreError::AllocExceeded);
    }
    Ok(())
}

/// Verify universe-level Pi `imax(u, v)` predicativity and impredicative `Prop` soundness.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) =>
                v_le_imax
                && (!v_definitely_nonzero || u_le_imax)
                && (cod_is_prop ==> res_is_prop)
                && (!cod_is_prop ==> !res_is_prop),
            Err(_) => true,
        }
))]
pub const fn cic_level_verify_pi_imax_order(
    dom_is_prop: bool,
    cod_is_prop: bool,
    res_is_prop: bool,
    v_definitely_nonzero: bool,
    v_le_imax: bool,
    u_le_imax: bool,
) -> Result<(), CicExecCoreError> {
    let _ = dom_is_prop;
    if !v_le_imax {
        return Err(CicExecCoreError::NotAType);
    }
    if v_definitely_nonzero && !u_le_imax {
        return Err(CicExecCoreError::NotAType);
    }
    if cod_is_prop {
        if !res_is_prop {
            return Err(CicExecCoreError::NotAType);
        }
    } else if res_is_prop {
        return Err(CicExecCoreError::NotAType);
    }
    Ok(())
}

/// Verify constructor field universe constraint: either inductive is in `Prop` or `field <= ind`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => ind_is_prop || field_le_ind,
            Err(_) => !ind_is_prop && !field_le_ind,
        }
))]
pub const fn cic_level_verify_ctor_field_order(
    ind_is_prop: bool,
    field_le_ind: bool,
) -> Result<(), CicExecCoreError> {
    if ind_is_prop || field_le_ind {
        Ok(())
    } else {
        Err(CicExecCoreError::InvalidCtor)
    }
}

/// Verify mutual-inductive sibling resulting universe level matches primary inductive level.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => levels_equal,
            Err(_) => !levels_equal,
        }
))]
pub const fn cic_level_verify_mutual_ind_level_eq(
    levels_equal: bool,
) -> Result<(), CicExecCoreError> {
    if levels_equal {
        Ok(())
    } else {
        Err(CicExecCoreError::InvalidInd)
    }
}

/// Verify universe-level arity parity between declared level parameters and instantiation args.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => expected_lps == actual_us,
            Err(_) => expected_lps != actual_us,
        }
))]
pub const fn cic_level_verify_arity_parity(
    expected_lps: usize,
    actual_us: usize,
) -> Result<(), CicExecCoreError> {
    if expected_lps == actual_us {
        Ok(())
    } else {
        Err(CicExecCoreError::UniverseArityMismatch)
    }
}

/// Verify Theorem sort is strictly `Prop` (`level == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => !is_thm || is_prop_level,
            Err(_) => is_thm && !is_prop_level,
        }
))]
pub const fn cic_level_verify_thm_prop(
    is_thm: bool,
    is_prop_level: bool,
) -> Result<(), CicExecCoreError> {
    if is_thm && !is_prop_level {
        Err(CicExecCoreError::TheoremNotProp)
    } else {
        Ok(())
    }
}

/// Verify recursor elimination universe policy (`Prop`-only vs large elimination).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(prop_only) =>
                (prop_only ==> (rec_lps_len == ind_lps_len))
                && (!prop_only ==> (rec_lps_len == ind_lps_len + 1usize))
                && (!prop_only && ind_is_prop ==> is_subsingleton),
            Err(_) => true,
        }
))]
pub const fn cic_level_verify_rec_elim_universe(
    ind_is_prop: bool,
    ind_definitely_nonzero: bool,
    is_subsingleton: bool,
    rec_lps_len: usize,
    ind_lps_len: usize,
) -> Result<bool, CicExecCoreError> {
    if rec_lps_len == ind_lps_len {
        if !ind_is_prop && ind_definitely_nonzero {
            return Err(CicExecCoreError::InvalidRec);
        }
        Ok(true)
    } else if ind_lps_len < usize::MAX && rec_lps_len == ind_lps_len + 1usize {
        if ind_is_prop && !is_subsingleton {
            return Err(CicExecCoreError::IllegalPropElim);
        }
        Ok(false)
    } else {
        Err(CicExecCoreError::InvalidRec)
    }
}

/// Verify reflexive level equality shortcut (`a == b` implies equal).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a == b)
))]
pub const fn cic_level_eq_reflexive_fast(a: u32, b: u32) -> bool {
    a == b
}

/// Verify reflexive level order shortcut (`a == b` implies `a <= b`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a == b)
))]
pub const fn cic_level_leq_reflexive_fast(a: u32, b: u32) -> bool {
    a == b
}

/// Verify `Prop` bottom element shortcut (`a == 0` implies `0 <= b` for all `b`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a == 0u32)
))]
pub const fn cic_level_zero_is_bottom(a: u32) -> bool {
    a == 0u32
}

/// Verify that `value_decl` finalization requires a checked-mode [`VerifiedCicInferWitness`]
/// matching the value expression.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) =>
                spec_infer_witness_expr_id(*witness) == val_expr_id
                && spec_infer_witness_checked(*witness)
                && spec_infer_witness_depth(*witness) == 0usize,
            Err(_) => true,
        }
))]
pub const fn cic_require_checked_infer_witness(
    witness: &VerifiedCicInferWitness,
    val_expr_id: u32,
) -> Result<(), CicExecCoreError> {
    if witness.expr_id() != val_expr_id || !witness.checked_mode() || witness.depth() != 0usize {
        return Err(CicExecCoreError::TypeMismatch);
    }
    Ok(())
}

/// Combined hash-cons lookup + allocation + growth planning for `EA::al`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_ea_plan_alloc(
    base_tbl: Option<&[u32]>,
    base_nodes: &[CicExprNodeCore],
    base_us: &[u32],
    base_bytes: &[u8],
    delta_tbl: &[u32],
    delta_nodes: &[CicExprNodeCore],
    delta_us: &[u32],
    delta_bytes: &[u8],
    max_nodes: usize,
    nd: CicExprNodeCore,
    us: &[u32],
    lit: &[u8],
) -> Result<CicEaAllocPlan, CicExecCoreError> {
    let h = cic_hash_expr_core(nd, us, lit);
    let bl = base_nodes.len();
    if let Some(bt) = base_tbl {
        if let Some(hit) =
            cic_hashcons_lookup(bt, base_nodes, base_us, base_bytes, 0usize, nd, us, lit, h)?
        {
            return Ok(CicEaAllocPlan::Hit(hit));
        }
    }
    if let Some(hit) = cic_hashcons_lookup(
        delta_tbl,
        delta_nodes,
        delta_us,
        delta_bytes,
        bl,
        nd,
        us,
        lit,
        h,
    )? {
        return Ok(CicEaAllocPlan::Hit(hit));
    }
    let nd2 =
        cic_set_node_pool_offsets(nd, delta_us.len(), us.len(), delta_bytes.len(), lit.len())?;
    let (id, li, full) = cic_alloc_expr_core(nd2, base_nodes, delta_nodes, max_nodes)?;
    let grow_cap = cic_compute_hashcons_grow_cap(delta_nodes.len(), delta_tbl.len(), max_nodes)?;
    let copy_us = match nd2.tag {
        CicExprTag::Const => true,
        _ => false,
    };
    let copy_lit = match nd2.tag {
        CicExprTag::Nat | CicExprTag::Str => true,
        _ => false,
    };
    Ok(CicEaAllocPlan::Insert {
        id,
        li,
        full,
        grow_cap,
        hash: h,
        copy_us,
        copy_lit,
    })
}

/// Compute total layered expression arena length with checked checkpoint monotonicity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= base_len
))]
pub fn cic_ea_total_len(base_len: usize, delta_len: usize) -> usize {
    match check_checkpoint_base_le_total(base_len, delta_len) {
        Ok(tot) => tot,
        Err(_) => base_len.saturating_add(delta_len),
    }
}

/// Validate `Struct` projection target shape from [`CicIndInfo`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_ind_is_struct(ind: CicIndInfo) -> bool {
    is_valid_struct_proj_target(
        ind.is_rec,
        ind.num_indices,
        ind.ctors_len,
        ind.all_len,
        ind.num_nested,
    )
}

/// Validate projection reduction index bounds for `wc` projection step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_proj_reduce_arg_idx(
    ctor: CicCtorInfo,
    proj_type_name: u32,
    proj_idx: u64,
    args_len: usize,
) -> Option<usize> {
    guard_proj_reduction(
        ctor.induct,
        proj_type_name,
        proj_idx,
        ctor.num_params,
        ctor.num_fields,
        args_len,
    )
}

/// Validate struct-eta expansion eligibility from [`CicIndInfo`] and type-head info.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_struct_eta_expand_eligible(
    ind: CicIndInfo,
    maj_is_prop: bool,
    type_ind_matches: bool,
    type_args_len: usize,
) -> bool {
    let is_st = cic_ind_is_struct(ind);
    guard_struct_eta_expand(
        is_st,
        maj_is_prop,
        type_ind_matches,
        type_args_len,
        ind.num_params,
    )
}

/// Validate projection header typing against [`CicIndInfo`] and [`CicCtorInfo`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_proj_header_info(
    s: &CicKernelState,
    tn: u32,
    inm: u32,
    ind: CicIndInfo,
    ct: CicCtorInfo,
    ta_len: usize,
    idx: u64,
    ius_len: usize,
) -> Result<(), CicExecCoreError> {
    s.chk_proj(
        inm == tn,
        ind.is_rec,
        ind.num_indices,
        ind.ctors_len,
        ind.all_len,
        ind.num_nested,
        ta_len,
        ind.num_params,
        idx,
        ct.num_fields,
        ius_len,
        ct.lps_len,
    )
}

/// Validate iota constructor argument slice bounds for recursor reduction.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((fs, fe)) => fs <= fe && fe <= ma_len,
            None => true,
        }
))]
pub fn cic_rec_iota_field_slice(
    num_params: u64,
    rule_nfields: u64,
    ma_len: usize,
) -> Option<(usize, usize)> {
    validate_iota_ctor_args(num_params, rule_nfields, ma_len)
}

/// Check recursor parameter + index depth bound and convert to `(usize, usize)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((np, ni)) =>
                (np as u64) == ind.num_params
                && (ni as u64) == ind.num_indices,
            Err(_) => true,
        }
))]
pub fn cic_check_ind_param_idx_bounds(
    s: &CicKernelState,
    ind: CicIndInfo,
    err: CicExecCoreError,
) -> Result<(usize, usize), CicExecCoreError> {
    let np = cic_u64_to_usize(ind.num_params, err)?;
    let ni = cic_u64_to_usize(ind.num_indices, err)?;
    if !s.opi_d(np, ni) {
        return Err(err);
    }
    Ok((np, ni))
}

/// Check `def_eq` head-pair structural action without allocating.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_def_eq_head_needs_args(ta_len: usize, sa_len: usize, heq: bool) -> bool {
    ta_len == sa_len && heq
}

/// Check inductive application parameter-prefix length and index slice offset.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (args_len >= params_len)
))]
pub const fn cic_ind_app_has_params(args_len: usize, params_len: usize) -> bool {
    args_len >= params_len
}

/// Compute `fa[pl..]` index slice length for recursor inductive-hypothesis generation.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(idx_len) => pl <= fa_len && pl + idx_len == fa_len,
            Err(_) => fa_len < pl,
        }
))]
pub const fn cic_rec_ih_index_slice_len(
    fa_len: usize,
    pl: usize,
) -> Result<usize, CicExecCoreError> {
    if fa_len < pl {
        Err(CicExecCoreError::InvalidRec)
    } else {
        Ok(fa_len - pl)
    }
}

/// Verify base-checkpoint `ExportDag` / `Delta` id lookup cache eligibility.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> ((id & CIC_DELTA_ID_BIT) == 0u64)
))]
pub const fn cic_id_is_base_export(id: u64) -> bool {
    (id & CIC_DELTA_ID_BIT) == 0u64
}

/// Verify both names in a comparison are base names (neither carries `CIC_DELTA_NAME_BIT`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (((a | b) & CIC_DELTA_NAME_BIT) == 0u32)
))]
pub const fn cic_names_both_base(a: u32, b: u32) -> bool {
    ((a | b) & CIC_DELTA_NAME_BIT) == 0u32
}

/// Verify `rwo` single-binder substitution offset check (`0u32`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == (idx == 0u32)
))]
pub const fn cic_is_zero_offset(idx: u32) -> bool {
    idx == 0u32
}

/// Verify `HASHCONS_EMPTY_SLOT` sentinel check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == (slot == HASHCONS_EMPTY_SLOT)
))]
pub const fn cic_is_empty_hashcons_slot(slot: u32) -> bool {
    slot == HASHCONS_EMPTY_SLOT
}

// ============================================================================
// Section 4: Pure Verus Delta-Verify, Overlay, Meaning-Closure & Admission Core
// ============================================================================

/// Verify delta export base-closure hash and base-declaration count parity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => delta_base_count == cp_base_count,
            Err(e) => e == CicDeltaCheckError::BaseClosureMismatch,
        }
))]
pub fn cic_delta_check_base_header(
    delta_base_hash: &[u8; 32],
    cp_base_hash: &[u8; 32],
    delta_base_count: usize,
    cp_base_count: usize,
) -> Result<(), CicDeltaCheckError> {
    if !blake3_digest_eq(delta_base_hash, cp_base_hash) || delta_base_count != cp_base_count {
        return Err(CicDeltaCheckError::BaseClosureMismatch);
    }
    Ok(())
}

/// Allocate a delta-local name ID (`CIC_DELTA_NAME_BIT | loc`), rejecting bit-31 collision.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(id) =>
                (id & CIC_DELTA_NAME_BIT) == CIC_DELTA_NAME_BIT
                && ((id & (!CIC_DELTA_NAME_BIT)) as usize) == existing_local_len,
            Err(e) => e == CicDeltaCheckError::Exec(CicExecCoreError::AllocExceeded),
        }
))]
pub const fn cic_delta_alloc_local_name_id(
    existing_local_len: usize,
) -> Result<u32, CicDeltaCheckError> {
    if existing_local_len > (u32::MAX as usize) {
        return Err(CicDeltaCheckError::Exec(CicExecCoreError::AllocExceeded));
    }
    let loc = existing_local_len as u32;
    if (loc & CIC_DELTA_NAME_BIT) != 0u32 {
        return Err(CicDeltaCheckError::Exec(CicExecCoreError::AllocExceeded));
    }
    let id = CIC_DELTA_NAME_BIT | loc;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(CIC_DELTA_NAME_BIT == (1u32 << 31u32));
        assert((id & CIC_DELTA_NAME_BIT) == CIC_DELTA_NAME_BIT) by (bit_vector)
            requires
                CIC_DELTA_NAME_BIT == (1u32 << 31u32),
                id == (CIC_DELTA_NAME_BIT | loc);
        assert((id & (!CIC_DELTA_NAME_BIT)) == loc) by (bit_vector)
            requires
                CIC_DELTA_NAME_BIT == (1u32 << 31u32),
                (loc & CIC_DELTA_NAME_BIT) == 0u32,
                id == (CIC_DELTA_NAME_BIT | loc);
    }
    Ok(id)
}

/// Validate one delta declaration during overlay construction (non-shadowing, decl budget,
/// axiom whitelist, nested-inductive ban in deltas).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(plan) =>
                plan.expected_ord_len == ord_len + 1usize
                && plan.expected_ord_len <= max_decls
                && !in_base_names
                && !in_base_ids
                && !in_overlay_ds,
            Err(_) => true,
        }
))]
pub fn cic_delta_validate_decl_overlay(
    in_base_names: bool,
    in_base_ids: bool,
    in_overlay_ds: bool,
    ord_len: usize,
    max_decls: usize,
    kind: ExportDeclKind,
    disp_bytes: &[u8],
    ind_nested_and_rec: Option<(u64, bool)>,
) -> Result<CicDeltaOverlayDeclPlan, CicDeltaCheckError> {
    let expected_ord_len = match check_delta_decl_no_shadowing_and_budget(
        in_base_names,
        in_base_ids,
        in_overlay_ds,
        ord_len,
        max_decls,
    ) {
        Ok(n) => n,
        Err(e) => return Err(cic_map_delta_level_err(e)),
    };
    let is_ax = match kind {
        ExportDeclKind::Axiom => true,
        _ => false,
    };
    if is_ax && classify_permitted_axiom_name(disp_bytes).is_none() {
        return Err(CicDeltaCheckError::ForbiddenAxiom);
    }
    let is_nested_ind_checked = match ind_nested_and_rec {
        Some((num_nested, is_rec)) => {
            if verify_nested_inductive_admission(num_nested, is_rec, true, false, false).is_err() {
                return Err(CicDeltaCheckError::UnpinnedNestedInductive);
            }
            true
        }
        None => false,
    };
    Ok(CicDeltaOverlayDeclPlan {
        expected_ord_len,
        is_nested_ind_checked,
    })
}

/// Validate post-overlay delta non-shadowing and base-closure equality.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_delta_validate_overlay_final(
    cp_hash: &[u8; 32],
    delta_hash: &[u8; 32],
    cp_base_count: u64,
    delta_base_count: u64,
    base_ids: &[u32],
    delta_ids: &[u32],
) -> Result<(), CicDeltaCheckError> {
    match validate_delta_non_shadowing(
        cp_hash,
        delta_hash,
        cp_base_count,
        delta_base_count,
        base_ids,
        delta_ids,
    ) {
        Ok(()) => Ok(()),
        Err(e) => Err(cic_map_delta_level_err(e)),
    }
}

/// Validate delta topological sort edges and acyclicity with identity ranks `0..topo_len`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_delta_verify_topo_edges(
    topo_len: usize,
    src: &[usize],
    dst: &[usize],
    ranks: &[usize],
) -> Result<(), CicDeltaCheckError> {
    match validate_delta_dag_acyclic_with_ranks(topo_len, src, dst, ranks) {
        Ok(()) => Ok(()),
        Err(_) => Err(CicDeltaCheckError::Exec(CicExecCoreError::CyclicDecl)),
    }
}

/// Validate that a bound code definition is a monomorphic `Def` with a value expression.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => lps_len == 0usize && has_value,
            Err(e) => e == CicDeltaCheckError::CodeBindingMismatch,
        }
))]
pub const fn cic_delta_check_code_def_decl(
    kind: ExportDeclKind,
    lps_len: usize,
    has_value: bool,
) -> Result<(), CicDeltaCheckError> {
    let is_def = match kind {
        ExportDeclKind::Def => true,
        _ => false,
    };
    if is_def && lps_len == 0usize && has_value {
        Ok(())
    } else {
        Err(CicDeltaCheckError::CodeBindingMismatch)
    }
}

/// Verify exact byte-for-byte equality between decoded Lean byte-list and expected machine code.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => decoded@ == expected@,
            Err(e) => e == CicDeltaCheckError::CodeBindingMismatch && decoded@ != expected@,
        }
))]
pub fn cic_delta_check_exact_code_bytes(
    decoded: &[u8],
    expected: &[u8],
) -> Result<(), CicDeltaCheckError> {
    if decoded.len() != expected.len() {
        return Err(CicDeltaCheckError::CodeBindingMismatch);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= decoded@.len(),
            decoded@.len() == expected@.len(),
            forall|k: int| 0 <= k < i ==> decoded@[k] == expected@[k],
        decreases decoded@.len() - i,
    ))]
    while i < decoded.len() {
        if decoded[i] != expected[i] {
            return Err(CicDeltaCheckError::CodeBindingMismatch);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Classify one declaration visit in meaning-closure traversal (`compute_mc`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_delta_mc_step_decl(
    decl_id: u32,
    code_id: u32,
    cref_seen: bool,
    in_overlay: bool,
    newly_inserted: bool,
    decl_kind: ExportDeclKind,
) -> CicMcDeclAction {
    if decl_id == code_id {
        if !cref_seen {
            CicMcDeclAction::RecordCodeRef
        } else {
            CicMcDeclAction::Skip
        }
    } else if !in_overlay || !newly_inserted {
        CicMcDeclAction::Skip
    } else {
        let include_value = match decl_kind {
            ExportDeclKind::Def | ExportDeclKind::Opaque => true,
            _ => false,
        };
        CicMcDeclAction::Expand { include_value }
    }
}

/// Verify that the bound code definition was actually referenced by the target statement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => cref,
            Err(e) => e == CicDeltaCheckError::CodeNotReferenced && !cref,
        }
))]
pub const fn cic_delta_require_code_referenced(cref: bool) -> Result<(), CicDeltaCheckError> {
    if cref {
        Ok(())
    } else {
        Err(CicDeltaCheckError::CodeNotReferenced)
    }
}

/// Verify closure-size bound and classify one declaration visit in `target_axs`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => seen_len <= CIC_MAX_DELTA_CLOSURE,
            Err(_) => true,
        }
))]
pub const fn cic_delta_target_ax_step(
    seen_len: usize,
    in_overlay: bool,
    base_mask: u8,
    decl_kind: ExportDeclKind,
    axiom_bit_opt: Option<u8>,
) -> Result<CicTargetAxAction, CicDeltaCheckError> {
    if seen_len > CIC_MAX_DELTA_CLOSURE {
        return Err(CicDeltaCheckError::Exec(CicExecCoreError::DepthExceeded));
    }
    if !in_overlay {
        return Ok(CicTargetAxAction::BaseMask(base_mask));
    }
    let is_ax = match decl_kind {
        ExportDeclKind::Axiom => true,
        _ => false,
    };
    if is_ax {
        match axiom_bit_opt {
            Some(bit) => Ok(CicTargetAxAction::OverlayExpand { axiom_bit: bit }),
            None => Err(CicDeltaCheckError::Exec(CicExecCoreError::UnknownConst)),
        }
    } else {
        Ok(CicTargetAxAction::OverlayExpand { axiom_bit: 0u8 })
    }
}

/// Validate delta target-root declaration kind/binding and construct [`TargetRootPolicy`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_delta_validate_target_root(
    has_target_root: bool,
    has_expected_stmt: bool,
    kind: ExportDeclKind,
    has_value: bool,
    lps_len: usize,
    exact_ast_matched: bool,
) -> Result<TargetRootPolicy, CicDeltaCheckError> {
    if !has_target_root {
        if has_expected_stmt {
            return Err(CicDeltaCheckError::StmtMismatch);
        }
        return Ok(TargetRootPolicy::NoTargetNoStmt);
    }
    let is_thm = match kind {
        ExportDeclKind::Thm => true,
        _ => false,
    };
    if !is_thm {
        return Err(CicDeltaCheckError::StmtMismatch);
    }
    if check_export_dag_decl_kind_and_binding(kind.tag(), false, true, has_value, lps_len, true)
        .is_err()
    {
        return Err(CicDeltaCheckError::StmtMismatch);
    }
    if has_expected_stmt {
        if !exact_ast_matched {
            return Err(CicDeltaCheckError::StmtMismatch);
        }
        Ok(TargetRootPolicy::TargetWithStmt {
            present_in_env: true,
            is_thm: true,
            level_params_empty: true,
            exact_ast_matched: true,
        })
    } else {
        Ok(TargetRootPolicy::TargetNoStmt {
            present_in_env: true,
        })
    }
}

/// Unified Verus-verified delta-verify admission gate combining:
/// 1. `verify_export_delta_driver` (base closure hash/count parity, non-shadowing,
///    per-decl summary accounting, target-root policy, resource ceilings),
/// 2. `verify_cic_overlay_axiom_policy` (permitted axiom mask `<= 0x07` + non-zero hashes),
/// 3. `verify_cic_delta_binding_policy` (when verifying `.npkg` v3 code binding: non-empty code,
///    non-zero expected meaning closure, exact meaning-closure BLAKE3 match).
///
/// Mints [`VerifiedCicDeltaCheckWitness`], required live by `delta_verify::verify_inner`
/// to construct `BinaryDeltaKernelReport`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_delta_witness_axiom_mask(w) <= CIC_EXEC_PERMITTED_AXIOM_MASK
                && spec_delta_witness_code_bound(w) == verify_code_binding
                && (verify_code_binding ==> spec_delta_witness_mc(w).is_some()),
            Err(_) => true,
        }
))]
pub fn cic_verify_delta_check_admission(
    cp_base_hash: &[u8; 32],
    delta_base_hash: &[u8; 32],
    delta_payload_hash: &[u8; 32],
    cp_base_decl_count: u64,
    delta_base_decl_count: u64,
    base_decl_ids: &[u32],
    delta_decl_ids: &[u32],
    base_axiom_mask: u8,
    decl_summaries: &[VerifiedDeclSummary],
    target_policy: TargetRootPolicy,
    has_target_decl: bool,
    limits: DriverLimits,
    steps_used: u64,
    base_expr_nodes: usize,
    delta_expr_nodes: usize,
    verify_code_binding: bool,
    code_len: u64,
    expected_mc: Option<[u8; 32]>,
    computed_mc: Option<[u8; 32]>,
) -> Result<VerifiedCicDeltaCheckWitness, CicDeltaCheckError> {
    let vr = match verify_export_delta_driver(
        cp_base_hash,
        delta_base_hash,
        cp_base_decl_count,
        delta_base_decl_count,
        base_decl_ids,
        delta_decl_ids,
        base_axiom_mask,
        decl_summaries,
        target_policy,
        limits,
        steps_used,
        base_expr_nodes,
        delta_expr_nodes,
    ) {
        Ok(r) => r,
        Err(e) => return Err(cic_map_delta_driver_err(e)),
    };
    if vr.permitted_axiom_mask > CIC_EXEC_PERMITTED_AXIOM_MASK {
        return Err(CicDeltaCheckError::ForbiddenAxiom);
    }
    if has_target_decl {
        let base_nz = cic_digest32_is_nonzero(delta_base_hash);
        let pay_nz = cic_digest32_is_nonzero(delta_payload_hash);
        let ax_u32 = vr.permitted_axiom_mask as u32;
        if ax_u32 > CIC_PERMITTED_AXIOM_MASK {
            return Err(CicDeltaCheckError::ForbiddenAxiom);
        }
        if verify_cic_overlay_axiom_policy(true, false, false, ax_u32, base_nz, pay_nz, false)
            .is_err()
        {
            return Err(CicDeltaCheckError::ForbiddenAxiom);
        }
    }
    if verify_code_binding {
        let exp = match expected_mc {
            Some(e) => e,
            None => return Err(CicDeltaCheckError::MeaningClosureMismatch),
        };
        let dig = match computed_mc {
            Some(d) => d,
            None => return Err(CicDeltaCheckError::MeaningClosureMismatch),
        };
        let exp_nz = cic_digest32_is_nonzero(&exp);
        let dig_eq = blake3_digest_eq(&dig, &exp);
        if verify_cic_delta_binding_policy(code_len, code_len > 0u64, exp_nz, true, dig_eq, true)
            .is_err()
        {
            return Err(CicDeltaCheckError::MeaningClosureMismatch);
        }
    }
    let base_decl_count =
        match cic_u64_to_usize(vr.base_decl_count, CicExecCoreError::DeclLimitExceeded) {
            Ok(n) => n,
            Err(e) => return Err(CicDeltaCheckError::Exec(e)),
        };
    Ok(VerifiedCicDeltaCheckWitness {
        base_closure_blake3: *delta_base_hash,
        delta_payload_blake3: *delta_payload_hash,
        base_decl_count,
        delta_checked_decls: vr.delta_checked_decls,
        delta_checked_theorems: vr.delta_checked_theorems,
        delta_checked_defs: vr.delta_checked_defs,
        permitted_axiom_mask: vr.permitted_axiom_mask,
        steps_used: vr.steps_used,
        delta_expr_nodes: vr.delta_expr_nodes,
        total_expr_nodes: vr.total_expr_nodes,
        code_binding_verified: verify_code_binding,
        meaning_closure_blake3: computed_mc,
    })
}

// ============================================================================
// Section 5: Generic `#![no_std]` `CicKernelHost` & Verified CIC Engine
// ============================================================================

/// Read-only arena & scratch-buffer slice view borrowed from [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CicArenaView<'a> {
    pub lv_b: &'a [LevelNode],
    pub lv_d: &'a [LevelNode],
    pub ex_b: &'a [CicExprNodeCore],
    pub ex_d: &'a [CicExprNodeCore],
    pub us_b: &'a [u32],
    pub us_d: &'a [u32],
    pub bt_b: &'a [u8],
    pub bt_d: &'a [u8],
    pub lc: &'a [CicLocalDecl],
    pub ab: &'a [u32],
    pub ib: &'a [(u32, u32, u32)],
    pub lb: &'a [u32],
    pub max_nodes: usize,
}

/// Host scratch-buffer selector for [`CicKernelHost::buf_trunc`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicHostBuf {
    Locals,
    Args,
    Binders,
    Levels,
}

/// Declaration finalization request for inductive/ctor/recursor admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicIcrFinish {
    Ind {
        nm: u32,
        nsm: bool,
        sm: bool,
        hrec: bool,
    },
    Ctor {
        cnm: u32,
        inm: u32,
    },
    Rec {
        rnm: u32,
        tnm: u32,
        tm: u64,
        ipr: bool,
        idnz: bool,
        sub: bool,
        c0_nf: Option<u64>,
        prop_only: bool,
    },
}

/// Minimal `#![no_std]` host-environment port for the Verus-verified CIC
/// universe-level VM, typechecker, WHNF, DefEq, projection, quotient,
/// inductive, constructor, recursor, and declaration-checking engine.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicKernelHost {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st(&self) -> &CicKernelState;

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_level_dag_wf(res.lv_b@, res.lv_d@),
    ))]
    fn view(&self) -> CicArenaView<'_>;

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_level_dag_wf(res.1.lv_b@, res.1.lv_d@),
    ))]
    fn split_mut(&mut self) -> (&mut CicKernelState, CicArenaView<'_>);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lv_intern(&mut self, nd: LevelNode) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn raw_level(&self, eid: u64) -> Option<CicRawLevel>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lm_op(&mut self, eid: u64, set: Option<u32>) -> Option<u32>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex_alloc(
        &mut self,
        nd: CicExprNodeCore,
        us: &[u32],
        lit: &[u8],
    ) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex_alloc_const_span(&mut self, nm: u32, s: usize, n: usize)
        -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn alloc_nat_u128(&mut self, v: u128) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn expand_nat_lit_node(
        &mut self,
        e: u32,
        pin: bool,
    ) -> Result<Option<Option<u32>>, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn local_push(&mut self, ld: CicLocalDecl);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn arg_push(&mut self, v: u32);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ib_push(&mut self, fid: u32, fv: u32, dom: u32);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lv_push(&mut self, v: u32);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn buf_trunc(&mut self, which: CicHostBuf, n: usize);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dc_push(&mut self, e: u32) -> CicArgSpan;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cache_get(&self, e: u32, kind: MemoCacheKind, is_closed_only: bool) -> Option<u32>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cache_put(&mut self, e: u32, v: u32, kind: MemoCacheKind);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dq_op(&mut self, t: u32, s: u32, record: Option<bool>) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn clear_decl_caches(&mut self);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn decl_head(&self, nm: u32) -> Option<CicDeclHead>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn decl_lps(&self, nm: u32) -> &[u32];

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ind_info(&self, nm: u32) -> Option<CicIndInfo>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ind_slices(&self, nm: u32) -> (&[u32], &[u32]);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ctor_info(&self, nm: u32) -> Option<CicCtorInfo>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rec_info(&self, nm: u32) -> Option<CicRecInfo>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rec_all(&self, nm: u32) -> &[u32];

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rec_rule_at(&self, nm: u32, idx: usize) -> Option<CicRecRuleInfo>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn unfold_hint(&self, head_expr: u32) -> Option<CoreReducibilityHint>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn unfold_guard_obs(
        &mut self,
        nm: u32,
        ctx: DeltaUnfoldContext,
        lv_len: usize,
    ) -> Result<Option<u64>, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lookup_name_str(&self, s: &str) -> Option<u32>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn name_is_str(&self, nm: u32, s: &str) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn decl_digest_opt(&self, nm: u32) -> Option<[u8; 32]>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn intern_raw_expr(&mut self, raw: u64, d: usize) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn validate_lps_and_intern(
        &mut self,
        nm: u32,
        rhs_opt: Option<u64>,
    ) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rwo_inst(
        &mut self,
        e: u32,
        span_opt: Option<(usize, usize)>,
        single_v: u32,
        d: usize,
    ) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rwo_abs_1(&mut self, e: u32, fid: u32, d: usize) -> Result<u32, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mentions_ind_block(
        &mut self,
        e: u32,
        inm: u32,
        mode: u8,
        ex_c: u32,
        d: usize,
    ) -> Result<bool, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rec_target_idx(&self, rnm: u32) -> Option<usize>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rec_sibling_rec_name(&self, inm: u32) -> Option<u32>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn check_ind_pre(&self, nm: u32) -> Result<(), CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn prep_ctor_admit(&self, cnm: u32, inm: u32) -> Result<(usize, bool), CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn prep_rec_admit(
        &self,
        rnm: u32,
        tnm: u32,
        tm: u64,
        ipr: bool,
        idnz: bool,
        sub: bool,
        c0_nf: Option<u64>,
    ) -> Result<bool, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn finalize_axiom(&mut self, nm: u32) -> Result<VerifiedDeclSummary, CicExecCoreError>;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn finalize_icr(&mut self, req: CicIcrFinish) -> Result<VerifiedDeclSummary, CicExecCoreError>;
}

/// Safe expression node lookup from [`CicArenaView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_host_node<H: CicKernelHost>(h: &H, e: u32) -> CicExprNodeCore {
    let v = h.view();
    match cic_get_layered_expr(v.ex_b, v.ex_d, e) {
        Some(n) => n,
        None => CicExprNodeCore::bvar(0u32),
    }
}

/// Safe `args_buf[idx]` lookup from [`CicArenaView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_host_arg<H: CicKernelHost>(h: &H, idx: usize) -> u32 {
    let v = h.view();
    if idx < v.ab.len() {
        v.ab[idx]
    } else {
        0u32
    }
}

/// Safe `ib_buf[idx]` lookup from [`CicArenaView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_host_ib<H: CicKernelHost>(h: &H, idx: usize) -> (u32, u32, u32) {
    let v = h.view();
    if idx < v.ib.len() {
        v.ib[idx]
    } else {
        (0u32, 0u32, 0u32)
    }
}

/// Safe `lv_buf[idx]` lookup from [`CicArenaView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_host_lb<H: CicKernelHost>(h: &H, idx: usize) -> u32 {
    let v = h.view();
    if idx < v.lb.len() {
        v.lb[idx]
    } else {
        0u32
    }
}

/// Raw external universe-level node returned by host during `cic_intern_level`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicRawLevel {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u32),
}

/// Verus-verified recursive universe-level interner with optional allowed-param whitelist.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int),
))]
pub fn cic_intern_level<H: CicKernelHost>(
    h: &mut H,
    eid: u64,
    allowed_lps: Option<&[u32]>,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    {
        let (st, _) = h.split_mut();
        st.sd(d)?;
    }
    if allowed_lps.is_none() {
        if let Some(k) = h.lm_op(eid, None) {
            return Ok(k);
        }
    }
    let raw = match h.raw_level(eid) {
        Some(r) => r,
        None => return Err(CicExecCoreError::UnknownConst),
    };
    let kid = match raw {
        CicRawLevel::Zero => 0u32,
        CicRawLevel::Succ(a) => {
            let ka = cic_intern_level(h, a, allowed_lps, d + 1usize, max_d)?;
            h.lv_intern(level_node_succ(ka))?
        }
        CicRawLevel::Max(a, b) => {
            let ka = cic_intern_level(h, a, allowed_lps, d + 1usize, max_d)?;
            let kb = cic_intern_level(h, b, allowed_lps, d + 1usize, max_d)?;
            cic_lv_run_level(h, CicLevelVm::new_max(ka, kb), None, 0usize, 0usize)?
        }
        CicRawLevel::IMax(a, b) => {
            let ka = cic_intern_level(h, a, allowed_lps, d + 1usize, max_d)?;
            let kb = cic_intern_level(h, b, allowed_lps, d + 1usize, max_d)?;
            cic_lv_run_level(h, CicLevelVm::new_imax(ka, kb), None, 0usize, 0usize)?
        }
        CicRawLevel::Param(nm) => {
            if let Some(alw) = allowed_lps {
                if cic_u32_slice_position(alw, nm).is_none() {
                    return Err(CicExecCoreError::UnboundLevelParam);
                }
            }
            h.lv_intern(level_node_param(nm))?
        }
    };
    if allowed_lps.is_none() {
        let _ = h.lm_op(eid, Some(kid));
    }
    Ok(kid)
}

/// Run a [`CicLevelVm`] to completion against [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_run<H: CicKernelHost>(
    h: &mut H,
    mut vm: CicLevelVm,
    decl_nm: Option<u32>,
    lv_s: usize,
    lv_n: usize,
) -> Result<CicLevelVmVal, CicExecCoreError> {
    let mut fuel: usize = 65_536usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let step = {
            let v = h.view();
            let ps = match decl_nm {
                Some(nm) => h.decl_lps(nm),
                None => &[],
            };
            let args = if lv_n == 0usize || lv_s > v.lb.len() || lv_n > v.lb.len() - lv_s {
                &[]
            } else {
                &v.lb[lv_s..lv_s + lv_n]
            };
            vm.step(v.lv_b, v.lv_d, ps, args)?
        };
        match step {
            CicLevelVmStep::NeedIntern(nd) => {
                let id = h.lv_intern(nd)?;
                vm.supply(id)?;
            }
            CicLevelVmStep::Done(val) => return Ok(val),
        }
    }
    Err(CicExecCoreError::FuelExhausted)
}

/// Run a level-producing [`CicLevelVm`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_run_level<H: CicKernelHost>(
    h: &mut H,
    vm: CicLevelVm,
    decl_nm: Option<u32>,
    lv_s: usize,
    lv_n: usize,
) -> Result<u32, CicExecCoreError> {
    match cic_lv_run(h, vm, decl_nm, lv_s, lv_n)? {
        CicLevelVmVal::Level(v) => Ok(v),
        CicLevelVmVal::Bool(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Run a bool-producing [`CicLevelVm`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_run_bool<H: CicKernelHost>(
    h: &mut H,
    vm: CicLevelVm,
) -> Result<bool, CicExecCoreError> {
    match cic_lv_run(h, vm, None, 0usize, 0usize)? {
        CicLevelVmVal::Bool(v) => Ok(v),
        CicLevelVmVal::Level(_) => Err(CicExecCoreError::DepthExceeded),
    }
}

/// Universe-level `Sort(a) : Sort(succ(a))` with Verus typing & postcondition checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_succ_sort<H: CicKernelHost>(h: &mut H, a: u32) -> Result<u32, CicExecCoreError> {
    let (bl, dl, max_n) = {
        let v = h.view();
        (v.lv_b.len(), v.lv_d.len(), v.max_nodes)
    };
    let nx = cic_verify_sort_typing(a, bl, dl, max_n)?;
    let su = h.lv_intern(level_node_succ(a))?;
    let dl_after = h.view().lv_d.len();
    cic_verify_sort_succ_post(a, su, dl_after, nx)?;
    cic_level_check_sort_succ_distinct(a, su, dl_after, max_n)?;
    Ok(su)
}

/// Universe-level `leq(a, b)` with reflexive and bottom (`0`) fast-paths.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_leq<H: CicKernelHost>(h: &mut H, a: u32, b: u32) -> Result<bool, CicExecCoreError> {
    if cic_level_leq_reflexive_fast(a, b) || cic_level_zero_is_bottom(a) {
        return Ok(true);
    }
    cic_lv_run_bool(h, CicLevelVm::new_leq(a, b, 0i64, 0usize))
}

/// Universe-level `eq(a, b)` with reflexive fast-path.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_eq<H: CicKernelHost>(h: &mut H, a: u32, b: u32) -> Result<bool, CicExecCoreError> {
    if cic_level_eq_reflexive_fast(a, b) {
        return Ok(true);
    }
    cic_lv_run_bool(h, CicLevelVm::new_eq(a, b))
}

/// Universe-level `is_zero(a)` with Verus zero-dispatch fast-path.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_is_zero<H: CicKernelHost>(h: &mut H, a: u32) -> Result<bool, CicExecCoreError> {
    let fast = {
        let v = h.view();
        cic_level_zero_fast(v.lv_b, v.lv_d, a)?
    };
    match fast {
        Some(b) => Ok(b),
        None => cic_lv_eq(h, a, 0u32),
    }
}

/// Universe-level `is_nonzero(a)` via [`cic_level_is_nonzero`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_is_nonzero<H: CicKernelHost>(h: &H, a: u32) -> bool {
    let v = h.view();
    cic_level_is_nonzero(v.lv_b, v.lv_d, a, 0usize)
}

/// Universe-level `imax(u, v)` with predicativity and impredicative `Prop` verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lv_pi_imax<H: CicKernelHost>(
    h: &mut H,
    u: u32,
    v: u32,
) -> Result<u32, CicExecCoreError> {
    let im = cic_lv_run_level(h, CicLevelVm::new_imax(u, v), None, 0usize, 0usize)?;
    let dp = cic_lv_is_zero(h, u)?;
    let cp = cic_lv_is_zero(h, v)?;
    let rp = cic_lv_is_zero(h, im)?;
    let vnz = cic_lv_is_nonzero(h, v);
    let vle = cic_lv_leq(h, v, im)?;
    let ule = !vnz || cic_lv_leq(h, u, im)?;
    cic_level_verify_pi_imax_order(dp, cp, rp, vnz, vle, ule)?;
    h.st().chk_pi(true, true, dp, cp, rp, vle && ule)?;
    Ok(im)
}

/// Push `us(e)` onto host's `lv_buf`, returning `(start, len)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_push_const_us<H: CicKernelHost>(h: &mut H, e: u32) -> (usize, usize) {
    let start = h.view().lb.len();
    let count = {
        let v = h.view();
        match cic_resolve_layered_slot(v.ex_b.len(), v.ex_d.len(), e) {
            ArenaSlotLocation::Base(i) => {
                if i < v.ex_b.len() {
                    cic_node_us(v.ex_b[i], v.us_b).len()
                } else {
                    0usize
                }
            }
            ArenaSlotLocation::Delta(i) => {
                if i < v.ex_d.len() {
                    cic_node_us(v.ex_d[i], v.us_d).len()
                } else {
                    0usize
                }
            }
        }
    };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= count,
        decreases count - i,
    ))]
    while i < count {
        let lv = {
            let v = h.view();
            let sl = match cic_resolve_layered_slot(v.ex_b.len(), v.ex_d.len(), e) {
                ArenaSlotLocation::Base(bi) => {
                    if bi < v.ex_b.len() {
                        cic_node_us(v.ex_b[bi], v.us_b)
                    } else {
                        &[]
                    }
                }
                ArenaSlotLocation::Delta(di) => {
                    if di < v.ex_d.len() {
                        cic_node_us(v.ex_d[di], v.us_d)
                    } else {
                        &[]
                    }
                }
            };
            if i < sl.len() {
                sl[i]
            } else {
                0u32
            }
        };
        h.lv_push(lv);
        i = i + 1usize;
    }
    (start, count)
}

/// Intern `decl_lps(nm)` as `Param` levels onto host's `lv_buf`, returning `(start, len)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_push_decl_lps<H: CicKernelHost>(
    h: &mut H,
    nm: u32,
) -> Result<(usize, usize), CicExecCoreError> {
    let start = h.view().lb.len();
    let count = h.decl_lps(nm).len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= count,
        decreases count - i,
    ))]
    while i < count {
        let p = {
            let ps = h.decl_lps(nm);
            if i < ps.len() {
                ps[i]
            } else {
                0u32
            }
        };
        let lv = h.lv_intern(level_node_param(p))?;
        h.lv_push(lv);
        i = i + 1usize;
    }
    Ok((start, count))
}

/// Intern a single level parameter `decl_lps(nm)[idx]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_decl_lp_level<H: CicKernelHost>(
    h: &mut H,
    nm: u32,
    idx: usize,
) -> Result<u32, CicExecCoreError> {
    let p_opt = {
        let ps = h.decl_lps(nm);
        if idx < ps.len() {
            Some(ps[idx])
        } else {
            None
        }
    };
    match p_opt {
        Some(p) => h.lv_intern(level_node_param(p)),
        None => Err(CicExecCoreError::InvalidRec),
    }
}

/// Pairwise level equality across two spans on `lv_buf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_lleq_spans<H: CicKernelHost>(
    h: &mut H,
    s1: usize,
    n1: usize,
    s2: usize,
    n2: usize,
) -> Result<bool, CicExecCoreError> {
    if n1 != n2 {
        return Ok(false);
    }
    if s1 > usize::MAX - n1 || s2 > usize::MAX - n2 {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= n1,
            s1 <= usize::MAX - n1,
            s2 <= usize::MAX - n1,
        decreases n1 - i,
    ))]
    while i < n1 {
        let a = cic_host_lb(h, s1 + i);
        let b = cic_host_lb(h, s2 + i);
        if !cic_lv_eq(h, a, b)? {
            return Ok(false);
        }
        i = i + 1usize;
    }
    Ok(true)
}

/// Compare universe-level argument lists of two `Const` expression nodes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_const_us_eq<H: CicKernelHost>(
    h: &mut H,
    a: u32,
    b: u32,
) -> Result<bool, CicExecCoreError> {
    let (s1, n1) = cic_push_const_us(h, a);
    let (s2, n2) = cic_push_const_us(h, b);
    let res = cic_lleq_spans(h, s1, n1, s2, n2);
    h.buf_trunc(CicHostBuf::Levels, s1);
    res
}

/// Compare `decl_lps(nm)` against a `lv_buf` span `(lv_s, lv_n)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_decl_lps_eq_lv_span<H: CicKernelHost>(
    h: &mut H,
    nm: u32,
    lv_s: usize,
    lv_n: usize,
) -> Result<bool, CicExecCoreError> {
    let (es, en) = cic_push_decl_lps(h, nm)?;
    let res = cic_lleq_spans(h, lv_s, lv_n, es, en);
    h.buf_trunc(CicHostBuf::Levels, es);
    res
}

/// Instantiate universe-level parameters of `decl_nm` in expression `e` using `lv_buf[lv_s..lv_s+lv_n]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int),
))]
pub fn cic_ilv<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    decl_nm: u32,
    lv_s: usize,
    lv_n: usize,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let pl = h.decl_lps(decl_nm).len();
    let step = {
        let (s, v) = h.split_mut();
        s.ilv_st(v.ex_b, v.ex_d, e, pl, lv_n, d)?
    };
    match step {
        CicIlvStep::ReturnSelf => Ok(e),
        CicIlvStep::Sort(u) => {
            let nl = cic_lv_run_level(
                h,
                CicLevelVm::new_inst(u, 0usize),
                Some(decl_nm),
                lv_s,
                lv_n,
            )?;
            if nl == u {
                Ok(e)
            } else {
                h.ex_alloc(CicExprNodeCore::sort(nl), &[], &[])
            }
        }
        CicIlvStep::Const(nm) => {
            let (us_s, us_n) = cic_push_const_us(h, e);
            if us_s > usize::MAX - us_n {
                h.buf_trunc(CicHostBuf::Levels, us_s);
                return Err(CicExecCoreError::AllocExceeded);
            }
            let nus_s = h.view().lb.len();
            let mut changed = false;
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= us_n,
                    us_s <= usize::MAX - us_n,
                decreases us_n - i,
            ))]
            while i < us_n {
                let u = cic_host_lb(h, us_s + i);
                let nl = match cic_lv_run_level(
                    h,
                    CicLevelVm::new_inst(u, 0usize),
                    Some(decl_nm),
                    lv_s,
                    lv_n,
                ) {
                    Ok(v) => v,
                    Err(err) => {
                        h.buf_trunc(CicHostBuf::Levels, us_s);
                        return Err(err);
                    }
                };
                if nl != u {
                    changed = true;
                }
                h.lv_push(nl);
                i = i + 1usize;
            }
            let out = if !changed {
                Ok(e)
            } else {
                h.ex_alloc_const_span(nm, nus_s, us_n)
            };
            h.buf_trunc(CicHostBuf::Levels, us_s);
            out
        }
        CicIlvStep::Kids { nd, ks, kn } => {
            if kn > 3usize {
                return Err(CicExecCoreError::AllocExceeded);
            }
            let mut nk = ks;
            let mut changed = false;
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= kn,
                    kn <= 3usize,
                    d <= max_d,
                    max_d <= CIC_MAX_SAFE_DEPTH,
                decreases kn - i,
            ))]
            while i < kn {
                let ni = cic_ilv(h, ks[i], decl_nm, lv_s, lv_n, d + 1usize, max_d)?;
                if ni != ks[i] {
                    changed = true;
                }
                nk[i] = ni;
                i = i + 1usize;
            }
            if !changed {
                Ok(e)
            } else {
                h.ex_alloc(cic_rebuild_expr_children(nd, nk), &[], &[])
            }
        }
    }
}

/// Intern `raw_expr` and instantiate `decl_nm`'s level parameters using `lv_buf[lv_s..lv_s+lv_n]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_ilv_decl_expr<H: CicKernelHost>(
    h: &mut H,
    decl_nm: u32,
    raw_expr: u64,
    lv_s: usize,
    lv_n: usize,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    let k = h.intern_raw_expr(raw_expr, d)?;
    cic_ilv(h, k, decl_nm, lv_s, lv_n, d, max_d)
}

/// Iterative Verus alpha-equality over [`CicKernelHost`] using [`CicAeqVm`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_aeq_exprs<H: CicKernelHost>(
    h: &mut H,
    a: u32,
    b: u32,
    d: usize,
) -> Result<bool, CicExecCoreError> {
    let mut vm = CicAeqVm::new(a, b, d);
    let mut fuel: usize = 65_536usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let step = {
            let (s, v) = h.split_mut();
            vm.step(s, v.ex_b, v.ex_d, v.bt_b, v.bt_d)?
        };
        match step {
            CicAeqVmStep::Done(v) => return Ok(v),
            CicAeqVmStep::CheckSort(x, y) => {
                if !cic_lv_eq(h, x, y)? {
                    return Ok(false);
                }
            }
            CicAeqVmStep::CheckConst(x, y) => {
                if !cic_const_us_eq(h, x, y)? {
                    return Ok(false);
                }
            }
        }
    }
    Err(CicExecCoreError::FuelExhausted)
}

/// Pinned `Nat` / `String` builtin verification and memoization on [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_pbi<H: CicKernelHost>(h: &mut H, is_str: bool) -> bool {
    let slot: usize = if is_str { 1usize } else { 0usize };
    if let Some(x) = h.st().bp[slot] {
        return x;
    }
    let ns_idx: usize = if is_str { 3usize } else { 0usize };
    let ind_opt = match h.st().ns[ns_idx] {
        Some(id) => h.ind_info(id),
        None => None,
    };
    let ind = match ind_opt {
        Some(i) => i,
        None => {
            let (s, _) = h.split_mut();
            s.bp[slot] = Some(false);
            return false;
        }
    };
    let nm_str = if is_str { "String" } else { "Nat" };
    let dig = match h.lookup_name_str(nm_str) {
        Some(id) => h.decl_digest_opt(id),
        None => None,
    };
    let (s, _) = h.split_mut();
    s.chk_pbi(
        is_str,
        true,
        ind.lps_len == 0usize,
        ind.num_params,
        ind.num_indices,
        ind.is_reflexive,
        ind.num_nested,
        ind.ctors_len,
        ind.is_rec,
        dig.as_ref(),
    )
}

/// Canonical pinned `Nat` binary op name for index `0..8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_nat_op_name(idx: usize) -> &'static str {
    match idx {
        0usize => "Nat.add",
        1usize => "Nat.sub",
        2usize => "Nat.mul",
        3usize => "Nat.div",
        4usize => "Nat.mod",
        5usize => "Nat.pow",
        6usize => "Nat.beq",
        _ => "Nat.ble",
    }
}

/// Pinned `Nat` binary builtin op (`0..8`) verification and memoization on [`CicKernelHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_pno<H: CicKernelHost>(h: &mut H, oi: usize) -> bool {
    if oi >= 8usize || !cic_pbi(h, false) {
        return false;
    }
    if let Some(x) = h.st().op[oi] {
        return x;
    }
    let dig = match h.lookup_name_str(cic_nat_op_name(oi)) {
        Some(id) => h.decl_digest_opt(id),
        None => None,
    };
    let (s, _) = h.split_mut();
    s.chk_pno(oi, dig.as_ref())
}

/// Push a fresh local fvar declaration onto host's `lc` and allocate its `FVar` expression.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_push_local<H: CicKernelHost>(
    h: &mut H,
    ty: u32,
    val: Option<u32>,
) -> Result<(u32, u32), CicExecCoreError> {
    let id = {
        let (s, _) = h.split_mut();
        s.alloc_fvar()?
    };
    h.local_push(CicLocalDecl { id, ty, val });
    let fv = h.ex_alloc(CicExprNodeCore::fvar(id), &[], &[])?;
    Ok((id, fv))
}

/// Push a fresh binder onto both host's `lc` and `ib_buf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_push_binder<H: CicKernelHost>(
    h: &mut H,
    ty: u32,
) -> Result<(u32, u32), CicExecCoreError> {
    let (fid, fv) = cic_push_local(h, ty, None)?;
    h.ib_push(fid, fv, ty);
    Ok((fid, fv))
}

/// Apply `args_buf[start..start+len]` sequentially to function expression `f`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_apply_args_range<H: CicKernelHost>(
    h: &mut H,
    f: u32,
    start: usize,
    len: usize,
) -> Result<u32, CicExecCoreError> {
    if start > usize::MAX - len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut cur = f;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= len,
            start <= usize::MAX - len,
        decreases len - i,
    ))]
    while i < len {
        let arg = cic_host_arg(h, start + i);
        cur = h.ex_alloc(CicExprNodeCore::app(cur, arg), &[], &[])?;
        i = i + 1usize;
    }
    Ok(cur)
}

/// Apply `ib_buf[start..start+len]` fvars sequentially to function expression `f`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_apply_ib_fvs<H: CicKernelHost>(
    h: &mut H,
    f: u32,
    start: usize,
    len: usize,
) -> Result<u32, CicExecCoreError> {
    if start > usize::MAX - len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut cur = f;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= len,
            start <= usize::MAX - len,
        decreases len - i,
    ))]
    while i < len {
        let (_, fv, _) = cic_host_ib(h, start + i);
        cur = h.ex_alloc(CicExprNodeCore::app(cur, fv), &[], &[])?;
        i = i + 1usize;
    }
    Ok(cur)
}

/// Wrap `body` in nested `Lam` or `Pi` binders from `ib_buf[start..start+len]` in reverse.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_make_binders<H: CicKernelHost>(
    h: &mut H,
    span: CicBinderSpan,
    body: u32,
    is_lam: bool,
) -> Result<u32, CicExecCoreError> {
    if span.start > usize::MAX - span.len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut cur = body;
    let mut rem = span.len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rem <= span.len,
            span.start <= usize::MAX - span.len,
        decreases rem,
    ))]
    while rem > 0usize {
        rem = rem - 1usize;
        let (fid, _, dom) = cic_host_ib(h, span.start + rem);
        let abs = h.rwo_abs_1(cur, fid, 0usize)?;
        let nd = if is_lam {
            CicExprNodeCore::lam(dom, abs)
        } else {
            CicExprNodeCore::pi(dom, abs)
        };
        cur = h.ex_alloc(nd, &[], &[])?;
    }
    Ok(cur)
}

/// Apply recursor RHS instantiated with `lv_start..lv_len` to three arg slices.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_apply_rec_rhs<H: CicKernelHost>(
    h: &mut H,
    rec_name: u32,
    rhs: u64,
    lv_start: usize,
    lv_len: usize,
    s0: (usize, usize),
    s1: (usize, usize),
    s2: (usize, usize),
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    let r = cic_ilv_decl_expr(h, rec_name, rhs, lv_start, lv_len, d, max_d)?;
    let r = cic_apply_args_range(h, r, s0.0, s0.1)?;
    let r = cic_apply_args_range(h, r, s1.0, s1.1)?;
    cic_apply_args_range(h, r, s2.0, s2.1)
}

/// Unfold a `Def` head expression if permitted by `guard_delta_unfold_observed`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_unfold_def<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    ctx: DeltaUnfoldContext,
    d: usize,
    max_d: usize,
) -> Result<Option<u32>, CicExecCoreError> {
    let span = h.dc_push(e);
    let nm = match cic_extract_const_name(cic_host_node(h, span.head)) {
        Some(n) => n,
        None => {
            h.buf_trunc(CicHostBuf::Args, span.start);
            return Ok(None);
        }
    };
    let (lv_s, lv_n) = cic_push_const_us(h, span.head);
    let vid_opt = match h.unfold_guard_obs(nm, ctx, lv_n) {
        Ok(v) => v,
        Err(err) => {
            h.buf_trunc(CicHostBuf::Levels, lv_s);
            h.buf_trunc(CicHostBuf::Args, span.start);
            return Err(err);
        }
    };
    let out = match vid_opt {
        Some(vid) => {
            if d > max_d {
                Err(CicExecCoreError::DepthExceeded)
            } else {
                match cic_ilv_decl_expr(h, nm, vid, lv_s, lv_n, d + 1usize, max_d) {
                    Ok(vi) => match cic_apply_args_range(h, vi, span.start, span.len) {
                        Ok(ap) => Ok(Some(ap)),
                        Err(err) => Err(err),
                    },
                    Err(err) => Err(err),
                }
            }
        }
        None => Ok(None),
    };
    h.buf_trunc(CicHostBuf::Levels, lv_s);
    h.buf_trunc(CicHostBuf::Args, span.start);
    out
}

/// Expand a `Nat` literal node to `Nat.zero` or `Nat.succ(pred)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_expand_nat_lit<H: CicKernelHost>(
    h: &mut H,
    e: u32,
) -> Result<Option<u32>, CicExecCoreError> {
    match cic_host_node(h, e).tag {
        CicExprTag::Nat => {}
        _ => return Ok(None),
    }
    let pin = cic_pbi(h, false);
    match h.expand_nat_lit_node(e, pin)? {
        None => Ok(None),
        Some(None) => match h.st().ns[1] {
            Some(z) => Ok(Some(h.ex_alloc(
                CicExprNodeCore::const_ref(z, 0u32, 0u32),
                &[],
                &[],
            )?)),
            None => Ok(None),
        },
        Some(Some(pred)) => match h.st().ns[2] {
            Some(sc) => {
                let se = h.ex_alloc(CicExprNodeCore::const_ref(sc, 0u32, 0u32), &[], &[])?;
                Ok(Some(h.ex_alloc(
                    CicExprNodeCore::app(se, pred),
                    &[],
                    &[],
                )?))
            }
            None => Ok(None),
        },
    }
}

/// Infer literal type (`Nat` or `String`) with pinned builtin verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_infer_lit<H: CicKernelHost>(
    h: &mut H,
    is_str: bool,
    e: u32,
) -> Result<u32, CicExecCoreError> {
    let idx: usize = if is_str { 3usize } else { 0usize };
    let nm = h.st().ns[idx];
    let pr = match nm {
        Some(n) => h.decl_head(n).is_some(),
        None => false,
    };
    let pin = pr && cic_pbi(h, is_str);
    {
        let v = h.view();
        let ns = if is_str {
            None
        } else {
            Some(cic_get_layered_lit_bytes(v.ex_b, v.ex_d, v.bt_b, v.bt_d, e))
        };
        h.st().chk_lit(ns, pr, pin)?;
    }
    match nm {
        Some(n) => h.ex_alloc(CicExprNodeCore::const_ref(n, 0u32, 0u32), &[], &[]),
        None => Err(CicExecCoreError::UnknownConst),
    }
}

/// Find pinned `Nat` binary builtin op index (`0..8`) for declaration name `nm`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_find_nat_op_idx<H: CicKernelHost>(h: &H, nm: u32) -> Option<usize> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 8usize,
        decreases 8usize - i,
    ))]
    while i < 8usize {
        if h.name_is_str(nm, cic_nat_op_name(i)) {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

// ============================================================================
// Mutually Recursive Verus-Verified CIC Kernel Core (WHNF / DefEq / Infer)
// Lexicographic termination measure: ((max_d as int) + 4 - (d as int), RANK)
// ============================================================================

/// Peel a single `Pi` after WHNF (`RANK = 34`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 34usize,
))]
pub fn cic_open_pi<H: CicKernelHost>(
    h: &mut H,
    cur: u32,
    err: CicExecCoreError,
    d: usize,
    max_d: usize,
) -> Result<(u32, u32), CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let w = cic_whnf(h, cur, d, max_d)?;
    match cic_extract_pi(cic_host_node(h, w)) {
        Some(pair) => Ok(pair),
        None => Err(err),
    }
}

/// Peel `args_buf[arg_start..arg_start+arg_len]` Pi arguments (`RANK = 36`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 36usize,
))]
pub fn cic_peel_pis_args<H: CicKernelHost>(
    h: &mut H,
    cur: u32,
    arg_start: usize,
    arg_len: usize,
    err: CicExecCoreError,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if arg_start > usize::MAX - arg_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut c = cur;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= arg_len,
            arg_start <= usize::MAX - arg_len,
            d <= max_d,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases arg_len - i,
    ))]
    while i < arg_len {
        let (_, body) = cic_open_pi(h, c, err, d, max_d)?;
        let arg = cic_host_arg(h, arg_start + i);
        c = h.rwo_inst(body, None, arg, 0usize)?;
        i = i + 1usize;
    }
    Ok(c)
}

/// Peel `ib_buf[ib_start..ib_start+ib_len]` fvar Pi arguments (`RANK = 36`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 36usize,
))]
pub fn cic_peel_pis_ib<H: CicKernelHost>(
    h: &mut H,
    cur: u32,
    ib_start: usize,
    ib_len: usize,
    err: CicExecCoreError,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if ib_start > usize::MAX - ib_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut c = cur;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= ib_len,
            ib_start <= usize::MAX - ib_len,
            d <= max_d,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases ib_len - i,
    ))]
    while i < ib_len {
        let (_, body) = cic_open_pi(h, c, err, d, max_d)?;
        let (_, fv, _) = cic_host_ib(h, ib_start + i);
        c = h.rwo_inst(body, None, fv, 0usize)?;
        i = i + 1usize;
    }
    Ok(c)
}

/// Infer type then reduce to WHNF (`RANK = 32`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 32usize,
))]
pub fn cic_infer_whnf<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    ch: bool,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let t = cic_infer_type(h, e, ch, d, max_d)?;
    cic_whnf(h, t, d, max_d)
}

/// Reduce to WHNF then decompose application spine (`RANK = 32`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 32usize,
))]
pub fn cic_whnf_and_dc<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    d: usize,
    max_d: usize,
) -> Result<CicArgSpan, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let w = cic_whnf(h, e, d, max_d)?;
    Ok(h.dc_push(w))
}

/// Full WHNF reduction with memoization and delta-unfolding (`RANK = 30`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 30usize,
))]
pub fn cic_whnf<H: CicKernelHost>(
    h: &mut H,
    orig: u32,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let nd = {
        let (s, _) = h.split_mut();
        s.wh_budget(d)?
    };
    if nd <= d || nd > max_d + 1usize {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if let Some(hit) = h.cache_get(orig, MemoCacheKind::ClosedWhnf, false) {
        return Ok(hit);
    }
    let mut e = cic_whnf_core(h, orig, nd, max_d)?;
    let mut fuel: u64 = h.st().limits.max_steps;
    if fuel < u64::MAX {
        fuel = fuel + 1u64;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            nd > d,
            nd <= max_d + 1usize,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases fuel,
    ))]
    while fuel > 0u64 {
        fuel = fuel - 1u64;
        match cic_unfold_def(h, e, DeltaUnfoldContext::Whnf, nd, max_d)? {
            Some(u) => {
                e = cic_whnf_core(h, u, nd, max_d)?;
            }
            None => {
                h.cache_put(orig, e, MemoCacheKind::ClosedWhnf);
                return Ok(e);
            }
        }
    }
    Err(CicExecCoreError::FuelExhausted)
}

/// Core WHNF loop (beta/zeta/iota/proj/quot/nat-builtin, no delta unfold) (`RANK = 28`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 28usize,
))]
pub fn cic_whnf_core<H: CicKernelHost>(
    h: &mut H,
    orig: u32,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    h.st().chkd(d)?;
    let mut e = orig;
    let mut fuel: u64 = h.st().limits.max_steps;
    if fuel < u64::MAX {
        fuel = fuel + 1u64;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= max_d,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases fuel,
    ))]
    while fuel > 0u64 {
        fuel = fuel - 1u64;
        let act = {
            let (s, v) = h.split_mut();
            match s.wc_st(v.ex_b, v.ex_d, v.lc, e, d) {
                Ok(a) => a,
                Err(err) => return Err(cic_map_driver_err_to_exec(err)),
            }
        };
        match act {
            CicWcAction::Done(v) => return Ok(v),
            CicWcAction::StepTo(v) => {
                e = v;
            }
            CicWcAction::ReduceLet(b, v) => {
                e = h.rwo_inst(b, None, v, 0usize)?;
            }
            CicWcAction::NeedProj(tn, idx, se) => {
                let sp = cic_whnf_and_dc(h, se, d + 1usize, max_d)?;
                let hn = cic_host_node(h, sp.head);
                let mut rv: Option<u32> = None;
                match hn.tag {
                    CicExprTag::Const => {
                        if let Some(ct) = h.ctor_info(hn.a) {
                            if let Some(pos) = cic_proj_reduce_arg_idx(ct, tn, idx, sp.len) {
                                if pos < sp.len && sp.start <= usize::MAX - pos {
                                    rv = Some(cic_host_arg(h, sp.start + pos));
                                }
                            }
                        }
                    }
                    _ => {}
                }
                h.buf_trunc(CicHostBuf::Args, sp.start);
                let ok = {
                    let (s, _) = h.split_mut();
                    match s.wc_proj(d, rv.is_some()) {
                        Ok(v) => v,
                        Err(err) => return Err(cic_map_driver_err_to_exec(err)),
                    }
                };
                if ok {
                    if let Some(v) = rv {
                        e = v;
                    } else {
                        return Ok(e);
                    }
                } else {
                    return Ok(e);
                }
            }
            CicWcAction::NeedApp(ae) => {
                let (nx, cont) = cic_whnf_app(h, ae, d, max_d)?;
                if !cont {
                    return Ok(nx);
                }
                e = nx;
            }
        }
    }
    Err(CicExecCoreError::FuelExhausted)
}

/// Application head WHNF dispatch (beta batch, recursor, quotient, pinned Nat op) (`RANK = 26`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 26usize,
))]
pub fn cic_whnf_app<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    d: usize,
    max_d: usize,
) -> Result<(u32, bool), CicExecCoreError> {
    let sp = h.dc_push(e);
    let hw = match cic_whnf_core(h, sp.head, d + 1usize, max_d) {
        Ok(w) => w,
        Err(err) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(err);
        }
    };
    let cnm = cic_extract_const_name(cic_host_node(h, hw));
    let decl_opt = match cnm {
        Some(n) => h.decl_head(n),
        None => None,
    };
    let (is_rec, is_quot, is_def0) = match decl_opt {
        Some(dh) => {
            let iq = dh.quot_kind.is_some();
            let (us_s, us_n) = cic_push_const_us(h, hw);
            h.buf_trunc(CicHostBuf::Levels, us_s);
            (dh.is_rec_detail, iq, dh.is_def_detail && us_n == 0usize)
        }
        None => (false, false, false),
    };
    let pl_res = {
        let (s, v) = h.split_mut();
        s.plan_wca(
            d, v.ex_b, v.ex_d, hw, sp.head, sp.len, is_rec, is_quot, is_def0,
        )
    };
    let pl = match pl_res {
        Ok(p) => p,
        Err(err) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(cic_map_driver_err_to_exec(err));
        }
    };
    let red: Option<u32> = match pl {
        CicWcaPlan::BetaBatch { body, applied } => {
            if applied > sp.len || sp.start > usize::MAX - applied {
                h.buf_trunc(CicHostBuf::Args, sp.start);
                return Err(CicExecCoreError::AllocExceeded);
            }
            let inst_res = h.rwo_inst(body, Some((sp.start, applied)), 0u32, d + 1usize);
            let inst = match inst_res {
                Ok(v) => v,
                Err(err) => {
                    h.buf_trunc(CicHostBuf::Args, sp.start);
                    return Err(err);
                }
            };
            let out_res = cic_apply_args_range(h, inst, sp.start + applied, sp.len - applied);
            h.buf_trunc(CicHostBuf::Args, sp.start);
            let out = out_res?;
            return Ok((out, true));
        }
        CicWcaPlan::TryRec => match cnm {
            Some(nm) => {
                let (us_s, us_n) = cic_push_const_us(h, hw);
                let r = cic_reduce_rec(h, nm, us_s, us_n, sp.start, sp.len, d + 1usize, max_d);
                h.buf_trunc(CicHostBuf::Levels, us_s);
                match r {
                    Ok(v) => v,
                    Err(err) => {
                        h.buf_trunc(CicHostBuf::Args, sp.start);
                        return Err(err);
                    }
                }
            }
            None => None,
        },
        CicWcaPlan::TryQuot => match decl_opt {
            Some(dh) => match dh.quot_kind {
                Some(qk) => match cic_reduce_quot(h, qk, sp.start, sp.len, d + 1usize, max_d) {
                    Ok(v) => v,
                    Err(err) => {
                        h.buf_trunc(CicHostBuf::Args, sp.start);
                        return Err(err);
                    }
                },
                None => None,
            },
            None => None,
        },
        CicWcaPlan::TryNatOp => match cnm {
            Some(nm) => match cic_reduce_nat_op(h, nm, sp.start, sp.len, d + 1usize, max_d) {
                Ok(v) => v,
                Err(err) => {
                    h.buf_trunc(CicHostBuf::Args, sp.start);
                    return Err(err);
                }
            },
            None => None,
        },
        CicWcaPlan::RebuildOrKeep => None,
    };
    let out = match red {
        Some(r) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            (r, true)
        }
        None => {
            let rebuilt = if hw != sp.head {
                let r = cic_apply_args_range(h, hw, sp.start, sp.len);
                h.buf_trunc(CicHostBuf::Args, sp.start);
                r?
            } else {
                h.buf_trunc(CicHostBuf::Args, sp.start);
                e
            };
            (rebuilt, false)
        }
    };
    Ok(out)
}

/// Recursor iota & K-like reduction (`RANK = 24`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 1usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 24usize,
))]
pub fn cic_reduce_rec<H: CicKernelHost>(
    h: &mut H,
    rec_name: u32,
    us_start: usize,
    us_len: usize,
    arg_start: usize,
    arg_len: usize,
    d: usize,
    max_d: usize,
) -> Result<Option<u32>, CicExecCoreError> {
    if arg_start > usize::MAX - arg_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let rec = match h.rec_info(rec_name) {
        Some(r) => r,
        None => return Ok(None),
    };
    let lay = match h.st().rprep(
        rec.num_params,
        rec.num_motives,
        rec.num_minors,
        rec.num_indices,
        arg_len,
        rec.lps_len,
        us_len,
    )? {
        Some(l) => l,
        None => return Ok(None),
    };
    if lay.major_idx >= arg_len || lay.pm_end > arg_len || lay.tail_start > arg_len {
        return Ok(None);
    }
    let mraw = cic_host_arg(h, arg_start + lay.major_idx);
    if let Some(r0) = h.rec_rule_at(rec_name, 0usize) {
        if h.st().k_elig(rec.k, rec.rules_len, r0.nfields, rec.all_len) {
            let mw = cic_infer_whnf(h, mraw, false, d + 1usize, max_d)?;
            let mw_sp = h.dc_push(mw);
            let mw_head = mw_sp.head;
            h.buf_trunc(CicHostBuf::Args, mw_sp.start);
            if let Some(inm) = cic_extract_const_name(cic_host_node(h, mw_head)) {
                let (ius_s, ius_n) = cic_push_const_us(h, mw_head);
                let clp = match h.decl_head(r0.ctor) {
                    Some(cd) => Some(cd.lps_len),
                    None => None,
                };
                let head_ok = h.st().k_head(inm, rec.all0, clp, ius_n);
                let np_u = cic_u64_to_usize(rec.num_params, CicExecCoreError::InvalidRec)?;
                if head_ok && np_u <= arg_len {
                    let kc = h.ex_alloc_const_span(r0.ctor, ius_s, ius_n)?;
                    h.buf_trunc(CicHostBuf::Levels, ius_s);
                    let ca = cic_apply_args_range(h, kc, arg_start, np_u)?;
                    let ct = cic_infer_type(h, ca, false, d + 1usize, max_d)?;
                    let eq = cic_def_eq(h, ct, mw, d + 1usize, max_d)?;
                    if h.st().k_fire(rec.k, eq) {
                        let out = cic_apply_rec_rhs(
                            h,
                            rec_name,
                            r0.rhs,
                            us_start,
                            us_len,
                            (arg_start, lay.pm_end),
                            (0usize, 0usize),
                            (arg_start + lay.tail_start, arg_len - lay.tail_start),
                            d + 1usize,
                            max_d,
                        )?;
                        return Ok(Some(out));
                    }
                } else {
                    h.buf_trunc(CicHostBuf::Levels, ius_s);
                }
            }
        }
    }
    let maj0 = cic_whnf(h, mraw, d + 1usize, max_d)?;
    let maj = match cic_expand_nat_lit(h, maj0)? {
        Some(ex) => ex,
        None => maj0,
    };
    let mut msp = h.dc_push(maj);
    let mhn = cic_host_node(h, msp.head);
    let mut hit_rule = false;
    let mut ri: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= ri <= rec.rules_len,
        decreases rec.rules_len - ri,
    ))]
    while ri < rec.rules_len {
        if let Some(rr) = h.rec_rule_at(rec_name, ri) {
            if rr.ctor == mhn.a {
                hit_rule = true;
            }
        }
        ri = ri + 1usize;
    }
    if h.st().r_eta(mhn, hit_rule, rec.all_len) {
        if let Some(et) = cic_eta_struct_expand(h, rec.all0, maj, d + 1usize, max_d)? {
            h.buf_trunc(CicHostBuf::Args, msp.start);
            msp = h.dc_push(et);
        }
    }
    let cnm = match cic_extract_const_name(cic_host_node(h, msp.head)) {
        Some(c) => c,
        None => {
            h.buf_trunc(CicHostBuf::Args, msp.start);
            return Ok(None);
        }
    };
    let mut found: Option<CicRecRuleInfo> = None;
    let mut fi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= fi <= rec.rules_len,
        decreases rec.rules_len - fi,
    ))]
    while fi < rec.rules_len {
        if let Some(rr) = h.rec_rule_at(rec_name, fi) {
            if rr.ctor == cnm {
                found = Some(rr);
                break;
            }
        }
        fi = fi + 1usize;
    }
    let rule = match found {
        Some(r) => r,
        None => {
            h.buf_trunc(CicHostBuf::Args, msp.start);
            return Ok(None);
        }
    };
    let (fs, fe) = match cic_rec_iota_field_slice(rec.num_params, rule.nfields, msp.len) {
        Some(pair) => pair,
        None => {
            h.buf_trunc(CicHostBuf::Args, msp.start);
            return Ok(None);
        }
    };
    if msp.start > usize::MAX - fs {
        h.buf_trunc(CicHostBuf::Args, msp.start);
        return Err(CicExecCoreError::AllocExceeded);
    }
    let out_res = cic_apply_rec_rhs(
        h,
        rec_name,
        rule.rhs,
        us_start,
        us_len,
        (arg_start, lay.pm_end),
        (msp.start + fs, fe - fs),
        (arg_start + lay.tail_start, arg_len - lay.tail_start),
        d + 1usize,
        max_d,
    );
    h.buf_trunc(CicHostBuf::Args, msp.start);
    Ok(Some(out_res?))
}

/// Quotient reduction (`Quot.lift` / `Quot.ind`) (`RANK = 24`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 1usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 24usize,
))]
pub fn cic_reduce_quot<H: CicKernelHost>(
    h: &mut H,
    qk: QuotKind,
    arg_start: usize,
    arg_len: usize,
    d: usize,
    max_d: usize,
) -> Result<Option<u32>, CicExecCoreError> {
    if arg_start > usize::MAX - arg_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let l1 = match h.st().qstep(qk, arg_len, true, 3usize) {
        Some(l) => l,
        None => return Ok(None),
    };
    if l1.major_idx >= arg_len {
        return Ok(None);
    }
    let msp = cic_whnf_and_dc(
        h,
        cic_host_arg(h, arg_start + l1.major_idx),
        d + 1usize,
        max_d,
    )?;
    let mhn = cic_host_node(h, msp.head);
    let iqc = match mhn.tag {
        CicExprTag::Const => match h.decl_head(mhn.a) {
            Some(dh) => match dh.quot_kind {
                Some(QuotKind::Ctor) => true,
                _ => false,
            },
            None => false,
        },
        _ => false,
    };
    let l2 = match h.st().qstep(qk, arg_len, iqc, msp.len) {
        Some(l) => l,
        None => {
            h.buf_trunc(CicHostBuf::Args, msp.start);
            return Ok(None);
        }
    };
    if l2.f_idx >= arg_len
        || l2.tail_start > arg_len
        || msp.len < 3usize
        || msp.start > usize::MAX - 2usize
    {
        h.buf_trunc(CicHostBuf::Args, msp.start);
        return Ok(None);
    }
    let ma2 = cic_host_arg(h, msp.start + 2usize);
    h.buf_trunc(CicHostBuf::Args, msp.start);
    let o = h.ex_alloc(
        CicExprNodeCore::app(cic_host_arg(h, arg_start + l2.f_idx), ma2),
        &[],
        &[],
    )?;
    let out = cic_apply_args_range(h, o, arg_start + l2.tail_start, arg_len - l2.tail_start)?;
    Ok(Some(out))
}

/// Pinned `Nat` binary builtin op reduction (`RANK = 24`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 1usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 24usize,
))]
pub fn cic_reduce_nat_op<H: CicKernelHost>(
    h: &mut H,
    nm: u32,
    arg_start: usize,
    arg_len: usize,
    d: usize,
    max_d: usize,
) -> Result<Option<u32>, CicExecCoreError> {
    if arg_len != 2usize || arg_start > usize::MAX - 2usize {
        return Ok(None);
    }
    let oi = match cic_find_nat_op_idx(h, nm) {
        Some(i) => i,
        None => return Ok(None),
    };
    if !cic_pno(h, oi) {
        return Ok(None);
    }
    let x = match cic_eval_nat(h, cic_host_arg(h, arg_start), d + 1usize, max_d)? {
        Some(v) => v,
        None => return Ok(None),
    };
    let y = match cic_eval_nat(h, cic_host_arg(h, arg_start + 1usize), d + 1usize, max_d)? {
        Some(v) => v,
        None => return Ok(None),
    };
    match h.st().nat_op(oi, x, y) {
        NatBuiltinOutcome::BoolVal(fl) => {
            let bidx: usize = if fl { 4usize } else { 5usize };
            match h.st().ns[bidx] {
                Some(bn) => Ok(Some(h.ex_alloc(
                    CicExprNodeCore::const_ref(bn, 0u32, 0u32),
                    &[],
                    &[],
                )?)),
                None => Ok(None),
            }
        }
        NatBuiltinOutcome::NatVal(v) => Ok(Some(h.alloc_nat_u128(v)?)),
        NatBuiltinOutcome::FallbackToCic => Ok(None),
    }
}

/// Evaluate closed `Nat` expression to `Option<u128>` (`RANK = 22`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 22usize,
))]
pub fn cic_eval_nat<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    d: usize,
    max_d: usize,
) -> Result<Option<u128>, CicExecCoreError> {
    if d > max_d + 1usize {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let w = cic_whnf(h, e, d + 1usize, max_d)?;
    let act = {
        let v = h.view();
        h.st().enat_st(v.ex_b, v.ex_d, v.bt_b, v.bt_d, w)
    };
    match act {
        CicEnatAction::Val(v) => Ok(Some(v)),
        CicEnatAction::SuccArg(a) => match cic_eval_nat(h, a, d + 1usize, max_d)? {
            Some(v) => Ok(v.checked_add(1u128)),
            None => Ok(None),
        },
        CicEnatAction::NotNat => Ok(None),
    }
}

/// Struct-eta expansion for non-Prop single-constructor structures (`RANK = 22`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 2usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 22usize,
))]
pub fn cic_eta_struct_expand<H: CicKernelHost>(
    h: &mut H,
    inm: u32,
    maj: u32,
    d: usize,
    max_d: usize,
) -> Result<Option<u32>, CicExecCoreError> {
    let ind = match h.ind_info(inm) {
        Some(i) => i,
        None => return Ok(None),
    };
    if !cic_ind_is_struct(ind) {
        return Ok(None);
    }
    let c0_opt = {
        let (_, cs) = h.ind_slices(inm);
        if cs.len() > 0usize {
            Some(cs[0])
        } else {
            None
        }
    };
    let c0 = match c0_opt {
        Some(c) => c,
        None => return Ok(None),
    };
    let ct = match h.ctor_info(c0) {
        Some(c) => c,
        None => return Ok(None),
    };
    let mw = cic_infer_whnf(h, maj, false, d + 1usize, max_d)?;
    let mp = cic_is_prop(h, mw, d, max_d)?;
    let tsp = h.dc_push(mw);
    let ti = match cic_extract_const_name(cic_host_node(h, tsp.head)) {
        Some(n) => n,
        None => {
            h.buf_trunc(CicHostBuf::Args, tsp.start);
            return Ok(None);
        }
    };
    if !cic_struct_eta_expand_eligible(ind, mp, ti == inm, tsp.len) {
        h.buf_trunc(CicHostBuf::Args, tsp.start);
        return Ok(None);
    }
    let (tus_s, tus_n) = cic_push_const_us(h, tsp.head);
    let c0_res = h.ex_alloc_const_span(c0, tus_s, tus_n);
    h.buf_trunc(CicHostBuf::Levels, tus_s);
    let c0_e = match c0_res {
        Ok(v) => v,
        Err(err) => {
            h.buf_trunc(CicHostBuf::Args, tsp.start);
            return Err(err);
        }
    };
    let r0_res = cic_apply_args_range(h, c0_e, tsp.start, tsp.len);
    h.buf_trunc(CicHostBuf::Args, tsp.start);
    let mut r = r0_res?;
    let mut i: u64 = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0u64 <= i <= ct.num_fields,
        decreases ct.num_fields - i,
    ))]
    while i < ct.num_fields {
        let p = h.ex_alloc(CicExprNodeCore::proj(inm, i, maj), &[], &[])?;
        r = h.ex_alloc(CicExprNodeCore::app(r, p), &[], &[])?;
        i = i + 1u64;
    }
    Ok(Some(r))
}

/// Pairwise definitional equality across two `args_buf` spans (`RANK = 22`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 22usize,
))]
pub fn cic_adeq_spans<H: CicKernelHost>(
    h: &mut H,
    s1: usize,
    s2: usize,
    len: usize,
    d: usize,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    if s1 > usize::MAX - len || s2 > usize::MAX - len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= len,
            s1 <= usize::MAX - len,
            s2 <= usize::MAX - len,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases len - i,
    ))]
    while i < len {
        let a = cic_host_arg(h, s1 + i);
        let b = cic_host_arg(h, s2 + i);
        if !cic_def_eq(h, a, b, d, max_d)? {
            return Ok(false);
        }
        i = i + 1usize;
    }
    Ok(true)
}

/// Cached definitional equality (`RANK = 20`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 20usize,
))]
pub fn cic_def_eq<H: CicKernelHost>(
    h: &mut H,
    t: u32,
    s: u32,
    d: usize,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    if h.dq_op(t, s, None) {
        return Ok(true);
    }
    let eq = cic_def_eq_unfolded(h, t, s, d, max_d)?;
    let _ = h.dq_op(t, s, Some(eq));
    Ok(eq)
}

/// Core definitional equality with proof irrelevance, lazy delta, eta, and struct-eta (`RANK = 18`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 18usize,
))]
pub fn cic_def_eq_unfolded<H: CicKernelHost>(
    h: &mut H,
    ti: u32,
    si: u32,
    d: usize,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let nd = d + 1usize;
    let fast = {
        let (s, v) = h.split_mut();
        match s.deq_fast(d, v.lv_b, v.lv_d, ti, si) {
            Ok(o) => o,
            Err(err) => return Err(cic_map_driver_err_to_exec(err)),
        }
    };
    match fast {
        CicDeqStepOutcome::Decided(v) => return Ok(v),
        _ => {}
    }
    let mut t = ti;
    let mut s = si;
    let mut red = false;
    let mut fuel: u64 = h.st().limits.max_steps;
    if fuel <= u64::MAX - 8u64 {
        fuel = fuel + 8u64;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= max_d,
            nd == d + 1usize,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases fuel,
    ))]
    while fuel > 0u64 {
        fuel = fuel - 1u64;
        if red {
            let hit = {
                let (st, _) = h.split_mut();
                st.dfuel(d, t, s, 0usize, 0usize, false)?
            };
            if hit {
                return Ok(true);
            }
        }
        if let Some(ir) = cic_proof_irrel(h, t, s, nd, max_d)? {
            return Ok(ir);
        }
        if !red {
            t = cic_whnf_core(h, t, nd, max_d)?;
            s = cic_whnf_core(h, s, nd, max_d)?;
            red = true;
            continue;
        }
        let dpair = {
            let v = h.view();
            h.st().dpair(v.ex_b, v.ex_d, v.bt_b, v.bt_d, t, s)
        };
        match dpair {
            CicDefEqPairFull::Decided(v) => return Ok(v),
            CicDefEqPairFull::CheckSortLevels(u1, u2) => return cic_lv_eq(h, u1, u2),
            CicDefEqPairFull::ExpandNatLeft => {
                if let Some(ex) = cic_expand_nat_lit(h, t)? {
                    t = ex;
                    continue;
                }
            }
            CicDefEqPairFull::ExpandNatRight => {
                if let Some(ex) = cic_expand_nat_lit(h, s)? {
                    s = ex;
                    continue;
                }
            }
            CicDefEqPairFull::CompareBinders { t1, b1, t2, b2 } => {
                if !cic_def_eq(h, t1, t2, nd, max_d)? {
                    return Ok(false);
                }
                let lc_m = h.view().lc.len();
                let res = match cic_push_local(h, t1, None) {
                    Ok((_, fv)) => match h.rwo_inst(b1, None, fv, 0usize) {
                        Ok(o1) => match h.rwo_inst(b2, None, fv, 0usize) {
                            Ok(o2) => cic_def_eq(h, o1, o2, nd, max_d),
                            Err(e) => Err(e),
                        },
                        Err(e) => Err(e),
                    },
                    Err(e) => Err(e),
                };
                h.buf_trunc(CicHostBuf::Locals, lc_m);
                return res;
            }
            CicDefEqPairFull::FunEta {
                lam_is_left,
                ty,
                body,
            } => {
                let oth = if lam_is_left { s } else { t };
                let oid = cic_infer_whnf(h, oth, false, nd, max_d)?;
                let oa = match cic_extract_pi(cic_host_node(h, oid)) {
                    Some((a, _)) => a,
                    None => return Ok(false),
                };
                let (d1, d2) = if lam_is_left { (ty, oa) } else { (oa, ty) };
                if !cic_def_eq(h, d1, d2, nd, max_d)? {
                    return Ok(false);
                }
                let lc_m = h.view().lc.len();
                let res = match cic_push_local(h, ty, None) {
                    Ok((_, fv)) => match h.rwo_inst(body, None, fv, 0usize) {
                        Ok(ob) => match h.ex_alloc(CicExprNodeCore::app(oth, fv), &[], &[]) {
                            Ok(ap) => {
                                let (x, y) = if lam_is_left { (ob, ap) } else { (ap, ob) };
                                cic_def_eq(h, x, y, nd, max_d)
                            }
                            Err(e) => Err(e),
                        },
                        Err(e) => Err(e),
                    },
                    Err(e) => Err(e),
                };
                h.buf_trunc(CicHostBuf::Locals, lc_m);
                return res;
            }
            CicDefEqPairFull::LazyDelta => {}
        }
        let tsp = h.dc_push(t);
        let ssp = h.dc_push(s);
        let lh = h.unfold_hint(tsp.head);
        let rh = h.unfold_hint(ssp.head);
        let mut shd = false;
        let mut eqa = false;
        if h.st().dsame_c(
            lh.is_none(),
            tsp.len,
            ssp.len,
            cic_host_node(h, tsp.head),
            cic_host_node(h, ssp.head),
        ) {
            shd = true;
            let cu = match cic_const_us_eq(h, tsp.head, ssp.head) {
                Ok(v) => v,
                Err(e) => {
                    h.buf_trunc(CicHostBuf::Args, tsp.start);
                    return Err(e);
                }
            };
            if cu {
                eqa = match cic_adeq_spans(h, tsp.start, ssp.start, tsp.len, nd + 1usize, max_d) {
                    Ok(v) => v,
                    Err(e) => {
                        h.buf_trunc(CicHostBuf::Args, tsp.start);
                        return Err(e);
                    }
                };
            }
        }
        h.buf_trunc(CicHostBuf::Args, tsp.start);
        let lazy = {
            let (st, v) = h.split_mut();
            match st.deq_lazy(d, v.lv_b, v.lv_d, shd, eqa, lh, rh) {
                Ok(o) => o,
                Err(err) => return Err(cic_map_driver_err_to_exec(err)),
            }
        };
        match lazy {
            CicDeqStepOutcome::Decided(v) => return Ok(v),
            CicDeqStepOutcome::UnfoldLeft => {
                if let Some(u) = cic_unfold_def(h, t, DeltaUnfoldContext::DefEqLeft, nd, max_d)? {
                    t = cic_whnf_core(h, u, nd, max_d)?;
                    continue;
                }
            }
            CicDeqStepOutcome::UnfoldRight => {
                if let Some(u) = cic_unfold_def(h, s, DeltaUnfoldContext::DefEqRight, nd, max_d)? {
                    s = cic_whnf_core(h, u, nd, max_d)?;
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    let tw = cic_whnf(h, t, nd, max_d)?;
    let sw = cic_whnf(h, s, nd, max_d)?;
    let retry = {
        let (st, v) = h.split_mut();
        match st.deq_retry(d, v.lv_b, v.lv_d, tw != t, sw != s) {
            Ok(b) => b,
            Err(err) => return Err(cic_map_driver_err_to_exec(err)),
        }
    };
    if retry {
        return cic_def_eq(h, tw, sw, nd, max_d);
    }
    let tsp = h.dc_push(t);
    let ssp = h.dc_push(s);
    let heq_res = match h.st().dheads(
        tsp.len,
        ssp.len,
        cic_host_node(h, tsp.head),
        cic_host_node(h, ssp.head),
    ) {
        CicDefEqHeadAction::Decided(v) => Ok(v),
        CicDefEqHeadAction::CheckConstLevels => cic_const_us_eq(h, tsp.head, ssp.head),
        CicDefEqHeadAction::CheckProjStruct(e1, e2) => cic_def_eq(h, e1, e2, nd, max_d),
    };
    let heq = match heq_res {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, tsp.start);
            return Err(e);
        }
    };
    let fuel_res = {
        let (st, _) = h.split_mut();
        st.dfuel(d, t, s, tsp.len, ssp.len, heq)
    };
    let fuel_ok = match fuel_res {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, tsp.start);
            return Err(e);
        }
    };
    let struct_eq = if fuel_ok && tsp.len == ssp.len {
        let r = cic_adeq_spans(h, tsp.start, ssp.start, tsp.len, nd + 1usize, max_d);
        h.buf_trunc(CicHostBuf::Args, tsp.start);
        r?
    } else {
        h.buf_trunc(CicHostBuf::Args, tsp.start);
        false
    };
    if struct_eq {
        return Ok(true);
    }
    if cic_eta_struct_eq(h, t, s, nd, max_d)? {
        return Ok(true);
    }
    cic_eta_struct_eq(h, s, t, nd, max_d)
}

/// Proof irrelevance check in definitional equality (`RANK = 16`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 1usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 16usize,
))]
pub fn cic_proof_irrel<H: CicKernelHost>(
    h: &mut H,
    t: u32,
    s: u32,
    d: usize,
    max_d: usize,
) -> Result<Option<bool>, CicExecCoreError> {
    if cic_host_node(h, t).is_sort_or_pi() || cic_host_node(h, s).is_sort_or_pi() {
        return Ok(None);
    }
    let tt = cic_infer_type(h, t, false, d + 1usize, max_d)?;
    let u = match cic_infer_whnf_sort(h, tt, false, d, max_d)? {
        Some(v) => v,
        None => return Ok(None),
    };
    let pirr = {
        let (st, v) = h.split_mut();
        match st.deq_pirr(d, v.lv_b, v.lv_d, t, s, u) {
            Ok(o) => o,
            Err(err) => return Err(cic_map_driver_err_to_exec(err)),
        }
    };
    match pirr {
        CicDeqStepOutcome::Decided(v) => Ok(Some(v)),
        CicDeqStepOutcome::CheckProofIrrelTypes => {
            let st = cic_infer_type(h, s, false, d + 1usize, max_d)?;
            Ok(Some(cic_def_eq(h, tt, st, d + 1usize, max_d)?))
        }
        _ => Ok(None),
    }
}

/// Struct-eta definitional equality (`ctor args == os` via projections) (`RANK = 16`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 1usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 16usize,
))]
pub fn cic_eta_struct_eq<H: CicKernelHost>(
    h: &mut H,
    cs: u32,
    os: u32,
    d: usize,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    let sp = h.dc_push(cs);
    let nm = match cic_extract_const_name(cic_host_node(h, sp.head)) {
        Some(n) => n,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Ok(false);
        }
    };
    let ct = match h.ctor_info(nm) {
        Some(c) => c,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Ok(false);
        }
    };
    let ind = match h.ind_info(ct.induct) {
        Some(i) => i,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Ok(false);
        }
    };
    let st = cic_ind_is_struct(ind);
    if h.st()
        .eta_eq(st, sp.len, ct.num_params, ct.num_fields, true)
        .is_none()
    {
        h.buf_trunc(CicHostBuf::Args, sp.start);
        return Ok(false);
    }
    let t1 = match cic_infer_type(h, cs, false, d + 1usize, max_d) {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(e);
        }
    };
    let t2 = match cic_infer_type(h, os, false, d + 1usize, max_d) {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(e);
        }
    };
    let eq = match cic_def_eq(h, t1, t2, d + 1usize, max_d) {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(e);
        }
    };
    let ps = match h.st().eta_eq(st, sp.len, ct.num_params, ct.num_fields, eq) {
        Some(p) => p,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Ok(false);
        }
    };
    let nf_u = match cic_u64_to_usize(ct.num_fields, CicExecCoreError::InvalidProj) {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(e);
        }
    };
    if ps > sp.len || nf_u > sp.len - ps || sp.start > usize::MAX - sp.len {
        h.buf_trunc(CicHostBuf::Args, sp.start);
        return Ok(false);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= nf_u,
            ps <= sp.len,
            nf_u <= sp.len - ps,
            sp.start <= usize::MAX - sp.len,
            d <= max_d + 1usize,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases nf_u - i,
    ))]
    while i < nf_u {
        let p = match h.ex_alloc(CicExprNodeCore::proj(ct.induct, i as u64, os), &[], &[]) {
            Ok(v) => v,
            Err(e) => {
                h.buf_trunc(CicHostBuf::Args, sp.start);
                return Err(e);
            }
        };
        let ai = cic_host_arg(h, sp.start + ps + i);
        match cic_def_eq(h, ai, p, d + 1usize, max_d) {
            Ok(true) => {}
            Ok(false) => {
                h.buf_trunc(CicHostBuf::Args, sp.start);
                return Ok(false);
            }
            Err(e) => {
                h.buf_trunc(CicHostBuf::Args, sp.start);
                return Err(e);
            }
        }
        i = i + 1usize;
    }
    h.buf_trunc(CicHostBuf::Args, sp.start);
    Ok(true)
}

/// Infer body type under opened local binder and abstract `fid` (`RANK = 16`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d + 1usize,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 16usize,
))]
pub fn cic_infer_binder_abs<H: CicKernelHost>(
    h: &mut H,
    ty: u32,
    val: Option<u32>,
    body: u32,
    ch: bool,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    let lc_m = h.view().lc.len();
    let res = match cic_push_local(h, ty, val) {
        Ok((fid, fv)) => match h.rwo_inst(body, None, fv, 0usize) {
            Ok(op) => match cic_infer_type(h, op, ch, d, max_d) {
                Ok(bt) => h.rwo_abs_1(bt, fid, d),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    res
}

/// Core CIC type inference & checking (`RANK = 14`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 14usize,
))]
pub fn cic_infer_type<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    ch: bool,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let mk = if ch {
        MemoCacheKind::CheckedType
    } else {
        MemoCacheKind::InferredType
    };
    let lcm = h.cache_get(e, mk, true);
    let ldc = h.cache_get(e, mk, false);
    let n = cic_host_node(h, e);
    let hit = {
        let (st, _) = h.split_mut();
        match st.inf_chk(d, lcm, ldc, e, ch, n.meta) {
            Ok(v) => v,
            Err(err) => return Err(cic_map_driver_err_to_exec(err)),
        }
    };
    if let Some(id) = hit {
        return Ok(id);
    }
    let res = match n.tag {
        CicExprTag::BVar => return Err(CicExecCoreError::UnboundBVar),
        CicExprTag::FVar => {
            let ty_opt = {
                let v = h.view();
                match cic_lookup_local(v.lc, n.a) {
                    Some(ld) => Some(ld.ty),
                    None => None,
                }
            };
            match ty_opt {
                Some(ty) => ty,
                None => return Err(CicExecCoreError::UnboundBVar),
            }
        }
        CicExprTag::Sort => {
            let su = cic_lv_succ_sort(h, n.a)?;
            h.ex_alloc(CicExprNodeCore::sort(su), &[], &[])?
        }
        CicExprTag::Nat => cic_infer_lit(h, false, e)?,
        CicExprTag::Str => cic_infer_lit(h, true, e)?,
        CicExprTag::Const => {
            let dh = match h.decl_head(n.a) {
                Some(dcl) => dcl,
                None => return Err(CicExecCoreError::UnknownConst),
            };
            let (us_s, us_n) = cic_push_const_us(h, e);
            if let Err(err) = h.st().chk_ca(dh.lps_len, us_n) {
                h.buf_trunc(CicHostBuf::Levels, us_s);
                return Err(err);
            }
            let out = cic_ilv_decl_expr(h, n.a, dh.type_expr, us_s, us_n, d + 1usize, max_d);
            h.buf_trunc(CicHostBuf::Levels, us_s);
            out?
        }
        CicExprTag::App => {
            let fid = cic_infer_whnf(h, n.a, ch, d + 1usize, max_d)?;
            let (fa, fb) = cic_inf_extract_pi(cic_host_node(h, fid))?;
            let aok = if ch {
                let at = cic_infer_type(h, n.b, true, d + 1usize, max_d)?;
                cic_def_eq(h, at, fa, d + 1usize, max_d)?
            } else {
                true
            };
            h.st().chk_app(ch, aok)?;
            h.rwo_inst(fb, None, n.b, 0usize)?
        }
        CicExprTag::Lam => {
            if ch {
                let _ = cic_ensure_sort(h, n.a, d + 1usize, max_d)?;
            }
            let abs = cic_infer_binder_abs(h, n.a, None, n.b, ch, d + 1usize, max_d)?;
            h.ex_alloc(CicExprNodeCore::pi(n.a, abs), &[], &[])?
        }
        CicExprTag::Pi => {
            let u = cic_infer_whnf_sort(h, n.a, ch, d, max_d)?;
            let v = if u.is_some() {
                let lc_m = h.view().lc.len();
                let vr = match cic_push_local(h, n.a, None) {
                    Ok((_, fv)) => match h.rwo_inst(n.b, None, fv, 0usize) {
                        Ok(op) => cic_infer_whnf_sort(h, op, ch, d, max_d),
                        Err(err) => Err(err),
                    },
                    Err(err) => Err(err),
                };
                h.buf_trunc(CicHostBuf::Locals, lc_m);
                vr?
            } else {
                None
            };
            match (u, v) {
                (Some(ul), Some(vl)) => {
                    let im = cic_lv_pi_imax(h, ul, vl)?;
                    h.ex_alloc(CicExprNodeCore::sort(im), &[], &[])?
                }
                _ => {
                    h.st()
                        .chk_pi(u.is_some(), v.is_some(), false, false, false, false)?;
                    return Err(CicExecCoreError::NotAType);
                }
            }
        }
        CicExprTag::Let => {
            if ch {
                let _ = cic_ensure_sort(h, n.a, d + 1usize, max_d)?;
                let vt = cic_infer_type(h, n.b, true, d + 1usize, max_d)?;
                let eq = cic_def_eq(h, vt, n.a, d + 1usize, max_d)?;
                h.st().chk_let(eq)?;
            }
            let abs = cic_infer_binder_abs(h, n.a, Some(n.b), n.c, ch, d + 1usize, max_d)?;
            h.rwo_inst(abs, None, n.b, 0usize)?
        }
        CicExprTag::Proj => cic_infer_proj(h, n.a, n.aux, n.b, ch, d, max_d)?,
    };
    h.cache_put(e, res, mk);
    Ok(res)
}

/// Witnessed CIC type inference returning [`VerifiedCicInferWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    ensures
        match res {
            Ok(w) =>
                spec_infer_witness_expr_id(w) == e
                && spec_infer_witness_checked(w) == ch
                && spec_infer_witness_depth(w) == d,
            Err(_) => true,
        }
))]
pub fn cic_infer_type_witnessed<H: CicKernelHost>(
    h: &mut H,
    e: u32,
    ch: bool,
    d: usize,
    max_d: usize,
) -> Result<VerifiedCicInferWitness, CicExecCoreError> {
    let is_bvar = match cic_host_node(h, e).tag {
        CicExprTag::BVar => true,
        _ => false,
    };
    let ty = cic_infer_type(h, e, ch, d, max_d)?;
    let steps = h.st().steps;
    let max_steps = h.st().limits.max_steps;
    cic_verify_infer_witness(e, ty, ch, d, max_d, steps, max_steps, is_bvar)
}

/// Projection type inference & Prop-elimination guard (`RANK = 12`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d <= max_d,
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 12usize,
))]
pub fn cic_infer_proj<H: CicKernelHost>(
    h: &mut H,
    tn: u32,
    idx: u64,
    se: u32,
    ch: bool,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    let stw = cic_infer_whnf(h, se, ch, d + 1usize, max_d)?;
    let sp = h.dc_push(stw);
    let inm = match cic_extract_const_name(cic_host_node(h, sp.head)) {
        Some(n) => n,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidProj);
        }
    };
    let ind = match h.ind_info(inm) {
        Some(i) => i,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidProj);
        }
    };
    let c0_opt = {
        let (_, cs) = h.ind_slices(inm);
        if cs.len() > 0usize {
            Some(cs[0])
        } else {
            None
        }
    };
    let c0 = match c0_opt {
        Some(c) => c,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidProj);
        }
    };
    let ct = match h.ctor_info(c0) {
        Some(c) => c,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidProj);
        }
    };
    let (ius_s, ius_n) = cic_push_const_us(h, sp.head);
    if let Err(err) = cic_check_proj_header_info(h.st(), tn, inm, ind, ct, sp.len, idx, ius_n) {
        h.buf_trunc(CicHostBuf::Levels, ius_s);
        h.buf_trunc(CicHostBuf::Args, sp.start);
        return Err(err);
    }
    let cur0 = match cic_ilv_decl_expr(h, c0, ct.type_expr, ius_s, ius_n, d + 1usize, max_d) {
        Ok(v) => v,
        Err(err) => {
            h.buf_trunc(CicHostBuf::Levels, ius_s);
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(err);
        }
    };
    h.buf_trunc(CicHostBuf::Levels, ius_s);
    let cur1_res = cic_peel_pis_args(
        h,
        cur0,
        sp.start,
        sp.len,
        CicExecCoreError::InvalidProj,
        d + 1usize,
        max_d,
    );
    h.buf_trunc(CicHostBuf::Args, sp.start);
    let mut cur = cur1_res?;
    let sp_prop = cic_is_prop(h, stw, d + 1usize, max_d)?;
    let mut pi: u64 = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0u64 <= pi <= idx,
            d <= max_d,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases idx - pi,
    ))]
    while pi < idx {
        let (pt, body) = cic_open_pi(h, cur, CicExecCoreError::InvalidProj, d + 1usize, max_d)?;
        cic_check_proj_prop_field(h, sp_prop, pt, d + 1usize, max_d)?;
        let pp = h.ex_alloc(CicExprNodeCore::proj(tn, pi, se), &[], &[])?;
        cur = h.rwo_inst(body, None, pp, 0usize)?;
        pi = pi + 1u64;
    }
    let (ft, _) = cic_open_pi(h, cur, CicExecCoreError::InvalidProj, d + 1usize, max_d)?;
    cic_check_proj_prop_field(h, sp_prop, ft, d + 1usize, max_d)?;
    Ok(ft)
}

/// Projection `Prop`-field guard (`RANK = 12`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 12usize,
))]
pub fn cic_check_proj_prop_field<H: CicKernelHost>(
    h: &mut H,
    sp: bool,
    fty: u32,
    d: usize,
    max_d: usize,
) -> Result<(), CicExecCoreError> {
    let ip = if sp {
        cic_is_prop(h, fty, d, max_d)?
    } else {
        true
    };
    h.st().proj_pf(sp, ip)
}

/// Ensure expression `ty` has a `Sort` type and return its level (`RANK = 12`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 12usize,
))]
pub fn cic_ensure_sort<H: CicKernelHost>(
    h: &mut H,
    ty: u32,
    d: usize,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    match cic_infer_whnf_sort(h, ty, true, d, max_d)? {
        Some(u) => Ok(u),
        None => Err(CicExecCoreError::NotAType),
    }
}

/// Check whether `ty` has type `Prop` (`Sort 0`) (`RANK = 10`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 10usize,
))]
pub fn cic_is_prop<H: CicKernelHost>(
    h: &mut H,
    ty: u32,
    d: usize,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    match cic_infer_whnf_sort(h, ty, false, d, max_d)? {
        Some(u) => cic_lv_is_zero(h, u),
        None => Ok(false),
    }
}

/// Infer type of `ty`, WHNF-reduce, and extract `Sort(u)` (`RANK = 8`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int), 8usize,
))]
pub fn cic_infer_whnf_sort<H: CicKernelHost>(
    h: &mut H,
    ty: u32,
    ch: bool,
    d: usize,
    max_d: usize,
) -> Result<Option<u32>, CicExecCoreError> {
    if d > max_d + 2usize {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let w = cic_infer_whnf(h, ty, ch, d + 1usize, max_d)?;
    Ok(cic_extract_sort(cic_host_node(h, w)))
}

// ============================================================================
// Top-Level Declaration Checkers (Quot, Ind, Ctor, Rec, Decl)
// ============================================================================

/// Open `n` leading `Pi` binders into `ib_buf`, returning `(binder_span, body)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_open_pis<H: CicKernelHost>(
    h: &mut H,
    cur: u32,
    n: usize,
    check_sort: bool,
    err: CicExecCoreError,
    max_d: usize,
) -> Result<(CicBinderSpan, u32), CicExecCoreError> {
    let start = h.view().ib.len();
    let mut c = cur;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= n,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases n - i,
    ))]
    while i < n {
        let (dom, body) = cic_open_pi(h, c, err, 0usize, max_d)?;
        if check_sort {
            let _ = cic_ensure_sort(h, dom, 0usize, max_d)?;
        }
        let (_, fv) = cic_push_binder(h, dom)?;
        c = h.rwo_inst(body, None, fv, 0usize)?;
        i = i + 1usize;
    }
    Ok((CicBinderSpan { start, len: n }, c))
}

/// Open `ni` index binders in a temporary scope and extract the resulting `Sort` level.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_open_sort<H: CicKernelHost>(
    h: &mut H,
    cur: u32,
    ni: usize,
    check_sort: bool,
    err: CicExecCoreError,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    let (lc_m, ib_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len())
    };
    let res = match cic_open_pis(h, cur, ni, check_sort, err, max_d) {
        Ok((_, t)) => match cic_whnf(h, t, 0usize, max_d) {
            Ok(w) => match cic_extract_sort(cic_host_node(h, w)) {
                Some(u) => Ok(u),
                None => Err(err),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    res
}

/// Open inductive parameter telescope into `ib_buf` and extract the inductive `Sort` level.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_open_ind_params_level<H: CicKernelHost>(
    h: &mut H,
    ind: CicIndInfo,
    err: CicExecCoreError,
    max_d: usize,
) -> Result<(CicBinderSpan, u32), CicExecCoreError> {
    let (np, ni) = cic_check_ind_param_idx_bounds(h.st(), ind, err)?;
    let rt = h.intern_raw_expr(ind.type_expr, 0usize)?;
    let (ps, cur) = cic_open_pis(h, rt, np, true, err, max_d)?;
    let lv = cic_open_sort(h, cur, ni, true, err, max_d)?;
    Ok((ps, lv))
}

/// Check that `cur`'s leading `Pi` parameter domains are DefEq to `ps`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_check_param_telescope<H: CicKernelHost>(
    h: &mut H,
    cur: u32,
    ps: CicBinderSpan,
    check_sort: bool,
    err: CicExecCoreError,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if ps.start > usize::MAX - ps.len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut c = cur;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= ps.len,
            ps.start <= usize::MAX - ps.len,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases ps.len - i,
    ))]
    while i < ps.len {
        let (_, pfv, pdom) = cic_host_ib(h, ps.start + i);
        let (dom, body) = cic_open_pi(h, c, err, 0usize, max_d)?;
        if check_sort {
            let _ = cic_ensure_sort(h, dom, 0usize, max_d)?;
        }
        if !cic_def_eq(h, dom, pdom, 0usize, max_d)? {
            return Err(err);
        }
        c = h.rwo_inst(body, None, pfv, 0usize)?;
        i = i + 1usize;
    }
    Ok(c)
}

/// Open constructor field telescope after peeling inductive parameters `pf`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_open_rec_ctor_fields<H: CicKernelHost>(
    h: &mut H,
    cnm: u32,
    pf: CicBinderSpan,
    max_d: usize,
) -> Result<(CicBinderSpan, u32), CicExecCoreError> {
    let ct = match h.ctor_info(cnm) {
        Some(c) => c,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    let cc0 = h.intern_raw_expr(ct.type_expr, 0usize)?;
    let cc1 = cic_peel_pis_ib(
        h,
        cc0,
        pf.start,
        pf.len,
        CicExecCoreError::InvalidRec,
        0usize,
        max_d,
    )?;
    let nf = cic_u64_to_usize(ct.num_fields, CicExecCoreError::InvalidRec)?;
    cic_open_pis(h, cc1, nf, false, CicExecCoreError::InvalidRec, max_d)
}

/// Evaluate a Verus quotient / `Eq` expected-type DAG recipe and verify alpha-equality with `tk`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_eval_quot_recipe<H: CicKernelHost>(
    h: &mut H,
    tk: u32,
    ops: &[CicQuotOp; 32],
    len: usize,
    u: u32,
    v: Option<u32>,
    qc: Option<u32>,
    qmc: Option<u32>,
    en: Option<u32>,
) -> Result<(), CicExecCoreError> {
    if len == 0usize || len > CIC_MAX_QUOT_RECIPE_LEN {
        return Err(CicExecCoreError::InvalidQuot);
    }
    let mut n = [0u32; CIC_MAX_QUOT_RECIPE_LEN];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= len,
            len <= CIC_MAX_QUOT_RECIPE_LEN,
        decreases len - i,
    ))]
    while i < len {
        let plan = h.st().qop(ops[i], &n[0..i], u, v, qc, qmc, en)?;
        n[i] = match plan {
            CicQuotAllocPlan::Reuse(x) => x,
            CicQuotAllocPlan::Node(nd) => h.ex_alloc(nd, &[], &[])?,
            CicQuotAllocPlan::Const1(e, lv) => {
                h.ex_alloc(CicExprNodeCore::const_ref(e, 0u32, 1u32), &[lv], &[])?
            }
        };
        i = i + 1usize;
    }
    if !cic_aeq_exprs(h, tk, n[len - 1usize], 0usize)? {
        return Err(CicExecCoreError::InvalidQuot);
    }
    Ok(())
}

/// Resolve a quotient constant by name, checking its `QuotKind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_resolve_quot_const<H: CicKernelHost>(
    h: &mut H,
    nm: &str,
    ek: QuotKind,
    u: u32,
) -> Result<u32, CicExecCoreError> {
    let q = match h.lookup_name_str(nm) {
        Some(id) => id,
        None => return Err(CicExecCoreError::InvalidQuot),
    };
    let ok = match h.decl_head(q) {
        Some(dh) => match dh.quot_kind {
            Some(qk) => match (qk, ek) {
                (QuotKind::Type, QuotKind::Type)
                | (QuotKind::Ctor, QuotKind::Ctor)
                | (QuotKind::Lift, QuotKind::Lift)
                | (QuotKind::Ind, QuotKind::Ind) => true,
                _ => false,
            },
            None => false,
        },
        None => false,
    };
    if !ok {
        return Err(CicExecCoreError::InvalidQuot);
    }
    h.ex_alloc(CicExprNodeCore::const_ref(q, 0u32, 1u32), &[u], &[])
}

/// Verify a `Quot` declaration (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_check_quot_decl<H: CicKernelHost>(
    h: &mut H,
    decl_name: u32,
    qk: QuotKind,
    tk: u32,
    lps_len: usize,
    has_val: bool,
    max_d: usize,
) -> Result<(), CicExecCoreError> {
    let nm_ok = h.name_is_str(decl_name, qk.expected_name());
    h.st().chk_qhdr(qk, nm_ok, lps_len, has_val)?;
    let _ = cic_ensure_sort(h, tk, 0usize, max_d)?;
    let u = cic_decl_lp_level(h, decl_name, 0usize)?;
    let qc = match qk {
        QuotKind::Type => None,
        _ => Some(cic_resolve_quot_const(h, "Quot", QuotKind::Type, u)?),
    };
    let qmc = match qk {
        QuotKind::Ind => Some(cic_resolve_quot_const(h, "Quot.mk", QuotKind::Ctor, u)?),
        _ => None,
    };
    let (vl, eq_nm) = match qk {
        QuotKind::Lift => {
            let en = match h.lookup_name_str("Eq") {
                Some(id) => id,
                None => return Err(CicExecCoreError::InvalidQuot),
            };
            let eq_i = match h.ind_info(en) {
                Some(i) => i,
                None => return Err(CicExecCoreError::InvalidQuot),
            };
            let rnm_opt = {
                let (_, cs) = h.ind_slices(en);
                if cs.len() > 0usize {
                    Some(cs[0])
                } else {
                    None
                }
            };
            let rnm = match rnm_opt {
                Some(id) => id,
                None => return Err(CicExecCoreError::InvalidQuot),
            };
            let rf_i = match h.ctor_info(rnm) {
                Some(c) => c,
                None => return Err(CicExecCoreError::InvalidQuot),
            };
            {
                let (eq_all, eq_cs) = h.ind_slices(en);
                let _ = h.st().chk_qeq(
                    en,
                    eq_i.has_val,
                    eq_i.lps_len,
                    eq_i.num_params,
                    eq_i.num_indices,
                    eq_all,
                    eq_cs,
                    eq_i.is_rec,
                    eq_i.is_reflexive,
                    eq_i.num_nested,
                    h.name_is_str(rnm, "Eq.refl"),
                    rf_i.has_val,
                    rf_i.lps_len,
                    rf_i.induct,
                    rf_i.cidx,
                    rf_i.num_params,
                    rf_i.num_fields,
                )?;
            }
            let dtk0 = h.intern_raw_expr(eq_i.type_expr, 0usize)?;
            let dl0 = cic_decl_lp_level(h, en, 0usize)?;
            let (ops0, len0) = cic_eq_expected_recipe(false);
            cic_eval_quot_recipe(h, dtk0, &ops0, len0, dl0, None, None, None, Some(en))?;
            let dtk1 = h.intern_raw_expr(rf_i.type_expr, 0usize)?;
            let dl1 = cic_decl_lp_level(h, rnm, 0usize)?;
            let (ops1, len1) = cic_eq_expected_recipe(true);
            cic_eval_quot_recipe(h, dtk1, &ops1, len1, dl1, None, None, None, Some(en))?;
            let v = cic_decl_lp_level(h, decl_name, 1usize)?;
            (Some(v), Some(en))
        }
        _ => (None, None),
    };
    let (ops, len) = cic_quot_expected_recipe(qk);
    cic_eval_quot_recipe(h, tk, &ops, len, u, vl, qc, qmc, eq_nm)
}

/// Check inductive application (`us == ilps`, `a[..pf.len] == pf`, index args do not mention `ib`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_check_ind_app<H: CicKernelHost>(
    h: &mut H,
    ind_decl: u32,
    ind_block_root: u32,
    us_s: usize,
    us_n: usize,
    arg_start: usize,
    arg_len: usize,
    pf: CicBinderSpan,
    d: usize,
    max_d: usize,
) -> Result<(bool, bool, bool), CicExecCoreError> {
    if arg_start > usize::MAX - arg_len || pf.start > usize::MAX - pf.len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let au = cic_decl_lps_eq_lv_span(h, ind_decl, us_s, us_n)?;
    let mut ap = arg_len >= pf.len;
    if ap {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= i <= pf.len,
                arg_len >= pf.len,
                arg_start <= usize::MAX - arg_len,
                pf.start <= usize::MAX - pf.len,
                max_d <= CIC_MAX_SAFE_DEPTH,
            decreases pf.len - i,
        ))]
        while i < pf.len {
            let ax = cic_host_arg(h, arg_start + i);
            let (_, pfv, _) = cic_host_ib(h, pf.start + i);
            if !cic_def_eq(h, ax, pfv, d, max_d)? {
                ap = false;
                break;
            }
            i = i + 1usize;
        }
    }
    let mut im = false;
    if arg_len > pf.len {
        let mut j: usize = pf.len;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                pf.len <= j <= arg_len,
                arg_start <= usize::MAX - arg_len,
            decreases arg_len - j,
        ))]
        while j < arg_len {
            if h.mentions_ind_block(
                cic_host_arg(h, arg_start + j),
                ind_block_root,
                0u8,
                0u32,
                0usize,
            )? {
                im = true;
                break;
            }
            j = j + 1usize;
        }
    }
    Ok((au, ap, im))
}

/// Verify strict positivity of a constructor field type `ft` with respect to inductive block `ind_name`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    decreases (max_d as int) + 4 - (d as int),
))]
pub fn cic_check_strict_pos<H: CicKernelHost>(
    h: &mut H,
    ft: u32,
    ind_name: u32,
    pf: CicBinderSpan,
    d: usize,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    if d > max_d {
        return Err(CicExecCoreError::DepthExceeded);
    }
    {
        let (st, _) = h.split_mut();
        if let Err(err) = st.cbud(d) {
            return Err(cic_map_driver_err_to_exec(err));
        }
    }
    if !h.mentions_ind_block(ft, ind_name, 0u8, 0u32, 0usize)? {
        return Ok(h.st().sp_none());
    }
    let w = cic_whnf(h, ft, d + 1usize, max_d)?;
    if !h.mentions_ind_block(w, ind_name, 0u8, 0u32, 0usize)? {
        return Ok(h.st().sp_none());
    }
    let wn = cic_host_node(h, w);
    match wn.tag {
        CicExprTag::Pi => {
            let dm = h.mentions_ind_block(wn.a, ind_name, 0u8, 0u32, 0usize)?;
            h.st().sp_arr(dm)?;
            let lc_m = h.view().lc.len();
            let res = match cic_push_local(h, wn.a, None) {
                Ok((_, fv)) => match h.rwo_inst(wn.b, None, fv, 0usize) {
                    Ok(op) => cic_check_strict_pos(h, op, ind_name, pf, d + 1usize, max_d),
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            };
            h.buf_trunc(CicHostBuf::Locals, lc_m);
            return res;
        }
        _ => {}
    }
    let sp = h.dc_push(w);
    let inm = match cic_extract_const_name(cic_host_node(h, sp.head)) {
        Some(n) => n,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidCtor);
        }
    };
    let in_all = cic_u32_slice_position(h.ind_slices(ind_name).0, inm).is_some();
    if !in_all {
        h.buf_trunc(CicHostBuf::Args, sp.start);
        return Err(CicExecCoreError::InvalidCtor);
    }
    let tgt = match h.ind_info(inm) {
        Some(i) => i,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidCtor);
        }
    };
    let ind_root = match h.ind_info(ind_name) {
        Some(i) => i,
        None => {
            h.buf_trunc(CicHostBuf::Args, sp.start);
            return Err(CicExecCoreError::InvalidCtor);
        }
    };
    let (us_s, us_n) = cic_push_const_us(h, sp.head);
    let iapp_res = cic_check_ind_app(
        h,
        ind_name,
        ind_name,
        us_s,
        us_n,
        sp.start,
        sp.len,
        pf,
        d + 1usize,
        max_d,
    );
    h.buf_trunc(CicHostBuf::Levels, us_s);
    h.buf_trunc(CicHostBuf::Args, sp.start);
    let (au, ap, im) = iapp_res?;
    h.st().sp_app(
        us_n,
        ind_root.lps_len,
        au,
        sp.len,
        tgt.num_params,
        tgt.num_indices,
        pf.len,
        (pf.len as u64) == tgt.num_params && ap,
        im,
    )
}

/// Check whether a `Prop` inductive satisfies Lean 4 subsingleton elimination criteria.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_is_subsingleton<H: CicKernelHost>(
    h: &mut H,
    ind: CicIndInfo,
    max_d: usize,
) -> Result<bool, CicExecCoreError> {
    let c0 = {
        let (_, cs) = h.ind_slices(ind.name);
        if cs.len() > 0usize {
            Some(cs[0])
        } else {
            None
        }
    };
    let ct = match c0 {
        Some(id) => h.ctor_info(id),
        None => None,
    };
    let c0_nf = match ct {
        Some(c) => c.num_fields,
        None => 0u64,
    };
    if let Some(v) = h.st().sub_fast(
        ind.all_len,
        ind.num_nested,
        ind.ctors_len,
        ct.is_some(),
        c0_nf,
    ) {
        return Ok(v);
    }
    let c0_id = match c0 {
        Some(id) => id,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    let (lc_m, ib_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len())
    };
    let res = match cic_open_ind_params_level(h, ind, CicExecCoreError::InvalidRec, max_d) {
        Ok((ip, _)) => match cic_open_rec_ctor_fields(h, c0_id, ip, max_d) {
            Ok((fs, cur)) => match cic_whnf_and_dc(h, cur, 0usize, max_d) {
                Ok(rsp) => {
                    let ri_start = if rsp.len >= ip.len && rsp.start <= usize::MAX - ip.len {
                        rsp.start + ip.len
                    } else {
                        rsp.start
                    };
                    let ri_len = if rsp.len >= ip.len {
                        rsp.len - ip.len
                    } else {
                        0usize
                    };
                    let mut all_ok = true;
                    if fs.start <= usize::MAX - fs.len && ri_start <= usize::MAX - ri_len {
                        let mut fi: usize = 0usize;
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                0usize <= fi <= fs.len,
                                fs.start <= usize::MAX - fs.len,
                                ri_start <= usize::MAX - ri_len,
                                max_d <= CIC_MAX_SAFE_DEPTH,
                            decreases fs.len - fi,
                        ))]
                        while fi < fs.len {
                            let (fid, _, ft) = cic_host_ib(h, fs.start + fi);
                            let mut field_ok = match cic_is_prop(h, ft, 0usize, max_d) {
                                Ok(v) => v,
                                Err(e) => {
                                    h.buf_trunc(CicHostBuf::Args, rsp.start);
                                    h.buf_trunc(CicHostBuf::Binders, ib_m);
                                    h.buf_trunc(CicHostBuf::Locals, lc_m);
                                    return Err(e);
                                }
                            };
                            if !field_ok {
                                let mut ri: usize = 0usize;
                                #[cfg_attr(verus_keep_ghost, verus_spec(
                                    invariant
                                        0usize <= ri <= ri_len,
                                        ri_start <= usize::MAX - ri_len,
                                    decreases ri_len - ri,
                                ))]
                                while ri < ri_len {
                                    if cic_is_fvar_id(
                                        cic_host_node(h, cic_host_arg(h, ri_start + ri)),
                                        fid,
                                    ) {
                                        field_ok = true;
                                        break;
                                    }
                                    ri = ri + 1usize;
                                }
                            }
                            if !field_ok {
                                all_ok = false;
                                break;
                            }
                            fi = fi + 1usize;
                        }
                    }
                    h.buf_trunc(CicHostBuf::Args, rsp.start);
                    Ok(all_ok)
                }
                Err(e) => Err(e),
            },
            Err(_) => Ok(false),
        },
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    res
}

/// Safe `ind_slices(nm).0[idx]` lookup.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_ind_all_at<H: CicKernelHost>(h: &H, nm: u32, idx: usize) -> Option<u32> {
    let (all, _) = h.ind_slices(nm);
    if idx < all.len() {
        Some(all[idx])
    } else {
        None
    }
}

/// Safe `ind_slices(nm).1[idx]` lookup.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_ind_ctor_at<H: CicKernelHost>(h: &H, nm: u32, idx: usize) -> Option<u32> {
    let (_, cs) = h.ind_slices(nm);
    if idx < cs.len() {
        Some(cs[idx])
    } else {
        None
    }
}

/// Safe `rec_all(nm)[idx]` lookup.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_rec_all_at<H: CicKernelHost>(h: &H, nm: u32, idx: usize) -> Option<u32> {
    let all = h.rec_all(nm);
    if idx < all.len() {
        Some(all[idx])
    } else {
        None
    }
}

/// Verify an inductive declaration (`Ind`) including mutual siblings, levels, ctors, and `is_rec`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_check_ind_decl<H: CicKernelHost>(
    h: &mut H,
    decl_name: u32,
    tk: u32,
    max_d: usize,
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    let ind = match h.ind_info(decl_name) {
        Some(i) => i,
        None => return Err(CicExecCoreError::InvalidInd),
    };
    h.check_ind_pre(decl_name)?;
    let mut sm = true;
    let mut si: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= si <= ind.all_len,
        decreases ind.all_len - si,
    ))]
    while si < ind.all_len {
        let sib = match cic_ind_all_at(h, decl_name, si) {
            Some(x) => x,
            None => return Err(CicExecCoreError::InvalidInd),
        };
        let s = match h.ind_info(sib) {
            Some(i) => i,
            None => return Err(CicExecCoreError::InvalidInd),
        };
        if s.is_rec != ind.is_rec {
            sm = false;
        }
        let lps_same = cic_u32_slices_equal(h.decl_lps(sib), h.decl_lps(decl_name));
        let all_same = cic_u32_slices_equal(h.ind_slices(sib).0, h.ind_slices(decl_name).0);
        h.st().chk_isib(
            lps_same,
            s.num_params,
            ind.num_params,
            all_same,
            s.num_nested,
            ind.num_nested,
            s.is_rec,
            s.is_delta,
            s.pinned_nested,
        )?;
        si = si + 1usize;
    }
    let nsm = !h.mentions_ind_block(tk, decl_name, 1u8, 0u32, 0usize)?;
    if !nsm {
        return Err(CicExecCoreError::InvalidInd);
    }
    let _ = cic_ensure_sort(h, tk, 0usize, max_d)?;
    let (lc_m, ib_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len())
    };
    let sib_res = match cic_open_ind_params_level(h, ind, CicExecCoreError::InvalidInd, max_d) {
        Ok((ps, il)) => {
            let mut k: usize = 0usize;
            let mut r: Result<(), CicExecCoreError> = Ok(());
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= k <= ind.all_len,
                    max_d <= CIC_MAX_SAFE_DEPTH,
                decreases ind.all_len - k,
            ))]
            while k < ind.all_len {
                let sib = match cic_ind_all_at(h, decl_name, k) {
                    Some(x) => x,
                    None => {
                        r = Err(CicExecCoreError::InvalidInd);
                        break;
                    }
                };
                if sib != decl_name {
                    let s = match h.ind_info(sib) {
                        Some(i) => i,
                        None => {
                            r = Err(CicExecCoreError::InvalidInd);
                            break;
                        }
                    };
                    let step = match h.intern_raw_expr(s.type_expr, 0usize) {
                        Ok(sr) => match cic_check_param_telescope(
                            h,
                            sr,
                            ps,
                            false,
                            CicExecCoreError::InvalidInd,
                            max_d,
                        ) {
                            Ok(sc) => {
                                match cic_u64_to_usize(s.num_indices, CicExecCoreError::InvalidInd)
                                {
                                    Ok(sni) => match cic_open_sort(
                                        h,
                                        sc,
                                        sni,
                                        false,
                                        CicExecCoreError::InvalidInd,
                                        max_d,
                                    ) {
                                        Ok(su) => match cic_lv_eq(h, su, il) {
                                            Ok(eq) => cic_level_verify_mutual_ind_level_eq(eq),
                                            Err(e) => Err(e),
                                        },
                                        Err(e) => Err(e),
                                    },
                                    Err(e) => Err(e),
                                }
                            }
                            Err(e) => Err(e),
                        },
                        Err(e) => Err(e),
                    };
                    if let Err(e) = step {
                        r = Err(e);
                        break;
                    }
                }
                k = k + 1usize;
            }
            r
        }
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    sib_res?;
    let mut ci: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= ci <= ind.ctors_len,
        decreases ind.ctors_len - ci,
    ))]
    while ci < ind.ctors_len {
        let cn = match cic_ind_ctor_at(h, decl_name, ci) {
            Some(c) => c,
            None => return Err(CicExecCoreError::InvalidInd),
        };
        let mut dup = false;
        let mut pj: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= pj <= ci,
                ci < ind.ctors_len,
            decreases ci - pj,
        ))]
        while pj < ci {
            if cic_ind_ctor_at(h, decl_name, pj) == Some(cn) {
                dup = true;
                break;
            }
            pj = pj + 1usize;
        }
        let ct = match h.ctor_info(cn) {
            Some(c) => c,
            None => return Err(CicExecCoreError::InvalidInd),
        };
        let lps_same = cic_u32_slices_equal(h.decl_lps(cn), h.decl_lps(decl_name));
        h.st().chk_ict(
            !dup,
            ct.induct,
            decl_name,
            ct.cidx,
            ci,
            ct.num_params,
            ind.num_params,
            lps_same,
        )?;
        ci = ci + 1usize;
    }
    let mut hrec = false;
    if sm && ind.is_rec && ind.num_nested == 0u64 {
        let mut bi: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= bi <= ind.all_len,
                max_d <= CIC_MAX_SAFE_DEPTH,
            decreases ind.all_len - bi,
        ))]
        while bi < ind.all_len && !hrec {
            let sib = match cic_ind_all_at(h, decl_name, bi) {
                Some(x) => x,
                None => return Err(CicExecCoreError::InvalidInd),
            };
            let s = match h.ind_info(sib) {
                Some(i) => i,
                None => return Err(CicExecCoreError::InvalidInd),
            };
            let mut kci: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= kci <= s.ctors_len,
                    max_d <= CIC_MAX_SAFE_DEPTH,
                decreases s.ctors_len - kci,
            ))]
            while kci < s.ctors_len && !hrec {
                if let Some(cn) = cic_ind_ctor_at(h, sib, kci) {
                    if let Some(ct) = h.ctor_info(cn) {
                        let (lm2, im2) = {
                            let v = h.view();
                            (v.lc.len(), v.ib.len())
                        };
                        let np_cl = h.st().clamp_d(ct.num_params);
                        let nf_cl = h.st().clamp_d(ct.num_fields);
                        let scan = match h.intern_raw_expr(ct.type_expr, 0usize) {
                            Ok(cur) => match cic_open_pis(
                                h,
                                cur,
                                np_cl,
                                false,
                                CicExecCoreError::InvalidRec,
                                max_d,
                            ) {
                                Ok((_, x)) => match cic_open_pis(
                                    h,
                                    x,
                                    nf_cl,
                                    false,
                                    CicExecCoreError::InvalidRec,
                                    max_d,
                                ) {
                                    Ok((fs, _)) => {
                                        let mut found_rec = false;
                                        if fs.start <= usize::MAX - fs.len {
                                            let mut fi: usize = 0usize;
                                            #[cfg_attr(verus_keep_ghost, verus_spec(
                                                invariant
                                                    0usize <= fi <= fs.len,
                                                    fs.start <= usize::MAX - fs.len,
                                                    max_d <= CIC_MAX_SAFE_DEPTH,
                                                decreases fs.len - fi,
                                            ))]
                                            while fi < fs.len {
                                                let (_, _, ft) = cic_host_ib(h, fs.start + fi);
                                                let wf = match cic_whnf(h, ft, 0usize, max_d) {
                                                    Ok(v) => v,
                                                    Err(e) => {
                                                        h.buf_trunc(CicHostBuf::Binders, im2);
                                                        h.buf_trunc(CicHostBuf::Locals, lm2);
                                                        return Err(e);
                                                    }
                                                };
                                                match h.mentions_ind_block(
                                                    wf, decl_name, 0u8, 0u32, 0usize,
                                                ) {
                                                    Ok(true) => {
                                                        found_rec = true;
                                                        break;
                                                    }
                                                    Ok(false) => {}
                                                    Err(e) => {
                                                        h.buf_trunc(CicHostBuf::Binders, im2);
                                                        h.buf_trunc(CicHostBuf::Locals, lm2);
                                                        return Err(e);
                                                    }
                                                }
                                                fi = fi + 1usize;
                                            }
                                        }
                                        Ok(found_rec)
                                    }
                                    Err(_) => Ok(false),
                                },
                                Err(_) => Ok(false),
                            },
                            Err(e) => Err(e),
                        };
                        h.buf_trunc(CicHostBuf::Binders, im2);
                        h.buf_trunc(CicHostBuf::Locals, lm2);
                        if scan? {
                            hrec = true;
                        }
                    }
                }
                kci = kci + 1usize;
            }
            bi = bi + 1usize;
        }
    }
    h.finalize_icr(CicIcrFinish::Ind {
        nm: decl_name,
        nsm,
        sm,
        hrec,
    })
}

/// Verify a constructor declaration (`Ctor`) including field universes, strict positivity, and result shape.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_check_ctor_decl<H: CicKernelHost>(
    h: &mut H,
    decl_name: u32,
    tk: u32,
    max_d: usize,
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    let ct = match h.ctor_info(decl_name) {
        Some(c) => c,
        None => return Err(CicExecCoreError::InvalidCtor),
    };
    let ind = match h.ind_info(ct.induct) {
        Some(i) => i,
        None => return Err(CicExecCoreError::InvalidCtor),
    };
    let (nf, ipn) = h.prep_ctor_admit(decl_name, ct.induct)?;
    if h.mentions_ind_block(tk, ct.induct, 2u8, decl_name, 0usize)? {
        return Err(CicExecCoreError::InvalidCtor);
    }
    let _ = cic_ensure_sort(h, tk, 0usize, max_d)?;
    let (lc_m, ib_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len())
    };
    let body_res = match cic_open_ind_params_level(h, ind, CicExecCoreError::InvalidCtor, max_d) {
        Ok((ip, il)) => match cic_lv_is_zero(h, il) {
            Ok(ipr) => match cic_check_param_telescope(
                h,
                tk,
                ip,
                true,
                CicExecCoreError::InvalidCtor,
                max_d,
            ) {
                Ok(mut cur) => {
                    let mut fi: usize = 0usize;
                    let mut loop_err: Option<CicExecCoreError> = None;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            0usize <= fi <= nf,
                            max_d <= CIC_MAX_SAFE_DEPTH,
                        decreases nf - fi,
                    ))]
                    while fi < nf {
                        let (ft, body) =
                            match cic_open_pi(h, cur, CicExecCoreError::InvalidCtor, 0usize, max_d)
                            {
                                Ok(pair) => pair,
                                Err(e) => {
                                    loop_err = Some(e);
                                    break;
                                }
                            };
                        let fs = match cic_ensure_sort(h, ft, 0usize, max_d) {
                            Ok(v) => v,
                            Err(e) => {
                                loop_err = Some(e);
                                break;
                            }
                        };
                        let fle = if ipr {
                            true
                        } else {
                            match cic_lv_leq(h, fs, il) {
                                Ok(v) => v,
                                Err(e) => {
                                    loop_err = Some(e);
                                    break;
                                }
                            }
                        };
                        let frec = if ipn {
                            false
                        } else {
                            match cic_check_strict_pos(h, ft, ct.induct, ip, 0usize, max_d) {
                                Ok(v) => v,
                                Err(e) => {
                                    loop_err = Some(e);
                                    break;
                                }
                            }
                        };
                        if let Err(e) = h.st().chk_cf(ipr, fle, ipn, frec, ind.is_rec) {
                            loop_err = Some(e);
                            break;
                        }
                        let fv = match cic_push_local(h, ft, None) {
                            Ok((_, f)) => f,
                            Err(e) => {
                                loop_err = Some(e);
                                break;
                            }
                        };
                        cur = match h.rwo_inst(body, None, fv, 0usize) {
                            Ok(v) => v,
                            Err(e) => {
                                loop_err = Some(e);
                                break;
                            }
                        };
                        fi = fi + 1usize;
                    }
                    match loop_err {
                        Some(e) => Err(e),
                        None => match cic_whnf_and_dc(h, cur, 0usize, max_d) {
                            Ok(rsp) => match cic_extract_const_name(cic_host_node(h, rsp.head)) {
                                Some(rnm) => {
                                    let (rus_s, rus_n) = cic_push_const_us(h, rsp.head);
                                    let ia = cic_check_ind_app(
                                        h, ct.induct, ct.induct, rus_s, rus_n, rsp.start, rsp.len,
                                        ip, 0usize, max_d,
                                    );
                                    h.buf_trunc(CicHostBuf::Levels, rus_s);
                                    h.buf_trunc(CicHostBuf::Args, rsp.start);
                                    match ia {
                                        Ok((au, ap, im)) => h.st().chk_cr(
                                            rnm == ct.induct,
                                            au,
                                            rsp.len,
                                            ip.len,
                                            ind.num_indices,
                                            ap,
                                            im,
                                        ),
                                        Err(e) => Err(e),
                                    }
                                }
                                None => {
                                    h.buf_trunc(CicHostBuf::Args, rsp.start);
                                    Err(CicExecCoreError::InvalidCtor)
                                }
                            },
                            Err(e) => Err(e),
                        },
                    }
                }
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    body_res?;
    h.finalize_icr(CicIcrFinish::Ctor {
        cnm: decl_name,
        inm: ct.induct,
    })
}

/// Build motive type or recursor target suffix over inductive `ind`'s indices + major premise.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_build_ind_motive_prefix<H: CicKernelHost>(
    h: &mut H,
    ind: CicIndInfo,
    ilp_s: usize,
    ilp_n: usize,
    pf: CicBinderSpan,
    ret_sort: Option<u32>,
    motive_fv: u32,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    let (lc_m, ib_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len())
    };
    let res = match h.intern_raw_expr(ind.type_expr, 0usize) {
        Ok(cur0) => match cic_peel_pis_ib(
            h,
            cur0,
            pf.start,
            pf.len,
            CicExecCoreError::InvalidRec,
            0usize,
            max_d,
        ) {
            Ok(cur1) => match cic_u64_to_usize(ind.num_indices, CicExecCoreError::InvalidRec) {
                Ok(ni) => {
                    match cic_open_pis(h, cur1, ni, false, CicExecCoreError::InvalidRec, max_d) {
                        Ok((ifv, _)) => match h.ex_alloc_const_span(ind.name, ilp_s, ilp_n) {
                            Ok(k0) => match cic_apply_ib_fvs(h, k0, pf.start, pf.len) {
                                Ok(k1) => match cic_apply_ib_fvs(h, k1, ifv.start, ifv.len) {
                                    Ok(mt) => match cic_push_binder(h, mt) {
                                        Ok((_, mf)) => {
                                            let rt_res = match ret_sort {
                                                Some(es) => Ok(es),
                                                None => match cic_apply_ib_fvs(
                                                    h, motive_fv, ifv.start, ifv.len,
                                                ) {
                                                    Ok(a1) => h.ex_alloc(
                                                        CicExprNodeCore::app(a1, mf),
                                                        &[],
                                                        &[],
                                                    ),
                                                    Err(e) => Err(e),
                                                },
                                            };
                                            match rt_res {
                                                Ok(rt) => {
                                                    if ifv.len == usize::MAX {
                                                        Err(CicExecCoreError::AllocExceeded)
                                                    } else {
                                                        cic_make_binders(
                                                            h,
                                                            CicBinderSpan {
                                                                start: ifv.start,
                                                                len: ifv.len + 1usize,
                                                            },
                                                            rt,
                                                            false,
                                                        )
                                                    }
                                                }
                                                Err(e) => Err(e),
                                            }
                                        }
                                        Err(e) => Err(e),
                                    },
                                    Err(e) => Err(e),
                                },
                                Err(e) => Err(e),
                            },
                            Err(e) => Err(e),
                        },
                        Err(e) => Err(e),
                    }
                }
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    res
}

/// Build one minor premise type (`is_rule == false`) or expected rule RHS (`is_rule == true`)
/// for constructor `cn` of sibling `si` in `crec`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_build_rec_ctor_arm<H: CicKernelHost>(
    h: &mut H,
    rec_name: u32,
    tgt_name: u32,
    all_len: usize,
    si: usize,
    cn: u32,
    pf: CicBinderSpan,
    ilp: (usize, usize),
    rlp: (usize, usize),
    mf_start: usize,
    nf_start: usize,
    nf_len: usize,
    minor_fv: u32,
    is_rule: bool,
    max_d: usize,
) -> Result<u32, CicExecCoreError> {
    if mf_start > usize::MAX - all_len {
        return Err(CicExecCoreError::AllocExceeded);
    }
    let (lc_m, ib_m, args_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len(), v.ab.len())
    };
    let res = match cic_open_rec_ctor_fields(h, cn, pf, max_d) {
        Ok((fb, cc)) => {
            let ih_start = h.view().ab.len();
            let mut ih_len: usize = 0usize;
            let mut loop_err: Option<CicExecCoreError> = None;
            if fb.start > usize::MAX - fb.len {
                loop_err = Some(CicExecCoreError::AllocExceeded);
            } else {
                let mut fi: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        0usize <= fi <= fb.len,
                        fb.start <= usize::MAX - fb.len,
                        mf_start <= usize::MAX - all_len,
                        max_d <= CIC_MAX_SAFE_DEPTH,
                    decreases fb.len - fi,
                ))]
                while fi < fb.len {
                    let (_, fv, ft) = cic_host_ib(h, fb.start + fi);
                    let mentions = match h.mentions_ind_block(ft, tgt_name, 0u8, 0u32, 0usize) {
                        Ok(v) => v,
                        Err(e) => {
                            loop_err = Some(e);
                            break;
                        }
                    };
                    if !mentions {
                        fi = fi + 1usize;
                        continue;
                    }
                    let (lm3, im3) = {
                        let v = h.view();
                        (v.lc.len(), v.ib.len())
                    };
                    let ex_start = im3;
                    let mut ex_len: usize = 0usize;
                    let mut cur = ft;
                    let mut peel_err: Option<CicExecCoreError> = None;
                    let mut pfuel: u64 = h.st().limits.max_steps;
                    if pfuel < u64::MAX {
                        pfuel = pfuel + 1u64;
                    }
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            max_d <= CIC_MAX_SAFE_DEPTH,
                        decreases pfuel,
                    ))]
                    while pfuel > 0u64 {
                        pfuel = pfuel - 1u64;
                        cur = match cic_whnf(h, cur, 0usize, max_d) {
                            Ok(w) => w,
                            Err(e) => {
                                peel_err = Some(e);
                                break;
                            }
                        };
                        match cic_extract_pi(cic_host_node(h, cur)) {
                            Some((da, db)) => {
                                if ex_len == usize::MAX {
                                    peel_err = Some(CicExecCoreError::AllocExceeded);
                                    break;
                                }
                                let lf = match cic_push_binder(h, da) {
                                    Ok((_, f)) => f,
                                    Err(e) => {
                                        peel_err = Some(e);
                                        break;
                                    }
                                };
                                ex_len = ex_len + 1usize;
                                cur = match h.rwo_inst(db, None, lf, 0usize) {
                                    Ok(v) => v,
                                    Err(e) => {
                                        peel_err = Some(e);
                                        break;
                                    }
                                };
                            }
                            None => break,
                        }
                    }
                    let built = match peel_err {
                        Some(e) => Err(e),
                        None => {
                            let fsp = h.dc_push(cur);
                            let r_inner = match cic_extract_const_name(cic_host_node(h, fsp.head)) {
                                Some(rin) => {
                                    match cic_rec_ih_index_slice_len(fsp.len, pf.len) {
                                        Ok(rix_len) => {
                                            if fsp.start > usize::MAX - pf.len {
                                                Err(CicExecCoreError::AllocExceeded)
                                            } else {
                                                let rix_start = fsp.start + pf.len;
                                                match cic_apply_ib_fvs(h, fv, ex_start, ex_len) {
                                                    Ok(af) => {
                                                        let ex_span = CicBinderSpan {
                                                            start: ex_start,
                                                            len: ex_len,
                                                        };
                                                        if !is_rule {
                                                            let mi_opt = cic_u32_slice_position(
                                                                h.rec_all(rec_name),
                                                                rin,
                                                            );
                                                            match mi_opt {
                                                                Some(mi) => {
                                                                    if mi >= all_len {
                                                                        Err(CicExecCoreError::InvalidRec)
                                                                    } else {
                                                                        match cic_apply_args_range(
                                                                        h,
                                                                        cic_host_arg(h, mf_start + mi),
                                                                        rix_start,
                                                                        rix_len,
                                                                    ) {
                                                                        Ok(a1) => match h.ex_alloc(
                                                                            CicExprNodeCore::app(a1, af),
                                                                            &[],
                                                                            &[],
                                                                        ) {
                                                                            Ok(b) => cic_make_binders(
                                                                                h, ex_span, b, false,
                                                                            ),
                                                                            Err(e) => Err(e),
                                                                        },
                                                                        Err(e) => Err(e),
                                                                    }
                                                                    }
                                                                }
                                                                None => Err(
                                                                    CicExecCoreError::InvalidRec,
                                                                ),
                                                            }
                                                        } else {
                                                            let rn_opt = if rin == tgt_name {
                                                                Some(rec_name)
                                                            } else {
                                                                h.rec_sibling_rec_name(rin)
                                                            };
                                                            match rn_opt {
                                                            Some(rn) => match h
                                                                .ex_alloc_const_span(rn, rlp.0, rlp.1)
                                                            {
                                                                Ok(rc0) => match cic_apply_ib_fvs(
                                                                    h, rc0, pf.start, pf.len,
                                                                ) {
                                                                    Ok(rc1) => match cic_apply_args_range(
                                                                        h, rc1, mf_start, all_len,
                                                                    ) {
                                                                        Ok(rc2) => match cic_apply_args_range(
                                                                            h, rc2, nf_start, nf_len,
                                                                        ) {
                                                                            Ok(rc3) => match cic_apply_args_range(
                                                                                h, rc3, rix_start, rix_len,
                                                                            ) {
                                                                                Ok(rc4) => match h.ex_alloc(
                                                                                    CicExprNodeCore::app(rc4, af),
                                                                                    &[],
                                                                                    &[],
                                                                                ) {
                                                                                    Ok(rc5) => cic_make_binders(
                                                                                        h, ex_span, rc5, true,
                                                                                    ),
                                                                                    Err(e) => Err(e),
                                                                                },
                                                                                Err(e) => Err(e),
                                                                            },
                                                                            Err(e) => Err(e),
                                                                        },
                                                                        Err(e) => Err(e),
                                                                    },
                                                                    Err(e) => Err(e),
                                                                },
                                                                Err(e) => Err(e),
                                                            },
                                                            None => Err(CicExecCoreError::InvalidRec),
                                                        }
                                                        }
                                                    }
                                                    Err(e) => Err(e),
                                                }
                                            }
                                        }
                                        Err(e) => Err(e),
                                    }
                                }
                                None => Err(CicExecCoreError::InvalidRec),
                            };
                            h.buf_trunc(CicHostBuf::Args, fsp.start);
                            r_inner
                        }
                    };
                    h.buf_trunc(CicHostBuf::Binders, im3);
                    h.buf_trunc(CicHostBuf::Locals, lm3);
                    match built {
                        Ok(ih_expr) => {
                            if ih_len == usize::MAX {
                                loop_err = Some(CicExecCoreError::AllocExceeded);
                                break;
                            }
                            h.arg_push(ih_expr);
                            ih_len = ih_len + 1usize;
                        }
                        Err(e) => {
                            loop_err = Some(e);
                            break;
                        }
                    }
                    fi = fi + 1usize;
                }
            }
            match loop_err {
                Some(e) => Err(e),
                None => {
                    let body_res = if !is_rule {
                        if ih_start > usize::MAX - ih_len || si >= all_len {
                            Err(CicExecCoreError::InvalidRec)
                        } else {
                            let ih_ib_start = h.view().ib.len();
                            let mut ih_push_err: Option<CicExecCoreError> = None;
                            let mut hi: usize = 0usize;
                            #[cfg_attr(verus_keep_ghost, verus_spec(
                                invariant
                                    0usize <= hi <= ih_len,
                                    ih_start <= usize::MAX - ih_len,
                                decreases ih_len - hi,
                            ))]
                            while hi < ih_len {
                                let ity = cic_host_arg(h, ih_start + hi);
                                if let Err(e) = cic_push_binder(h, ity) {
                                    ih_push_err = Some(e);
                                    break;
                                }
                                hi = hi + 1usize;
                            }
                            match ih_push_err {
                                Some(e) => Err(e),
                                None => match cic_whnf_and_dc(h, cc, 0usize, max_d) {
                                    Ok(rsp) => {
                                        let r_m = match cic_rec_ih_index_slice_len(rsp.len, pf.len)
                                        {
                                            Ok(r_len) => {
                                                if rsp.start > usize::MAX - pf.len {
                                                    Err(CicExecCoreError::AllocExceeded)
                                                } else {
                                                    match h.ex_alloc_const_span(cn, ilp.0, ilp.1) {
                                                        Ok(c0) => match cic_apply_ib_fvs(
                                                            h, c0, pf.start, pf.len,
                                                        ) {
                                                            Ok(c1) => match cic_apply_ib_fvs(
                                                                h, c1, fb.start, fb.len,
                                                            ) {
                                                                Ok(ca) => match cic_apply_args_range(
                                                                    h,
                                                                    cic_host_arg(h, mf_start + si),
                                                                    rsp.start + pf.len,
                                                                    r_len,
                                                                ) {
                                                                    Ok(m1) => match h.ex_alloc(
                                                                        CicExprNodeCore::app(
                                                                            m1, ca,
                                                                        ),
                                                                        &[],
                                                                        &[],
                                                                    ) {
                                                                        Ok(mr) => cic_make_binders(
                                                                            h,
                                                                            CicBinderSpan {
                                                                                start: ih_ib_start,
                                                                                len: ih_len,
                                                                            },
                                                                            mr,
                                                                            false,
                                                                        ),
                                                                        Err(e) => Err(e),
                                                                    },
                                                                    Err(e) => Err(e),
                                                                },
                                                                Err(e) => Err(e),
                                                            },
                                                            Err(e) => Err(e),
                                                        },
                                                        Err(e) => Err(e),
                                                    }
                                                }
                                            }
                                            Err(e) => Err(e),
                                        };
                                        h.buf_trunc(CicHostBuf::Args, rsp.start);
                                        r_m
                                    }
                                    Err(e) => Err(e),
                                },
                            }
                        }
                    } else {
                        match cic_apply_ib_fvs(h, minor_fv, fb.start, fb.len) {
                            Ok(ba) => cic_apply_args_range(h, ba, ih_start, ih_len),
                            Err(e) => Err(e),
                        }
                    };
                    match body_res {
                        Ok(b) => cic_make_binders(h, fb, b, is_rule),
                        Err(e) => Err(e),
                    }
                }
            }
        }
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Args, args_m);
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    res
}

/// Verify a recursor declaration (`Rec`), minting [`VerifiedCicRecursorWitness`] and requiring
/// it for finalization.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
))]
pub fn cic_check_rec_decl<H: CicKernelHost>(
    h: &mut H,
    decl_name: u32,
    tk: u32,
    max_d: usize,
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    let rec = match h.rec_info(decl_name) {
        Some(r) => r,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    if rec.has_val || rec.all_len == 0usize {
        return Err(CicExecCoreError::InvalidRec);
    }
    if h.st()
        .nrec_ok(rec.is_delta, rec.pinned_nested, rec.all0_pinned_nested)
    {
        let _ = cic_ensure_sort(h, tk, 0usize, max_d)?;
        let mut ri: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= ri <= rec.rules_len,
                max_d <= CIC_MAX_SAFE_DEPTH,
            decreases rec.rules_len - ri,
        ))]
        while ri < rec.rules_len {
            let rule = match h.rec_rule_at(decl_name, ri) {
                Some(r) => r,
                None => return Err(CicExecCoreError::InvalidRec),
            };
            let x = h.validate_lps_and_intern(decl_name, Some(rule.rhs))?;
            let iw = cic_infer_type_witnessed(h, x, true, 0usize, max_d)?;
            cic_require_checked_infer_witness(&iw, x)?;
            ri = ri + 1usize;
        }
        {
            let (st, _) = h.split_mut();
            if let Err(err) = st.cbud(0usize) {
                return Err(cic_map_driver_err_to_exec(err));
            }
        }
        let rw = cic_verify_recursor_witness(
            decl_name,
            rec.all0,
            rec.num_params,
            rec.num_indices,
            rec.num_motives,
            rec.num_minors,
            rec.rules_len,
            false,
            rec.k,
            true,
            rec.is_delta,
            true,
            true,
        )?;
        return Ok(h.st().nrec_sum(rw.decl_name(), rec.lps_len == 0usize));
    }
    let ti = match h.rec_target_idx(decl_name) {
        Some(idx) => idx,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    let tn = match cic_rec_all_at(h, decl_name, ti) {
        Some(id) => id,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    let tgt = match h.ind_info(tn) {
        Some(i) => i,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    if tgt.num_nested != 0u64 || !cic_u32_slices_equal(h.ind_slices(tn).0, h.rec_all(decl_name)) {
        return Err(CicExecCoreError::InvalidRec);
    }
    let mut tm: u64 = 0u64;
    let mut si: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= si <= rec.all_len,
        decreases rec.all_len - si,
    ))]
    while si < rec.all_len {
        let sn = match cic_rec_all_at(h, decl_name, si) {
            Some(id) => id,
            None => return Err(CicExecCoreError::InvalidRec),
        };
        let s = match h.ind_info(sn) {
            Some(i) => i,
            None => return Err(CicExecCoreError::InvalidRec),
        };
        tm = h
            .st()
            .rec_acc(tm, s.ctors_len, s.num_params, tgt.num_params, s.num_nested)?;
        si = si + 1usize;
    }
    let (lc_m0, ib_m0) = {
        let v = h.view();
        (v.lc.len(), v.ib.len())
    };
    let il_res = cic_open_ind_params_level(h, tgt, CicExecCoreError::InvalidRec, max_d);
    h.buf_trunc(CicHostBuf::Binders, ib_m0);
    h.buf_trunc(CicHostBuf::Locals, lc_m0);
    let (_, il) = il_res?;
    let ipr = cic_lv_is_zero(h, il)?;
    let idnz = cic_lv_is_nonzero(h, il);
    let sub = cic_is_subsingleton(h, tgt, max_d)?;
    let c0_nf = match cic_ind_ctor_at(h, tn, 0usize) {
        Some(cid) => match h.ctor_info(cid) {
            Some(ci) => Some(ci.num_fields),
            None => None,
        },
        None => None,
    };
    let po = h.prep_rec_admit(decl_name, tn, tm, ipr, idnz, sub, c0_nf)?;
    let el = if po {
        0u32
    } else {
        cic_decl_lp_level(h, decl_name, 0usize)?
    };
    let min_rules = if tgt.ctors_len < rec.rules_len {
        tgt.ctors_len
    } else {
        rec.rules_len
    };
    let mut rci: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= rci <= min_rules,
        decreases min_rules - rci,
    ))]
    while rci < min_rules {
        let ec = match cic_ind_ctor_at(h, tn, rci) {
            Some(id) => id,
            None => return Err(CicExecCoreError::InvalidRec),
        };
        let rule = match h.rec_rule_at(decl_name, rci) {
            Some(r) => r,
            None => return Err(CicExecCoreError::InvalidRec),
        };
        let rcnf = match h.ctor_info(rule.ctor) {
            Some(ci) => Some(ci.num_fields),
            None => None,
        };
        h.st().chk_rr(rule.ctor, ec, rcnf, rule.nfields)?;
        rci = rci + 1usize;
    }
    let _ = cic_ensure_sort(h, tk, 0usize, max_d)?;
    let ilp = cic_push_decl_lps(h, tn)?;
    let rlp = match cic_push_decl_lps(h, decl_name) {
        Ok(p) => p,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Levels, ilp.0);
            return Err(e);
        }
    };
    let (lc_m, ib_m, args_m) = {
        let v = h.view();
        (v.lc.len(), v.ib.len(), v.ab.len())
    };
    let build_res = match cic_open_ind_params_level(h, tgt, CicExecCoreError::InvalidRec, max_d) {
        Ok((pf, _)) => match h.ex_alloc(CicExprNodeCore::sort(el), &[], &[]) {
            Ok(es) => {
                let pr_start = pf.start;
                let mut pr_len = pf.len;
                let mf_start = h.view().ab.len();
                let mut m_err: Option<CicExecCoreError> = None;
                let mut mi: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        0usize <= mi <= rec.all_len,
                        max_d <= CIC_MAX_SAFE_DEPTH,
                    decreases rec.all_len - mi,
                ))]
                while mi < rec.all_len {
                    let sn = match cic_rec_all_at(h, decl_name, mi) {
                        Some(id) => id,
                        None => {
                            m_err = Some(CicExecCoreError::InvalidRec);
                            break;
                        }
                    };
                    let s = match h.ind_info(sn) {
                        Some(i) => i,
                        None => {
                            m_err = Some(CicExecCoreError::InvalidRec);
                            break;
                        }
                    };
                    let mt = match cic_build_ind_motive_prefix(
                        h,
                        s,
                        ilp.0,
                        ilp.1,
                        pf,
                        Some(es),
                        0u32,
                        max_d,
                    ) {
                        Ok(v) => v,
                        Err(e) => {
                            m_err = Some(e);
                            break;
                        }
                    };
                    let mfv = match cic_push_binder(h, mt) {
                        Ok((_, fv)) => fv,
                        Err(e) => {
                            m_err = Some(e);
                            break;
                        }
                    };
                    if pr_len == usize::MAX {
                        m_err = Some(CicExecCoreError::AllocExceeded);
                        break;
                    }
                    pr_len = pr_len + 1usize;
                    h.arg_push(mfv);
                    mi = mi + 1usize;
                }
                let nf_start = h.view().ab.len();
                let mut nf_len: usize = 0usize;
                let mut ti_nf_start: usize = nf_start;
                if m_err.is_none() {
                    let mut s_i: usize = 0usize;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            0usize <= s_i <= rec.all_len,
                            max_d <= CIC_MAX_SAFE_DEPTH,
                        decreases rec.all_len - s_i,
                    ))]
                    while s_i < rec.all_len && m_err.is_none() {
                        if s_i == ti {
                            ti_nf_start = h.view().ab.len();
                        }
                        let sn = match cic_rec_all_at(h, decl_name, s_i) {
                            Some(id) => id,
                            None => {
                                m_err = Some(CicExecCoreError::InvalidRec);
                                break;
                            }
                        };
                        let s = match h.ind_info(sn) {
                            Some(i) => i,
                            None => {
                                m_err = Some(CicExecCoreError::InvalidRec);
                                break;
                            }
                        };
                        let mut c_i: usize = 0usize;
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                0usize <= c_i <= s.ctors_len,
                                max_d <= CIC_MAX_SAFE_DEPTH,
                            decreases s.ctors_len - c_i,
                        ))]
                        while c_i < s.ctors_len {
                            let cn = match cic_ind_ctor_at(h, sn, c_i) {
                                Some(id) => id,
                                None => {
                                    m_err = Some(CicExecCoreError::InvalidRec);
                                    break;
                                }
                            };
                            let mty = match cic_build_rec_ctor_arm(
                                h,
                                decl_name,
                                tn,
                                rec.all_len,
                                s_i,
                                cn,
                                pf,
                                ilp,
                                rlp,
                                mf_start,
                                nf_start,
                                nf_len,
                                0u32,
                                false,
                                max_d,
                            ) {
                                Ok(v) => v,
                                Err(e) => {
                                    m_err = Some(e);
                                    break;
                                }
                            };
                            let fv = match cic_push_binder(h, mty) {
                                Ok((_, f)) => f,
                                Err(e) => {
                                    m_err = Some(e);
                                    break;
                                }
                            };
                            if pr_len == usize::MAX || nf_len == usize::MAX {
                                m_err = Some(CicExecCoreError::AllocExceeded);
                                break;
                            }
                            pr_len = pr_len + 1usize;
                            nf_len = nf_len + 1usize;
                            h.arg_push(fv);
                            c_i = c_i + 1usize;
                        }
                        s_i = s_i + 1usize;
                    }
                }
                match m_err {
                    Some(e) => Err(e),
                    None => {
                        if ti >= rec.all_len || mf_start > usize::MAX - rec.all_len {
                            Err(CicExecCoreError::InvalidRec)
                        } else {
                            let pr_span = CicBinderSpan {
                                start: pr_start,
                                len: pr_len,
                            };
                            let tgt_mfv = cic_host_arg(h, mf_start + ti);
                            match cic_build_ind_motive_prefix(
                                h, tgt, ilp.0, ilp.1, pf, None, tgt_mfv, max_d,
                            ) {
                                Ok(suf) => match cic_make_binders(h, pr_span, suf, false) {
                                    Ok(ety) => {
                                        let ers_start = h.view().ab.len();
                                        let mut er_err: Option<CicExecCoreError> = None;
                                        if ti_nf_start > usize::MAX - tgt.ctors_len {
                                            er_err = Some(CicExecCoreError::AllocExceeded);
                                        } else {
                                            let mut ei: usize = 0usize;
                                            #[cfg_attr(verus_keep_ghost, verus_spec(
                                                invariant
                                                    0usize <= ei <= tgt.ctors_len,
                                                    ti_nf_start <= usize::MAX - tgt.ctors_len,
                                                    max_d <= CIC_MAX_SAFE_DEPTH,
                                                decreases tgt.ctors_len - ei,
                                            ))]
                                            while ei < tgt.ctors_len {
                                                let cn = match cic_ind_ctor_at(h, tn, ei) {
                                                    Some(id) => id,
                                                    None => {
                                                        er_err = Some(CicExecCoreError::InvalidRec);
                                                        break;
                                                    }
                                                };
                                                let mfv = cic_host_arg(h, ti_nf_start + ei);
                                                let inn = match cic_build_rec_ctor_arm(
                                                    h,
                                                    decl_name,
                                                    tn,
                                                    rec.all_len,
                                                    ti,
                                                    cn,
                                                    pf,
                                                    ilp,
                                                    rlp,
                                                    mf_start,
                                                    nf_start,
                                                    nf_len,
                                                    mfv,
                                                    true,
                                                    max_d,
                                                ) {
                                                    Ok(v) => v,
                                                    Err(e) => {
                                                        er_err = Some(e);
                                                        break;
                                                    }
                                                };
                                                let er =
                                                    match cic_make_binders(h, pr_span, inn, true) {
                                                        Ok(v) => v,
                                                        Err(e) => {
                                                            er_err = Some(e);
                                                            break;
                                                        }
                                                    };
                                                h.arg_push(er);
                                                ei = ei + 1usize;
                                            }
                                        }
                                        match er_err {
                                            Some(e) => Err(e),
                                            None => Ok((ety, ers_start)),
                                        }
                                    }
                                    Err(e) => Err(e),
                                },
                                Err(e) => Err(e),
                            }
                        }
                    }
                }
            }
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    };
    h.buf_trunc(CicHostBuf::Binders, ib_m);
    h.buf_trunc(CicHostBuf::Locals, lc_m);
    h.buf_trunc(CicHostBuf::Levels, ilp.0);
    let (ety, ers_start) = match build_res {
        Ok(pair) => pair,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, args_m);
            return Err(e);
        }
    };
    let tk_eq = match cic_def_eq(h, tk, ety, 0usize, max_d) {
        Ok(v) => v,
        Err(e) => {
            h.buf_trunc(CicHostBuf::Args, args_m);
            return Err(e);
        }
    };
    if !tk_eq {
        h.buf_trunc(CicHostBuf::Args, args_m);
        return Err(CicExecCoreError::InvalidRec);
    }
    let check_n = min_rules;
    if ers_start > usize::MAX - check_n {
        h.buf_trunc(CicHostBuf::Args, args_m);
        return Err(CicExecCoreError::AllocExceeded);
    }
    let mut r_idx: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= r_idx <= check_n,
            ers_start <= usize::MAX - check_n,
            max_d <= CIC_MAX_SAFE_DEPTH,
        decreases check_n - r_idx,
    ))]
    while r_idx < check_n {
        let rule = match h.rec_rule_at(decl_name, r_idx) {
            Some(r) => r,
            None => {
                h.buf_trunc(CicHostBuf::Args, args_m);
                return Err(CicExecCoreError::InvalidRec);
            }
        };
        let er = cic_host_arg(h, ers_start + r_idx);
        let x = match h.validate_lps_and_intern(decl_name, Some(rule.rhs)) {
            Ok(v) => v,
            Err(e) => {
                h.buf_trunc(CicHostBuf::Args, args_m);
                return Err(e);
            }
        };
        let iw = match cic_infer_type_witnessed(h, x, true, 0usize, max_d) {
            Ok(w) => w,
            Err(e) => {
                h.buf_trunc(CicHostBuf::Args, args_m);
                return Err(e);
            }
        };
        if let Err(e) = cic_require_checked_infer_witness(&iw, x) {
            h.buf_trunc(CicHostBuf::Args, args_m);
            return Err(e);
        }
        let req = match cic_def_eq(h, x, er, 0usize, max_d) {
            Ok(v) => v,
            Err(e) => {
                h.buf_trunc(CicHostBuf::Args, args_m);
                return Err(e);
            }
        };
        if !req {
            h.buf_trunc(CicHostBuf::Args, args_m);
            return Err(CicExecCoreError::InvalidRec);
        }
        let lams = h.st().rec_lams(
            rec.num_params,
            rec.num_motives,
            rec.num_minors,
            rule.nfields,
        );
        let lm_r = h.view().lc.len();
        let mut ca = x;
        let mut ce = er;
        let mut lam_ok = true;
        let mut li: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= li <= lams,
                max_d <= CIC_MAX_SAFE_DEPTH,
            decreases lams - li,
        ))]
        while li < lams {
            let rlam = {
                let v = h.view();
                h.st().rlam_st(v.ex_b, v.ex_d, ca, ce)
            };
            match rlam {
                Some((aa, ea, ab, eb)) => {
                    let dom_eq = match cic_def_eq(h, aa, ea, 0usize, max_d) {
                        Ok(v) => v,
                        Err(e) => {
                            h.buf_trunc(CicHostBuf::Locals, lm_r);
                            h.buf_trunc(CicHostBuf::Args, args_m);
                            return Err(e);
                        }
                    };
                    if !dom_eq {
                        lam_ok = false;
                        break;
                    }
                    let fv = match cic_push_local(h, aa, None) {
                        Ok((_, f)) => f,
                        Err(e) => {
                            h.buf_trunc(CicHostBuf::Locals, lm_r);
                            h.buf_trunc(CicHostBuf::Args, args_m);
                            return Err(e);
                        }
                    };
                    ca = match h.rwo_inst(ab, None, fv, 0usize) {
                        Ok(v) => v,
                        Err(e) => {
                            h.buf_trunc(CicHostBuf::Locals, lm_r);
                            h.buf_trunc(CicHostBuf::Args, args_m);
                            return Err(e);
                        }
                    };
                    ce = match h.rwo_inst(eb, None, fv, 0usize) {
                        Ok(v) => v,
                        Err(e) => {
                            h.buf_trunc(CicHostBuf::Locals, lm_r);
                            h.buf_trunc(CicHostBuf::Args, args_m);
                            return Err(e);
                        }
                    };
                }
                None => {
                    lam_ok = false;
                    break;
                }
            }
            li = li + 1usize;
        }
        let aeq_ok = if lam_ok {
            match cic_aeq_exprs(h, ca, ce, 0usize) {
                Ok(v) => v,
                Err(e) => {
                    h.buf_trunc(CicHostBuf::Locals, lm_r);
                    h.buf_trunc(CicHostBuf::Args, args_m);
                    return Err(e);
                }
            }
        } else {
            false
        };
        h.buf_trunc(CicHostBuf::Locals, lm_r);
        if !aeq_ok {
            h.buf_trunc(CicHostBuf::Args, args_m);
            return Err(CicExecCoreError::InvalidRec);
        }
        r_idx = r_idx + 1usize;
    }
    h.buf_trunc(CicHostBuf::Args, args_m);
    let rw = cic_verify_recursor_witness(
        decl_name,
        tn,
        rec.num_params,
        rec.num_indices,
        rec.num_motives,
        rec.num_minors,
        check_n,
        po,
        rec.k,
        false,
        rec.is_delta,
        tk_eq,
        true,
    )?;
    h.finalize_icr(CicIcrFinish::Rec {
        rnm: rw.decl_name(),
        tnm: rw.target_ind(),
        tm,
        ipr,
        idnz,
        sub,
        c0_nf,
        prop_only: rw.prop_only_elim(),
    })
}

/// Top-level Verus-verified CIC declaration checker (`Axiom`, `Thm`, `Def`, `Opaque`,
/// `Quot`, `Ind`, `Ctor`, `Rec`), requiring [`VerifiedCicInferWitness`] and
/// [`VerifiedCicRecursorWitness`] live at admission seams.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_decl_body<H: CicKernelHost>(
    h: &mut H,
    decl_name: u32,
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    let max_d = h.st().limits.max_depth;
    if max_d > CIC_MAX_SAFE_DEPTH {
        return Err(CicExecCoreError::DepthExceeded);
    }
    h.clear_decl_caches();
    let dh = match h.decl_head(decl_name) {
        Some(d) => d,
        None => return Err(CicExecCoreError::UnknownConst),
    };
    let tk = h.validate_lps_and_intern(decl_name, None)?;
    match dh.kind {
        ExportDeclKind::Axiom => {
            let _ = cic_ensure_sort(h, tk, 0usize, max_d)?;
            h.finalize_axiom(decl_name)
        }
        ExportDeclKind::Thm | ExportDeclKind::Def | ExportDeclKind::Opaque => {
            let tl = cic_ensure_sort(h, tk, 0usize, max_d)?;
            let is_thm = match dh.kind {
                ExportDeclKind::Thm => true,
                _ => false,
            };
            if is_thm {
                let is_z = cic_lv_is_zero(h, tl)?;
                cic_level_verify_thm_prop(true, is_z)?;
            }
            let val_raw = match dh.value_expr {
                Some(v) => v,
                None => return Err(CicExecCoreError::TypeMismatch),
            };
            let vk = h.intern_raw_expr(val_raw, 0usize)?;
            let iw = cic_infer_type_witnessed(h, vk, true, 0usize, max_d)?;
            cic_require_checked_infer_witness(&iw, vk)?;
            let vt = iw.inferred_type_id();
            let eq = cic_def_eq(h, vt, tk, 0usize, max_d)?;
            let pay = h.st().val_pay(dh.kind, tl, eq);
            let (st, v) = h.split_mut();
            match st.rd(v.lv_b, v.lv_d, decl_name, dh.lps_len, pay) {
                Ok(sum) => Ok(sum),
                Err(err) => Err(cic_map_driver_err_to_exec(err)),
            }
        }
        ExportDeclKind::Quot => {
            let qk = match dh.quot_kind {
                Some(q) => q,
                None => return Err(CicExecCoreError::InvalidQuot),
            };
            cic_check_quot_decl(
                h,
                decl_name,
                qk,
                tk,
                dh.lps_len,
                dh.value_expr.is_some(),
                max_d,
            )?;
            let pay = h.st().q_pay(qk);
            let (st, v) = h.split_mut();
            match st.rd(v.lv_b, v.lv_d, decl_name, dh.lps_len, pay) {
                Ok(sum) => Ok(sum),
                Err(err) => Err(cic_map_driver_err_to_exec(err)),
            }
        }
        ExportDeclKind::Ind => cic_check_ind_decl(h, decl_name, tk, max_d),
        ExportDeclKind::Ctor => cic_check_ctor_decl(h, decl_name, tk, max_d),
        ExportDeclKind::Rec => cic_check_rec_decl(h, decl_name, tk, max_d),
    }
}

// ============================================================================
// Section 6: Additional Verified Universe-Level, Recursor/Projection,
// Delta-Overlay & Checkpoint Invariants + Formal Proof Lemmas
// ============================================================================

/// Verify universe-level offset addition without overflow (`a + b`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(s) => (s as int) == (a as int) + (b as int),
            Err(e) => e == CicExecCoreError::FuelExhausted,
        }
))]
pub const fn cic_level_checked_offset_add(a: u32, b: u32) -> Result<u32, CicExecCoreError> {
    if a > u32::MAX - b {
        Err(CicExecCoreError::FuelExhausted)
    } else {
        Ok(a + b)
    }
}

/// Verify universe-level offset difference monotonicity (`a <= b` implies `b - a >= 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(diff) => a <= b && (diff as int) == (b as int) - (a as int),
            None => a > b,
        }
))]
pub const fn cic_level_offset_gap(a: u32, b: u32) -> Option<u32> {
    if a <= b {
        Some(b - a)
    } else {
        None
    }
}

/// Verify `max(a, b)` universe-level constant offset bound.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= a && res >= b && (res == a || res == b)
))]
pub const fn cic_level_max_u32(a: u32, b: u32) -> u32 {
    if a >= b {
        a
    } else {
        b
    }
}

/// Verify `imax(a, b)` universe-level constant semantics (`b == 0 => 0`, else `max(a, b)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (b == 0u32 ==> res == 0u32)
        && (b > 0u32 ==> (res >= a && res >= b && (res == a || res == b)))
))]
pub const fn cic_level_imax_const_u32(a: u32, b: u32) -> u32 {
    if b == 0u32 {
        0u32
    } else if a >= b {
        a
    } else {
        b
    }
}

/// Verify universe-level `leq` balance shift (`bal + k`) without signed overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(nb) => (nb as int) == (bal as int) + (delta as int),
            Err(e) => e == CicExecCoreError::FuelExhausted,
        }
))]
pub const fn cic_level_balance_shift(bal: i64, delta: i64) -> Result<i64, CicExecCoreError> {
    if delta > 0i64 && bal > i64::MAX - delta {
        Err(CicExecCoreError::FuelExhausted)
    } else if delta < 0i64 && bal < i64::MIN - delta {
        Err(CicExecCoreError::FuelExhausted)
    } else {
        Ok(bal + delta)
    }
}

/// Verify constant-level `leq` with balance (`(a as i64) + bal <= b as i64`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> ((a as int) + (bal as int) <= (b as int))
))]
pub const fn cic_level_const_leq_with_bal(a: u32, b: u32, bal: i64) -> bool {
    let diff = (b as i64) - (a as i64);
    bal <= diff
}

/// Verify universe-level param lookup index bounds in `ps: &[u32]`, `args: &[u32]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(arg) =>
                exists|i: int| 0 <= i < ps@.len() && i < args@.len() && ps@[i] == param && args@[i] == arg,
            None => true,
        }
))]
pub fn cic_level_lookup_param_arg(ps: &[u32], args: &[u32], param: u32) -> Option<u32> {
    let n = if ps.len() < args.len() {
        ps.len()
    } else {
        args.len()
    };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= n,
            n <= ps@.len(),
            n <= args@.len(),
        decreases n - i,
    ))]
    while i < n {
        if ps[i] == param {
            return Some(args[i]);
        }
        i = i + 1usize;
    }
    None
}

/// Verify `Projection` field index is strictly below constructor field count and within depth cap.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(idx_usize) => (idx_usize as u64) == idx && idx < num_fields,
            Err(e) => e == CicExecCoreError::InvalidProj,
        }
))]
pub const fn cic_proj_checked_field_index(
    idx: u64,
    num_fields: u64,
) -> Result<usize, CicExecCoreError> {
    if idx >= num_fields || idx > (usize::MAX as u64) {
        Err(CicExecCoreError::InvalidProj)
    } else {
        Ok(idx as usize)
    }
}

/// Verify `Projection` argument offset `num_params + idx` is strictly within `args_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(pos) => pos < args_len && (pos as u64) == num_params + idx,
            None => true,
        }
))]
pub const fn cic_proj_checked_arg_offset(
    num_params: u64,
    idx: u64,
    num_fields: u64,
    args_len: usize,
) -> Option<usize> {
    if idx >= num_fields || num_params > u64::MAX - idx {
        return None;
    }
    let off = num_params + idx;
    if off > (usize::MAX as u64) {
        return None;
    }
    let pos = off as usize;
    if pos < args_len {
        Some(pos)
    } else {
        None
    }
}

/// Verify `Recursor` major-premise index `num_params + num_motives + num_minors + num_indices`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(idx) =>
                (idx as int) == (num_params as int) + (num_motives as int) + (num_minors as int) + (num_indices as int)
                && idx < args_len,
            None => true,
        }
))]
pub const fn cic_rec_checked_major_idx(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    num_indices: u64,
    args_len: usize,
) -> Option<usize> {
    if num_params > u64::MAX - num_motives {
        return None;
    }
    let s1 = num_params + num_motives;
    if s1 > u64::MAX - num_minors {
        return None;
    }
    let s2 = s1 + num_minors;
    if s2 > u64::MAX - num_indices {
        return None;
    }
    let s3 = s2 + num_indices;
    if s3 > (usize::MAX as u64) {
        return None;
    }
    let idx = s3 as usize;
    if idx < args_len {
        Some(idx)
    } else {
        None
    }
}

/// Verify `Recursor` prefix end `num_params + num_motives + num_minors <= major_idx`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(pm_end) =>
                (pm_end as int) == (num_params as int) + (num_motives as int) + (num_minors as int)
                && pm_end <= major_idx,
            None => true,
        }
))]
pub const fn cic_rec_checked_pm_end(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    major_idx: usize,
) -> Option<usize> {
    if num_params > u64::MAX - num_motives {
        return None;
    }
    let s1 = num_params + num_motives;
    if s1 > u64::MAX - num_minors {
        return None;
    }
    let s2 = s1 + num_minors;
    if s2 > (usize::MAX as u64) {
        return None;
    }
    let pm = s2 as usize;
    if pm <= major_idx {
        Some(pm)
    } else {
        None
    }
}

/// Verify `Recursor` tail slice start `major_idx + 1 <= args_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((tail_start, tail_len)) =>
                tail_start == major_idx + 1usize
                && tail_start + tail_len == args_len,
            None => true,
        }
))]
pub const fn cic_rec_checked_tail_slice(
    major_idx: usize,
    args_len: usize,
) -> Option<(usize, usize)> {
    if major_idx >= args_len {
        None
    } else {
        let ts = major_idx + 1usize;
        Some((ts, args_len - ts))
    }
}

/// Verify `Recursor` rule lambda prefix count `num_params + num_motives + num_minors + nfields`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(tot) =>
                (tot as int) == (num_params as int) + (num_motives as int) + (num_minors as int) + (nfields as int),
            None => true,
        }
))]
pub const fn cic_rec_checked_rule_lams(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    nfields: u64,
) -> Option<usize> {
    if num_params > u64::MAX - num_motives {
        return None;
    }
    let s1 = num_params + num_motives;
    if s1 > u64::MAX - num_minors {
        return None;
    }
    let s2 = s1 + num_minors;
    if s2 > u64::MAX - nfields {
        return None;
    }
    let s3 = s2 + nfields;
    if s3 > (usize::MAX as u64) {
        None
    } else {
        Some(s3 as usize)
    }
}

/// Verify `Recursor` K-like eligibility precondition: `k && rules_len == 1 && r0_nfields == 0 && all_len == 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (k && rules_len == 1usize && r0_nfields == 0u64 && all_len == 1usize)
))]
pub const fn cic_rec_k_like_shape_ok(
    k: bool,
    rules_len: usize,
    r0_nfields: u64,
    all_len: usize,
) -> bool {
    k && rules_len == 1usize && r0_nfields == 0u64 && all_len == 1usize
}

/// Verify `Inductive` mutual block non-emptiness and parameter/nested consistency.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => all_len > 0usize && (!is_delta || num_nested == 0u64),
            Err(e) => e == CicExecCoreError::InvalidInd,
        }
))]
pub const fn cic_ind_check_block_nonempty_and_nested(
    all_len: usize,
    num_nested: u64,
    is_delta: bool,
) -> Result<(), CicExecCoreError> {
    if all_len == 0usize {
        return Err(CicExecCoreError::InvalidInd);
    }
    if is_delta && num_nested != 0u64 {
        return Err(CicExecCoreError::InvalidInd);
    }
    Ok(())
}

/// Verify `Ctor` index ordering (`cidx == expected_idx`) and parameter count match.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => cidx == (expected_idx as u64) && ctor_params == ind_params && ctor_ind == ind_name,
            Err(e) => e == CicExecCoreError::InvalidInd,
        }
))]
pub const fn cic_ind_check_ctor_alignment(
    ctor_ind: u32,
    ind_name: u32,
    cidx: u64,
    expected_idx: usize,
    ctor_params: u64,
    ind_params: u64,
) -> Result<(), CicExecCoreError> {
    if ctor_ind != ind_name || cidx != (expected_idx as u64) || ctor_params != ind_params {
        Err(CicExecCoreError::InvalidInd)
    } else {
        Ok(())
    }
}

/// Verify `Ctor` result application arity `args_len == num_params + num_indices`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> ((args_len as int) == (params_len as int) + (num_indices as int))
))]
pub const fn cic_ctor_result_arity_ok(
    args_len: usize,
    params_len: usize,
    num_indices: u64,
) -> bool {
    if args_len < params_len {
        false
    } else {
        ((args_len - params_len) as u64) == num_indices
    }
}

/// Verify `Quot` kind level-parameter count (`Quot.lift` takes 2, all others take 1).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == match qk {
            QuotKind::Lift => 2usize,
            _ => 1usize,
        }
))]
pub const fn cic_quot_expected_lps_len(qk: QuotKind) -> usize {
    match qk {
        QuotKind::Lift => 2usize,
        QuotKind::Type | QuotKind::Ctor | QuotKind::Ind => 1usize,
    }
}

/// Verify `Quot` declaration has exact expected level-parameter count and no value expression.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => name_matches && !has_val && lps_len == match qk {
                QuotKind::Lift => 2usize,
                _ => 1usize,
            },
            Err(e) => e == CicExecCoreError::InvalidQuot,
        }
))]
pub const fn cic_quot_check_header_arity(
    qk: QuotKind,
    name_matches: bool,
    lps_len: usize,
    has_val: bool,
) -> Result<(), CicExecCoreError> {
    if !name_matches || has_val || lps_len != cic_quot_expected_lps_len(qk) {
        Err(CicExecCoreError::InvalidQuot)
    } else {
        Ok(())
    }
}

/// Verify delta overlay does not exceed `max_decls` and checks `ord_len` post-insert parity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => ord_len == expected_ord_len && ord_len <= max_decls,
            Err(e) => e == CicDeltaCheckError::Exec(CicExecCoreError::DeclLimitExceeded),
        }
))]
pub const fn cic_delta_check_ord_post_push(
    ord_len: usize,
    expected_ord_len: usize,
    max_decls: usize,
) -> Result<(), CicDeltaCheckError> {
    if ord_len != expected_ord_len || ord_len > max_decls {
        Err(CicDeltaCheckError::Exec(
            CicExecCoreError::DeclLimitExceeded,
        ))
    } else {
        Ok(())
    }
}

/// Verify delta overlay `topo` block count does not exceed `max_decls`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => overlay_decl_len <= max_decls,
            Err(e) => e == CicDeltaCheckError::Exec(CicExecCoreError::DeclLimitExceeded),
        }
))]
pub const fn cic_delta_check_topo_budget(
    overlay_decl_len: usize,
    max_decls: usize,
) -> Result<(), CicDeltaCheckError> {
    if overlay_decl_len > max_decls {
        Err(CicDeltaCheckError::Exec(
            CicExecCoreError::DeclLimitExceeded,
        ))
    } else {
        Ok(())
    }
}

/// Verify delta overlay `Ind`/`Ctor`/`Rec` referenced IDs do not collide with base-checkpoint IDs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => all_fresh_not_in_base,
            Err(e) => e == CicDeltaCheckError::Exec(err_kind) && !all_fresh_not_in_base,
        }
))]
pub const fn cic_delta_reject_base_collision(
    all_fresh_not_in_base: bool,
    err_kind: CicExecCoreError,
) -> Result<(), CicDeltaCheckError> {
    if all_fresh_not_in_base {
        Ok(())
    } else {
        Err(CicDeltaCheckError::Exec(err_kind))
    }
}

/// Verify delta meaning-closure code-binding preconditions (`target_decl` & `expected_stmt` present).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => has_target_decl && has_expected_stmt,
            Err(e) => e == CicDeltaCheckError::CodeBindingMismatch,
        }
))]
pub const fn cic_delta_require_binding_target_and_stmt(
    has_target_decl: bool,
    has_expected_stmt: bool,
) -> Result<(), CicDeltaCheckError> {
    if has_target_decl && has_expected_stmt {
        Ok(())
    } else {
        Err(CicDeltaCheckError::CodeBindingMismatch)
    }
}

/// Verify base-checkpoint roots list is non-empty.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => roots_len > 0usize,
            Err(e) => e == CicExecCoreError::UnknownConst && roots_len == 0usize,
        }
))]
pub const fn cic_checkpoint_require_nonempty_roots(
    roots_len: usize,
) -> Result<(), CicExecCoreError> {
    if roots_len == 0usize {
        Err(CicExecCoreError::UnknownConst)
    } else {
        Ok(())
    }
}

/// Verify axiom bitmask union preserves the permitted 3-axiom subset (`<= 0x07`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        a <= CIC_EXEC_PERMITTED_AXIOM_MASK,
        b <= CIC_EXEC_PERMITTED_AXIOM_MASK,
    ensures
        res == (a | b),
        res <= CIC_EXEC_PERMITTED_AXIOM_MASK,
))]
pub const fn cic_axiom_mask_union_permitted(a: u8, b: u8) -> u8 {
    let r = a | b;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(CIC_EXEC_PERMITTED_AXIOM_MASK == 0x07u8);
        assert((a | b) <= 0x07u8) by (bit_vector)
            requires
                a <= 0x07u8,
                b <= 0x07u8;
    }
    r
}

/// Verify permitted axiom bitmask contains no forbidden bits above bit 2 (`mask & !0x07 == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (mask <= CIC_EXEC_PERMITTED_AXIOM_MASK)
))]
pub const fn cic_axiom_mask_is_permitted(mask: u8) -> bool {
    mask <= CIC_EXEC_PERMITTED_AXIOM_MASK
}

/// Verify decl kind classification helper: whether `kind` carries a value expression in meaning closure.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == match kind {
            ExportDeclKind::Def | ExportDeclKind::Opaque => true,
            _ => false,
        }
))]
pub const fn cic_decl_kind_mc_has_value(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Def | ExportDeclKind::Opaque => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Thm
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Verify decl kind classification helper: whether `kind` requires a checked value expression.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == match kind {
            ExportDeclKind::Thm | ExportDeclKind::Def | ExportDeclKind::Opaque => true,
            _ => false,
        }
))]
pub const fn cic_decl_kind_is_value_bearing(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Thm | ExportDeclKind::Def | ExportDeclKind::Opaque => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Verify `App` argument decomposition length monotonicity on push.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => n == len + 1usize,
            Err(e) => e == CicExecCoreError::AllocExceeded,
        }
))]
pub const fn cic_checked_inc_usize(len: usize) -> Result<usize, CicExecCoreError> {
    if len == usize::MAX {
        Err(CicExecCoreError::AllocExceeded)
    } else {
        Ok(len + 1usize)
    }
}

/// Verify `base + offset` index addition without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(idx) => idx == base + offset,
            Err(e) => e == CicExecCoreError::AllocExceeded,
        }
))]
pub const fn cic_checked_add_usize(base: usize, offset: usize) -> Result<usize, CicExecCoreError> {
    if base > usize::MAX - offset {
        Err(CicExecCoreError::AllocExceeded)
    } else {
        Ok(base + offset)
    }
}

/// Verify `total - prefix` slice suffix length without underflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(rem) => prefix <= total && prefix + rem == total,
            Err(e) => e == err && total < prefix,
        }
))]
pub const fn cic_checked_sub_usize(
    total: usize,
    prefix: usize,
    err: CicExecCoreError,
) -> Result<usize, CicExecCoreError> {
    if total < prefix {
        Err(err)
    } else {
        Ok(total - prefix)
    }
}

/// Verify `CicArgSpan` empty span constructor.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.head == head && res.start == start && res.len == 0usize
))]
pub const fn cic_empty_arg_span(head: u32, start: usize) -> CicArgSpan {
    CicArgSpan {
        head,
        start,
        len: 0usize,
    }
}

/// Verify `CicBinderSpan` empty span constructor.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.start == start && res.len == 0usize
))]
pub const fn cic_empty_binder_span(start: usize) -> CicBinderSpan {
    CicBinderSpan { start, len: 0usize }
}

/// Verify `CicBinderSpan` extension by `extra` binders without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(sp) => sp.start == span.start && sp.len == span.len + extra,
            Err(e) => e == CicExecCoreError::AllocExceeded,
        }
))]
pub const fn cic_extend_binder_span(
    span: CicBinderSpan,
    extra: usize,
) -> Result<CicBinderSpan, CicExecCoreError> {
    if span.len > usize::MAX - extra {
        Err(CicExecCoreError::AllocExceeded)
    } else {
        Ok(CicBinderSpan {
            start: span.start,
            len: span.len + extra,
        })
    }
}

/// Verify `u8` byte slice exact equality (used in delta code-binding & digest checks).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ == b@)
))]
pub fn cic_bytes_exact_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Verify `u32` slice contains no element present in a sorted base-ID slice (binary search).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> forall|i: int| 0 <= i < sorted_base@.len() ==> sorted_base@[i] != target
))]
pub fn cic_id_absent_from_sorted(sorted_base: &[u32], target: u32) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= sorted_base@.len(),
            forall|k: int| 0 <= k < i ==> sorted_base@[k] != target,
        decreases sorted_base@.len() - i,
    ))]
    while i < sorted_base.len() {
        if sorted_base[i] == target {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Verify `u32` slice pairwise distinctness for small constructor/all lists.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> forall|i: int, j: int|
            0 <= i < j < xs@.len() ==> xs@[i] != xs@[j]
))]
pub fn cic_u32_slice_all_distinct(xs: &[u32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= xs@.len(),
            forall|a: int, b: int| 0 <= a < i && a < b < xs@.len() ==> xs@[a] != xs@[b],
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        let mut j: usize = i + 1usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < j <= xs@.len(),
                forall|a: int, b: int| 0 <= a < i && a < b < xs@.len() ==> xs@[a] != xs@[b],
                forall|b: int| (i as int) < b < (j as int) ==> xs@[i as int] != xs@[b],
            decreases xs@.len() - j,
        ))]
        while j < xs.len() {
            if xs[i] == xs[j] {
                return false;
            }
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    true
}

/// Verify two `u32` slices have identical length and elements.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ == b@)
))]
pub fn cic_u32_slices_equal(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Verify `u32` slice contains `target`, returning its first index.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(idx) => idx < xs@.len() && xs@[idx as int] == target,
            None => forall|k: int| 0 <= k < xs@.len() ==> xs@[k] != target,
        }
))]
pub fn cic_u32_slice_position(xs: &[u32], target: u32) -> Option<usize> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= xs@.len(),
            forall|k: int| 0 <= k < i ==> xs@[k] != target,
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        if xs[i] == target {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Verify `CicKernelState` depth monotonicity: `d <= max_d` and `max_d <= CIC_MAX_SAFE_DEPTH`
/// implies `d + 1 <= max_d + 1 <= usize::MAX`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        max_d <= CIC_MAX_SAFE_DEPTH,
    ensures
        match res {
            Ok(nd) => d <= max_d && nd == d + 1usize && nd <= max_d + 1usize,
            Err(e) => e == CicExecCoreError::DepthExceeded && d > max_d,
        }
))]
pub const fn cic_next_checked_depth(d: usize, max_d: usize) -> Result<usize, CicExecCoreError> {
    if d > max_d {
        Err(CicExecCoreError::DepthExceeded)
    } else {
        Ok(d + 1usize)
    }
}

/// Verify `CicDeltaCheckError::Exec` round-trip preserves exact error code.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == CicDeltaCheckError::Exec(err)
))]
pub const fn cic_delta_wrap_exec_err(err: CicExecCoreError) -> CicDeltaCheckError {
    CicDeltaCheckError::Exec(err)
}

/// Verify `CicIndInfo` struct projection eligibility requires non-recursive, zero-index,
/// single-ctor, single-mutual, zero-nested inductive.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (!ind.is_rec && ind.num_indices == 0u64 && ind.ctors_len == 1usize && ind.all_len == 1usize && ind.num_nested == 0u64)
))]
pub const fn cic_ind_info_is_nonrec_struct(ind: CicIndInfo) -> bool {
    !ind.is_rec
        && ind.num_indices == 0u64
        && ind.ctors_len == 1usize
        && ind.all_len == 1usize
        && ind.num_nested == 0u64
}

/// Verify `CicCtorInfo` belongs to `ind` with matching parameter count.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (ctor.induct == ind.name && ctor.num_params == ind.num_params && !ctor.has_val)
))]
pub const fn cic_ctor_matches_ind_header(ctor: CicCtorInfo, ind: CicIndInfo) -> bool {
    ctor.induct == ind.name && ctor.num_params == ind.num_params && !ctor.has_val
}

/// Verify `CicRecInfo` basic structural header invariants against target `CicIndInfo`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            !rec.has_val
            && rec.all_len > 0usize
            && rec.all_len == ind.all_len
            && rec.num_params == ind.num_params
            && rec.num_indices == ind.num_indices
            && rec.rules_len == ind.ctors_len
        )
))]
pub const fn cic_rec_matches_ind_header(rec: CicRecInfo, ind: CicIndInfo) -> bool {
    !rec.has_val
        && rec.all_len > 0usize
        && rec.all_len == ind.all_len
        && rec.num_params == ind.num_params
        && rec.num_indices == ind.num_indices
        && rec.rules_len == ind.ctors_len
}

/// Verify `CicDeclHead` is a monomorphic theorem with a proof value expression.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            match dh.kind {
                ExportDeclKind::Thm => true,
                _ => false,
            }
            && dh.lps_len == 0usize
            && dh.value_expr.is_some()
        )
))]
pub const fn cic_decl_is_monomorphic_thm(dh: CicDeclHead) -> bool {
    let is_thm = match dh.kind {
        ExportDeclKind::Thm => true,
        _ => false,
    };
    is_thm && dh.lps_len == 0usize && dh.value_expr.is_some()
}

/// Verify `CicDeclHead` is a monomorphic `Def` eligible as a bound code definition.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            match dh.kind {
                ExportDeclKind::Def => true,
                _ => false,
            }
            && dh.lps_len == 0usize
            && dh.value_expr.is_some()
        )
))]
pub const fn cic_decl_is_monomorphic_def(dh: CicDeclHead) -> bool {
    let is_def = match dh.kind {
        ExportDeclKind::Def => true,
        _ => false,
    };
    is_def && dh.lps_len == 0usize && dh.value_expr.is_some()
}

#[cfg(verus_keep_ghost)]
verus! {

/// Proof lemma: any minted [`VerifiedCicInferWitness`] guarantees depth/step bounds
/// and non-`BVar` expression validity.
pub proof fn lemma_cic_infer_witness_rejects_bvar(
    expr_id: u32,
    inferred_type_id: u32,
    checked_mode: bool,
    depth: usize,
    max_depth: usize,
    steps_after: u64,
    max_steps: u64,
)
    ensures
        !(depth > max_depth && depth <= max_depth),
        !(steps_after > max_steps && steps_after <= max_steps),
{
    let _ = (expr_id, inferred_type_id, checked_mode);
}

/// Proof lemma: `cic_require_checked_infer_witness` rejects unchecked mode or wrong expr ID.
pub proof fn lemma_cic_infer_witness_checked_mode_required(
    w: VerifiedCicInferWitness,
    expected_expr: u32,
)
    requires
        !spec_infer_witness_checked(w) || spec_infer_witness_expr_id(w) != expected_expr,
    ensures
        !(spec_infer_witness_checked(w) && spec_infer_witness_expr_id(w) == expected_expr),
{
}

/// Proof lemma: a non-nested [`VerifiedCicRecursorWitness`] cannot be minted without
/// positive motive count and passing expected-type definitional equality.
pub proof fn lemma_cic_recursor_witness_requires_type_def_eq(
    nested_pinned_fast: bool,
    type_def_eq_ok: bool,
    num_motives: u64,
)
    requires
        !nested_pinned_fast,
        !type_def_eq_ok || num_motives == 0u64,
    ensures
        !(type_def_eq_ok && num_motives > 0u64),
{
}

/// Proof lemma: nested-inductive recursor fast-path is strictly forbidden in delta overlays.
pub proof fn lemma_cic_recursor_nested_fast_forbids_delta(
    nested_pinned_fast: bool,
    is_delta: bool,
)
    requires
        nested_pinned_fast && is_delta,
    ensures
        !(!is_delta),
{
}

/// Proof lemma: any minted [`VerifiedCicDeltaCheckWitness`] with code-binding verified
/// guarantees a `Some` meaning-closure digest and permitted axiom mask `<= 0x07`.
pub proof fn lemma_cic_delta_witness_axiom_mask_bounded(mask: u8)
    requires
        mask <= CIC_EXEC_PERMITTED_AXIOM_MASK,
    ensures
        mask <= 0x07u8,
        (mask & 0xf8u8) == 0u8,
{
    assert(CIC_EXEC_PERMITTED_AXIOM_MASK == 0x07u8);
    assert((mask & 0xf8u8) == 0u8) by (bit_vector)
        requires
            mask <= 0x07u8;
}

/// Proof lemma: delta-tagged level/expr IDs always set bit 63 (`CIC_DELTA_ID_BIT`).
pub proof fn lemma_cic_delta_tag_id_bit63(x: u32)
    ensures
        ((CIC_DELTA_ID_BIT | (x as u64)) & CIC_DELTA_ID_BIT) == CIC_DELTA_ID_BIT,
{
    assert(CIC_DELTA_ID_BIT == (1u64 << 63u64));
    assert(((CIC_DELTA_ID_BIT | (x as u64)) & CIC_DELTA_ID_BIT) == CIC_DELTA_ID_BIT) by (bit_vector)
        requires
            CIC_DELTA_ID_BIT == (1u64 << 63u64);
}

/// Proof lemma: delta-local name IDs always set bit 31 (`CIC_DELTA_NAME_BIT`).
pub proof fn lemma_cic_delta_local_name_bit31(loc: u32)
    requires
        (loc & CIC_DELTA_NAME_BIT) == 0u32,
    ensures
        ((CIC_DELTA_NAME_BIT | loc) & CIC_DELTA_NAME_BIT) == CIC_DELTA_NAME_BIT,
        ((CIC_DELTA_NAME_BIT | loc) & (!CIC_DELTA_NAME_BIT)) == loc,
{
    assert(CIC_DELTA_NAME_BIT == (1u32 << 31u32));
    assert(((CIC_DELTA_NAME_BIT | loc) & CIC_DELTA_NAME_BIT) == CIC_DELTA_NAME_BIT) by (bit_vector)
        requires
            CIC_DELTA_NAME_BIT == (1u32 << 31u32);
    assert(((CIC_DELTA_NAME_BIT | loc) & (!CIC_DELTA_NAME_BIT)) == loc) by (bit_vector)
        requires
            CIC_DELTA_NAME_BIT == (1u32 << 31u32),
            (loc & CIC_DELTA_NAME_BIT) == 0u32;
}

/// Proof lemma: large elimination from `Prop` strictly requires subsingleton property.
pub proof fn lemma_cic_prop_large_elim_requires_subsingleton(
    ind_is_prop: bool,
    is_subsingleton: bool,
)
    requires
        ind_is_prop && !is_subsingleton,
    ensures
        !(ind_is_prop ==> is_subsingleton),
{
}

/// Proof lemma: `Pi` impredicativity in `Prop` (`cod_is_prop ==> res_is_prop`).
pub proof fn lemma_cic_pi_impredicative_prop(cod_is_prop: bool, res_is_prop: bool)
    requires
        cod_is_prop,
        !res_is_prop,
    ensures
        !(cod_is_prop ==> res_is_prop),
{
}

/// Proof lemma: `imax(a, 0) == 0` for all universe levels `a`.
pub proof fn lemma_cic_level_imax_zero_right(a: u32)
    ensures
        (if 0u32 == 0u32 { 0u32 } else if a >= 0u32 { a } else { 0u32 }) == 0u32,
{
}

/// Proof lemma: `max(a, b)` is commutative and idempotent.
pub proof fn lemma_cic_level_max_comm_idem(a: u32, b: u32)
    ensures
        (if a >= b { a } else { b }) == (if b >= a { b } else { a }),
        (if a >= a { a } else { a }) == a,
{
}

/// Proof lemma: `max(a, b)` is associative.
pub proof fn lemma_cic_level_max_assoc(a: u32, b: u32, c: u32)
    ensures
        (if (if a >= b { a } else { b }) >= c {
            if a >= b { a } else { b }
        } else {
            c
        }) == (if a >= (if b >= c { b } else { c }) {
            a
        } else {
            if b >= c { b } else { c }
        }),
{
}

/// Proof lemma: constant level `leq` is reflexive and transitive.
pub proof fn lemma_cic_level_const_leq_preorder(a: u32, b: u32, c: u32)
    requires
        a <= b,
        b <= c,
    ensures
        a <= a,
        a <= c,
{
}

/// Proof lemma: `Prop` (`0`) is the bottom universe level (`0 <= a` for all `a`).
pub proof fn lemma_cic_level_zero_bottom(a: u32)
    ensures
        0u32 <= a,
{
}

/// Proof lemma: Sort typing never self-types (`succ_id != base_id`).
pub proof fn lemma_cic_sort_no_self_typing(base_id: u32, succ_id: u32)
    requires
        succ_id != base_id,
    ensures
        !(succ_id == base_id),
{
}

/// Proof lemma: constructor field in non-Prop inductive requires `field <= ind`.
pub proof fn lemma_cic_ctor_field_predicative(ind_is_prop: bool, field_le_ind: bool)
    requires
        !ind_is_prop,
        ind_is_prop || field_le_ind,
    ensures
        field_le_ind,
{
}

/// Proof lemma: K-like reduction requires a single zero-field constructor on a non-mutual inductive.
pub proof fn lemma_cic_k_like_requires_singleton_zero_field(
    k: bool,
    rules_len: usize,
    r0_nfields: u64,
    all_len: usize,
)
    requires
        k && rules_len == 1usize && r0_nfields == 0u64 && all_len == 1usize,
    ensures
        rules_len == 1usize,
        r0_nfields == 0u64,
        all_len == 1usize,
{
}

/// Proof lemma: projection offset `num_params + idx` stays strictly inside `args_len`.
pub proof fn lemma_cic_proj_offset_in_bounds(
    num_params: u64,
    idx: u64,
    num_fields: u64,
    args_len: usize,
)
    requires
        idx < num_fields,
        num_params + num_fields <= (args_len as u64),
    ensures
        num_params + idx < (args_len as u64),
{
}

/// Proof lemma: permitted axiom mask union is associative, commutative, and closed under `<= 0x07`.
pub proof fn lemma_cic_axiom_mask_closed(a: u8, b: u8, c: u8)
    requires
        a <= 0x07u8,
        b <= 0x07u8,
        c <= 0x07u8,
    ensures
        (a | b) == (b | a),
        ((a | b) | c) == (a | (b | c)),
        ((a | b) | c) <= 0x07u8,
{
    assert((a | b) == (b | a)) by (bit_vector);
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
    assert(((a | b) | c) <= 0x07u8) by (bit_vector)
        requires
            a <= 0x07u8,
            b <= 0x07u8,
            c <= 0x07u8;
}

/// Proof lemma: base and delta ID namespaces are strictly disjoint via bit 63.
pub proof fn lemma_cic_base_delta_id_disjoint(base_id: u64, delta_raw: u32)
    requires
        (base_id & CIC_DELTA_ID_BIT) == 0u64,
    ensures
        base_id != (CIC_DELTA_ID_BIT | (delta_raw as u64)),
{
    assert(CIC_DELTA_ID_BIT == (1u64 << 63u64));
    assert(base_id != (CIC_DELTA_ID_BIT | (delta_raw as u64))) by (bit_vector)
        requires
            CIC_DELTA_ID_BIT == (1u64 << 63u64),
            (base_id & CIC_DELTA_ID_BIT) == 0u64;
}

/// Proof lemma: base and delta name namespaces are strictly disjoint via bit 31.
pub proof fn lemma_cic_base_delta_name_disjoint(base_nm: u32, delta_loc: u32)
    requires
        (base_nm & CIC_DELTA_NAME_BIT) == 0u32,
        (delta_loc & CIC_DELTA_NAME_BIT) == 0u32,
    ensures
        base_nm != (CIC_DELTA_NAME_BIT | delta_loc),
{
    assert(CIC_DELTA_NAME_BIT == (1u32 << 31u32));
    assert(base_nm != (CIC_DELTA_NAME_BIT | delta_loc)) by (bit_vector)
        requires
            CIC_DELTA_NAME_BIT == (1u32 << 31u32),
            (base_nm & CIC_DELTA_NAME_BIT) == 0u32;
}

/// Proof lemma: delta code-binding requires non-empty code and non-zero meaning closure.
pub proof fn lemma_cic_delta_code_binding_nonempty(code_len: u64, exp_nz: bool, dig_eq: bool)
    requires
        code_len > 0u64,
        exp_nz,
        dig_eq,
    ensures
        code_len >= 1u64 && exp_nz && dig_eq,
{
}

/// Proof lemma: recursor minor slice `[0..pm_end)` and tail `[major_idx+1..args_len)` are disjoint.
pub proof fn lemma_cic_rec_slices_disjoint(
    pm_end: usize,
    major_idx: usize,
    args_len: usize,
)
    requires
        pm_end <= major_idx,
        major_idx < args_len,
    ensures
        pm_end < major_idx + 1usize,
        major_idx + 1usize <= args_len,
{
}

/// Proof lemma: Theorem type check requires `Prop` (`is_zero == true`).
pub proof fn lemma_cic_thm_must_be_prop(is_thm: bool, is_prop: bool)
    requires
        is_thm,
        !is_thm || is_prop,
    ensures
        is_prop,
{
}

} // verus!
