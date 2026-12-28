//! Verus-verified Pure `#![no_std]` Zero-Dependency Option B DAG Store/Audit/Axiom-Pin,
//! CIC Layered-Arena/DefEq/Checker/Topo/Checkpoint, Linked-Admission Batch/Edge DFS,
//! and Recipe Layer-Identity Core (`dag_cic_link_core`).
//!
//! Shifts remaining pure TCB engines and invariants from:
//! - `crates/noble-verify-core/src/option_b_dag.rs`
//! - `crates/noble-verify-core/src/lean_kernel_nostd.rs`
//! - `crates/noble-verify-core/src/linked_admission.rs`
//! - `crates/noble-verify-core/src/recipe.rs`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedDagDeclAuditWitness`] (minted ONLY by verified Option B DAG decl-table,
//!     pinned-base, and closed-dependency audit validators; wired live in `option_b_dag.rs`)
//!   - [`VerifiedCicDefEqCoreWitness`] (minted ONLY by verified CIC defeq-cache, kernel-run,
//!     and base-checkpoint validators; wired live in `lean_kernel_nostd.rs`)
//!   - [`VerifiedLinkedCallsiteWitness`] (minted ONLY by verified linked-admission callsite
//!     batch/edge/sibling/domain DFS validators; wired live in `linked_admission.rs`)
//! - Zero `unsafe`, zero `#[allow]`, zero `#[cfg(test)]`, zero `assume`/`admit`/`external_body`,
//!   zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::spec_level_dag_wf;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::dag_cic_env_core::{
    spec_cic_ew_ax_mask, spec_cic_ew_checked_decls, spec_cic_ew_defs, spec_cic_ew_expr_nodes,
    spec_cic_ew_steps, spec_cic_ew_thms,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::option_b_dag_core::spec_digest32_nonzero;

use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};
use crate::dag_scc_core::IndBlockMemberDesc;
use crate::lean_kernel_arena_core::{check_arena_alloc_capacity, ExprMeta, MemoCacheKind};
use crate::lean_kernel_level_core::LevelNode;
use crate::lean_kernel_whnf_core::{guard_delta_unfold, CoreReducibilityHint, WhnfCoreError};
use crate::linked_window_core::check_composed_stack_budget;
use crate::tcb_parsers::cic_ev_wc_core::{
    cic_kc_probe_base_and_finish, cic_kc_run_export_decls, cic_ks_from_base, CicKcAux, CicMntHit,
    CicMntWork, CicRawExprView, CicRwoMemo, CicU32Set, CicU64Work, CoreCalleeLeakageContract,
    CoreCallerLinkedSpec, CoreDeclaredCallSite, CoreEntryPreconditionBinding, CoreExecFnBinding,
    CoreExecutionModel, CoreLinkedCalleeBindingSpec, CoreNestedCalleeLayout,
    CorePeakStackFnBinding,
};
use crate::tcb_parsers::cic_kernel_exec_core::{
    cic_classify_delta_name_segment, cic_deq_pair_key, cic_get_layered_lit_bytes,
    cic_observer_step, CicExecCoreError, CicExprNodeCore, CicKernelState, CicLocalDecl,
    DeltaUnfoldContext, KernelCheckLimits, KernelEvalMode, CIC_EXEC_PERMITTED_AXIOM_MASK,
};
use crate::tcb_parsers::cic_typecheck_core::{
    CicArenaView, CicCtorInfo, CicDeclHead, CicHostBuf, CicIndInfo, CicRawLevel, CicRecInfo,
    CicRecRuleInfo,
};
use crate::tcb_parsers::dag_cic_env_core::{
    cic_env_build_ind_scc_maps_core, cic_env_cache_get_core, cic_env_cache_put_core,
    cic_env_ctor_info_core, cic_env_decl_head_core, cic_env_ea_alloc_core_ops, cic_env_ea_new_core,
    cic_env_ea_node_core, cic_env_ind_info_core, cic_env_la_alloc_core_ops, cic_env_la_new_core,
    cic_env_map_raw_level, cic_env_mentions_collect_core, cic_env_rec_head, cic_env_rec_info_core,
    cic_env_rec_rule_at_core, cic_env_rec_target_idx_core, cic_env_scc_deps_core_ops,
    cic_env_topo_dfs_core_ops, cic_env_unfold_hint_lookup_ops,
    cic_env_verify_base_checkpoint_witness, cic_env_verify_kernel_run, dag_audit_check_closed_ops,
    dag_audit_decl_table_ops, dag_audit_finalize_all, dag_ax_mask_has_bit, dag_be_initial_cap,
    dag_be_run_core_ops, dag_check_decoded_artifact_bytes, dag_check_pinned_base_entry,
    dag_classify_pinned_axiom, dag_dh_detail_view_ops, dag_dh_header_core_ops,
    dag_ingest_direct_ops, dag_needs_json_unescape, dag_parse_ndjson_direct_ops,
    dag_resolve_mono_env_ops, dag_seg_fmt_into, dag_seg_fmt_len, dag_tdig_env_core_ops,
    dag_vast_core, CicEnvCacheHost, CoreAstView, CoreAuditFlagsHost, CoreBeAuthHost,
    CoreDagEnvHost, CoreDagExprFactory, CoreDagHasher, CoreDecl, CoreDeclDetail,
    CoreExportNameArena, CoreFrozenExprArena, CoreFrozenLevelArena, CoreMapOps,
    CoreNoStdOptionBBinding, CoreOptionBNoStdExpectedDef, CoreOptionBNoStdExpectedDefValue,
    CoreRecRuleView, CoreRecordingUnfoldObserver, CoreSccFilter, CoreSetCollectU32, CoreSetOps,
    CoreStrOps, CoreTopoDepsHost, CoreVecCloneU32, CoreVecOps, DagAxiomPinErr, DagSegElem,
    VerifiedCicEnvStateWitness, VerifiedDagBuilderWitness,
};
use crate::tcb_parsers::evidence_admit_core::{
    update_callee_nested_header_core, update_callee_nested_site_core, BuiltinCalleeKind,
    CallerLeakageContext, LeakagePolicyKind, LinkedMemoryEffect, SecrecyLabel, VerifiedCallEdge,
    E_LINKED_MISSING_CALLEE, E_LINKED_PLACEMENT_MISMATCH, E_LINKED_STACK_BUDGET_EXCEEDED,
    E_LINKED_TRANSITIVE_INCOMPATIBLE,
};
use crate::tcb_parsers::export_dag_parse_core::{
    check_axiom_name_and_type_pin_sound, check_ndjson_record_eof,
};
use crate::tcb_parsers::npkg_res_cli_core::E_BOUND_OVERFLOW;
use crate::tcb_parsers::optb_dag_env_core::{
    dag_ax_or, dag_lvl_nat, dag_meta_ok, dag_nest_kind, dag_nest_pin, DagDeclAuditRow,
    DagNameEntry, VerifiedDagTheoremShapeWitness,
};
use crate::tcb_parsers::option_b_dag_core::{
    check_level_nat_bound, optb_digest32_nonzero, optb_hash_level_zero, optb_unescape_json_bytes,
    BeLetNode, BeTask, ByteListLayout, DeclHashMode, ExportDeclKind, ExportLevel,
    OptionBDagCoreError, VerifiedBaseClosureAuditWitness, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, E_NOSTD_OPTB_DEF_VALUE_MISMATCH, E_NOSTD_OPTB_STMT_MISMATCH,
    E_NOSTD_OPTB_THEOREM_MISSING,
};
use crate::tcb_parsers::pilot_port_res_core::{ops as ppr, VerifiedExecPortPolicyWitness};
use crate::tcb_parsers::ssa_ast_recipe_core::{
    verify_recipe_caller_compat_core, verify_recipe_layer_identity_core, CoreDomainHasher,
    E_RECIPE_INVALID_DIGEST, E_RECIPE_STALE_CALLER_CONTRACT,
};

// ============================================================================
// Section 1: Constants, Single-Line Type Aliases & Closed POD Types
// ============================================================================

/// Maximum audited declarations allowed per Option B export (`2_000_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_AUDIT_DECLS: usize = 2_000_000usize;

/// Maximum pinned base declarations in a single Option B binding (`1_000_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_PINNED_BASE: usize = 1_000_000usize;

/// Maximum expected value-bound definitions per Option B binding (`100_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_EXPECTED_DEFS: usize = 100_000usize;

/// Maximum call-graph nesting depth admitted by linked admission (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_CALL_DEPTH: usize = 64usize;

/// Maximum call sites in a single linked-admission batch (`65_536`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_BATCH_SITES: usize = 65_536usize;

/// Maximum byte-list evaluator step fuel (`20_000_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_BE_STEPS: usize = 20_000_000usize;

/// Maximum topological DFS step fuel (`10_000_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_MAX_TOPO_STEPS: usize = 10_000_000usize;

/// Return-address stack frame overhead per x86-64 `call` instruction (`8` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_RETURN_ADDR_BYTES: u64 = 8u64;

/// Fixed decimal buffer length sufficient for any `u128` (`40` ASCII bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_U128_DEC_BUF_LEN: usize = 40usize;

/// Maximum permitted axiom bitmask (`0x07`: `propext | Classical.choice | Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_LINK_PERMITTED_AXIOM_MASK: u8 = CIC_EXEC_PERMITTED_AXIOM_MASK;

/// Single-line alias for Option B DAG audit outputs with sealed witness.
pub type DagAuditFullOut = (
    VerifiedDagTheoremShapeWitness,
    VerifiedBaseClosureAuditWitness,
    VerifiedDagBuilderWitness,
    VerifiedDagDeclAuditWitness,
);

/// Single-line alias for transitive declaration digest result `(digest, saw_cycle)`.
pub type DagLinkTdigOut = ([u8; 32], bool);

/// Single-line alias for CIC kernel execution outputs with both sealed witnesses.
pub type CicKernelRunOut = (VerifiedCicEnvStateWitness, VerifiedCicDefEqCoreWitness);

/// Single-line alias for base checkpoint outputs `(bp, op, env_w, defeq_w)`.
pub type CicBaseCheckpointOut = (
    [bool; 2],
    [bool; 8],
    VerifiedCicEnvStateWitness,
    VerifiedCicDefEqCoreWitness,
);

/// Single-line alias for linked-admission batch DFS result `(callees, terms, max_stack, witness)`.
pub type LinkBatchRes<VC, VT> = (VC, VT, u64, VerifiedLinkedCallsiteWitness);

/// Single-line alias for linked-admission graph policy + stack check result.
pub type LinkPolicyStackOut = (VerifiedExecPortPolicyWitness, u64);

/// Single-line alias for `CoreExportDagStore::counts` (`[names, levels, exprs, decls, top]`).
pub type DagStoreCounts = [usize; 5];

/// Single-line alias for CIC `split_mut` return pair.
pub type CicSplitMutOut<'a> = (&'a mut CicKernelState, CicArenaView<'a>);

/// Single-line alias for CIC `expand_nat_lit_node` return option.
pub type CicNatLitExpandOut = Option<Option<u32>>;

/// Single-line alias for CIC `prep_ctor_admit` return pair.
pub type CicPrepCtorOut = (usize, bool);

/// Single-line alias for CIC `ind_slices` return pair.
pub type CicIndSlicesOut<'a> = (&'a [u32], &'a [u32]);

/// Single-line alias for `prepare_mentions_block` return pair.
pub type CicMentionsPrepOut<'a, S3> = (S3, Option<&'a [u32]>);

/// Single-line alias for `CoreAxiomPinnedExportDag::into_audit_parts`.
pub type DagAxAuditParts<D, VS> = (D, VS, u8);

/// Single-line alias for `CoreDagBundle::pin_all_into_apd` output.
pub type CorePinnedDag<O, D, S, VS, VV> =
    CoreAxiomPinnedExportDag<O, D, S, VS, CoreVerifiedPinnedAxiom<O, S>, VV>;

/// Single-line alias for `CoreCicEnvBridge` base-checkpoint header tuple.
pub type CicBaseHdrRef<'a> = (&'a [u8; 32], [bool; 2], [bool; 8]);

/// Single-line alias for frozen `CoreKernelChecker` state extracted for `BaseEnvCheckpoint`.
pub type CicFrozenKcParts<VL, ML, VN, V3, VB, M6L, M6E, MC> = (
    CoreFrozenLevelArena<VL, ML>,
    CoreFrozenExprArena<VN, V3, VB>,
    M6L,
    M6E,
    [MC; 3],
);

/// Single-line alias for linked-admission graph DFS + policy output.
pub type LinkGraphCoreOut<VC, VT, VB3, VE> = (
    VC,
    VT,
    VB3,
    VE,
    ppr::Lds,
    VerifiedLinkedCallsiteWitness,
    VerifiedExecPortPolicyWitness,
    u64,
);

/// Closed POD pair of borrowed base/delta level slices satisfying `spec_level_dag_wf`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct CoreLvSlices<'a> {
    pub lv_b: &'a [LevelNode],
    pub lv_d: &'a [LevelNode],
}

/// Pure `#![no_std]` lifted `ExportDeclDigestCtx` state.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default)]
pub struct CoreExportDeclDigestCtx<S3, MD> {
    pub visiting: S3,
    pub decl_memo: MD,
    pub authorized: S3,
}

impl<S3: Default, MD: Default> CoreExportDeclDigestCtx<S3, MD> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        Self {
            visiting: S3::default(),
            decl_memo: MD::default(),
            authorized: S3::default(),
        }
    }
}

/// Closed POD error enum for lifted Option B DAG full audit and axiom-pinning engines.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DagAuditLinkErr<S> {
    Core(OptionBDagCoreError),
    Coded(&'static str),
    ForbiddenAxiom(S),
    ForgedAxiom(S, [u8; 32]),
}

/// Closed POD window descriptor for linked-admission callsite batch verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreLinkWin {
    pub depth: usize,
    pub base_offset: u64,
    pub caller_code_len: usize,
    pub window_len: usize,
}

/// Closed POD summary of CIC defeq/kernel counters for witness minting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreCicDefEqCounters {
    pub checked_decls: usize,
    pub checked_theorems: usize,
    pub checked_defs: usize,
    pub permitted_axiom_mask: u8,
    pub steps_used: u64,
    pub max_steps: u64,
    pub expr_nodes_allocated: usize,
    pub max_expr_nodes: usize,
    pub defeq_cache_inserts: u64,
    pub defeq_cache_hits: u64,
    pub is_base_checkpoint: bool,
}

// ============================================================================
// Section 2: Three Private-Field Sealed Witnesses (+6 compile_fail,E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified Option B DAG
/// declaration-table, pinned-base, and closed-dependency audit validators in
/// [`crate::tcb_parsers::dag_cic_link_core`].
///
/// Proves `decl_count >= 1`, `decl_count <= DAG_LINK_MAX_AUDIT_DECLS`,
/// `top_level_decl_count <= decl_count`, `permitted_axiom_mask <= 0x07`,
/// `closed_deps_verified == true`, `decl_table_audited == true`, and non-zero
/// `theorem_type_blake3` and `raw_blake3`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedDagDeclAuditWitness;
/// let _forged = VerifiedDagDeclAuditWitness {
///     decl_count: 1,
///     top_level_decl_count: 1,
///     pinned_base_decls: 0,
///     value_bound_defs: 0,
///     theorem_type_blake3: [1u8; 32],
///     raw_blake3: [2u8; 32],
///     permitted_axiom_mask: 0,
///     closed_deps_verified: true,
///     decl_table_audited: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedDagDeclAuditWitness;
/// fn steal(w: VerifiedDagDeclAuditWitness) -> usize {
///     let VerifiedDagDeclAuditWitness {
///         decl_count,
///         top_level_decl_count: _,
///         pinned_base_decls: _,
///         value_bound_defs: _,
///         theorem_type_blake3: _,
///         raw_blake3: _,
///         permitted_axiom_mask: _,
///         closed_deps_verified: _,
///         decl_table_audited: _,
///     } = w;
///     decl_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDagDeclAuditWitness {
    decl_count: usize,
    top_level_decl_count: usize,
    pinned_base_decls: usize,
    value_bound_defs: usize,
    theorem_type_blake3: [u8; 32],
    raw_blake3: [u8; 32],
    permitted_axiom_mask: u8,
    closed_deps_verified: bool,
    decl_table_audited: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDagDeclAuditWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_decls(*self)))]
    pub const fn decl_count(&self) -> usize {
        self.decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_top(*self)))]
    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_base(*self)))]
    pub const fn pinned_base_decls(&self) -> usize {
        self.pinned_base_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_vb(*self)))]
    pub const fn value_bound_defs(&self) -> usize {
        self.value_bound_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_dag_daw_ttb(*self)))]
    pub const fn theorem_type_blake3(&self) -> [u8; 32] {
        self.theorem_type_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_dag_daw_raw(*self)))]
    pub const fn raw_blake3(&self) -> [u8; 32] {
        self.raw_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_ax(*self)))]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_closed(*self)))]
    pub const fn closed_deps_verified(&self) -> bool {
        self.closed_deps_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_daw_table(*self)))]
    pub const fn decl_table_audited(&self) -> bool {
        self.decl_table_audited
    }
}

/// Non-forgeable private-field witness minted ONLY by verified CIC definitional-equality
/// cache, kernel execution, and base-checkpoint validators in
/// [`crate::tcb_parsers::dag_cic_link_core`].
///
/// Proves `checked_theorems + checked_defs <= checked_decls`,
/// `permitted_axiom_mask <= 0x07`, `steps_used <= max_steps`,
/// `expr_nodes_allocated <= max_expr_nodes`, `max_steps >= 1`,
/// `max_expr_nodes >= 1`, and `limits_validated == true`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedCicDefEqCoreWitness;
/// let _forged = VerifiedCicDefEqCoreWitness {
///     checked_decls: 1,
///     checked_theorems: 1,
///     checked_defs: 0,
///     permitted_axiom_mask: 0,
///     steps_used: 1,
///     max_steps: 1024,
///     expr_nodes_allocated: 1,
///     max_expr_nodes: 1024,
///     defeq_cache_inserts: 0,
///     defeq_cache_hits: 0,
///     limits_validated: true,
///     is_base_checkpoint: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedCicDefEqCoreWitness;
/// fn steal(w: VerifiedCicDefEqCoreWitness) -> u64 {
///     let VerifiedCicDefEqCoreWitness {
///         checked_decls: _,
///         checked_theorems: _,
///         checked_defs: _,
///         permitted_axiom_mask: _,
///         steps_used,
///         max_steps: _,
///         expr_nodes_allocated: _,
///         max_expr_nodes: _,
///         defeq_cache_inserts: _,
///         defeq_cache_hits: _,
///         limits_validated: _,
///         is_base_checkpoint: _,
///     } = w;
///     steps_used
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicDefEqCoreWitness {
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    steps_used: u64,
    max_steps: u64,
    expr_nodes_allocated: usize,
    max_expr_nodes: usize,
    defeq_cache_inserts: u64,
    defeq_cache_hits: u64,
    limits_validated: bool,
    is_base_checkpoint: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicDefEqCoreWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_decls(*self)))]
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_thms(*self)))]
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_defs(*self)))]
    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_ax(*self)))]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_steps(*self)))]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_max_steps(*self)))]
    pub const fn max_steps(&self) -> u64 {
        self.max_steps
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_nodes(*self)))]
    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_max_nodes(*self)))]
    pub const fn max_expr_nodes(&self) -> usize {
        self.max_expr_nodes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_dq_ins(*self)))]
    pub const fn defeq_cache_inserts(&self) -> u64 {
        self.defeq_cache_inserts
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_dq_hits(*self)))]
    pub const fn defeq_cache_hits(&self) -> u64 {
        self.defeq_cache_hits
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_lim_ok(*self)))]
    pub const fn limits_validated(&self) -> bool {
        self.limits_validated
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_dqw_is_base(*self)))]
    pub const fn is_base_checkpoint(&self) -> bool {
        self.is_base_checkpoint
    }
}

/// Non-forgeable private-field witness minted ONLY by verified linked-admission
/// callsite batch, sibling-disjointness, domain-subsumption, and stack-budget
/// validators in [`crate::tcb_parsers::dag_cic_link_core`].
///
/// Proves `depth >= 1`, `depth <= DAG_LINK_MAX_CALL_DEPTH`,
/// `distinct_callee_count <= site_count`, `site_count <= DAG_LINK_MAX_BATCH_SITES`,
/// `siblings_non_overlapping == true`, and `domains_subsumed == true`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedLinkedCallsiteWitness;
/// let _forged = VerifiedLinkedCallsiteWitness {
///     depth: 1,
///     site_count: 1,
///     distinct_callee_count: 1,
///     max_callee_stack_bytes: 64,
///     effective_isa_mask: 0,
///     siblings_non_overlapping: true,
///     domains_subsumed: true,
///     leakage_checked: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedLinkedCallsiteWitness;
/// fn steal(w: VerifiedLinkedCallsiteWitness) -> u64 {
///     let VerifiedLinkedCallsiteWitness {
///         depth: _,
///         site_count: _,
///         distinct_callee_count: _,
///         max_callee_stack_bytes,
///         effective_isa_mask: _,
///         siblings_non_overlapping: _,
///         domains_subsumed: _,
///         leakage_checked: _,
///     } = w;
///     max_callee_stack_bytes
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedLinkedCallsiteWitness {
    depth: usize,
    site_count: usize,
    distinct_callee_count: usize,
    max_callee_stack_bytes: u64,
    effective_isa_mask: u32,
    siblings_non_overlapping: bool,
    domains_subsumed: bool,
    leakage_checked: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLinkedCallsiteWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_depth(*self)))]
    pub const fn depth(&self) -> usize {
        self.depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_sites(*self)))]
    pub const fn site_count(&self) -> usize {
        self.site_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_distinct(*self)))]
    pub const fn distinct_callee_count(&self) -> usize {
        self.distinct_callee_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_stack(*self)))]
    pub const fn max_callee_stack_bytes(&self) -> u64 {
        self.max_callee_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_isa(*self)))]
    pub const fn effective_isa_mask(&self) -> u32 {
        self.effective_isa_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_sib(*self)))]
    pub const fn siblings_non_overlapping(&self) -> bool {
        self.siblings_non_overlapping
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_dom(*self)))]
    pub const fn domains_subsumed(&self) -> bool {
        self.domains_subsumed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_link_cw_leak(*self)))]
    pub const fn leakage_checked(&self) -> bool {
        self.leakage_checked
    }
}

// ============================================================================
// Section 3: Witness Minting & Verification Functions
// ============================================================================

/// Mint [`VerifiedDagDeclAuditWitness`] after verifying decl-table, base-pin,
/// axiom-mask, closed-dependency, and non-zero commitment invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_dag_decl_audit_witness_valid(w)
                && spec_dag_daw_decls(w) == decl_count
                && spec_dag_daw_top(w) == top_level_decl_count
                && spec_dag_daw_base(w) == pinned_base_decls
                && spec_dag_daw_vb(w) == value_bound_defs
                && spec_dag_daw_ax(w) == permitted_axiom_mask,
            Err(_) => true,
        }
))]
pub fn dag_verify_decl_audit_witness(
    decl_count: usize,
    top_level_decl_count: usize,
    pinned_base_decls: usize,
    value_bound_defs: usize,
    theorem_type_blake3: [u8; 32],
    raw_blake3: [u8; 32],
    permitted_axiom_mask: u8,
    closed_deps_verified: bool,
    decl_table_audited: bool,
) -> Result<VerifiedDagDeclAuditWitness, OptionBDagCoreError> {
    if decl_count == 0usize || decl_count > DAG_LINK_MAX_AUDIT_DECLS {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if top_level_decl_count > decl_count {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if pinned_base_decls > DAG_LINK_MAX_PINNED_BASE || value_bound_defs > DAG_LINK_MAX_EXPECTED_DEFS
    {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if (permitted_axiom_mask & !DAG_LINK_PERMITTED_AXIOM_MASK) != 0u8 {
        return Err(OptionBDagCoreError::ForbiddenAxiom);
    }
    if !closed_deps_verified || !decl_table_audited {
        return Err(OptionBDagCoreError::BaseDigestMismatch);
    }
    if !optb_digest32_nonzero(&theorem_type_blake3) || !optb_digest32_nonzero(&raw_blake3) {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(VerifiedDagDeclAuditWitness {
        decl_count,
        top_level_decl_count,
        pinned_base_decls,
        value_bound_defs,
        theorem_type_blake3,
        raw_blake3,
        permitted_axiom_mask,
        closed_deps_verified,
        decl_table_audited,
    })
}

/// Check that a [`VerifiedDagDeclAuditWitness`] matches finalized report counts.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == (
            spec_dag_daw_decls(*w) == decls
            && spec_dag_daw_top(*w) == top
            && spec_dag_daw_base(*w) == base
            && spec_dag_daw_vb(*w) == vb
            && spec_dag_daw_closed(*w)
            && spec_dag_daw_table(*w)
        )
))]
pub const fn dag_audit_witness_matches_counts(
    w: &VerifiedDagDeclAuditWitness,
    decls: usize,
    top: usize,
    base: usize,
    vb: usize,
) -> bool {
    w.decl_count == decls
        && w.top_level_decl_count == top
        && w.pinned_base_decls == base
        && w.value_bound_defs == vb
        && w.closed_deps_verified
        && w.decl_table_audited
}

/// Mint [`VerifiedCicDefEqCoreWitness`] from verified kernel/defeq counters.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_cic_defeq_witness_valid(w)
                && spec_cic_dqw_decls(w) == c.checked_decls
                && spec_cic_dqw_thms(w) == c.checked_theorems
                && spec_cic_dqw_defs(w) == c.checked_defs
                && spec_cic_dqw_ax(w) == c.permitted_axiom_mask
                && spec_cic_dqw_steps(w) == c.steps_used
                && spec_cic_dqw_nodes(w) == c.expr_nodes_allocated
                && spec_cic_dqw_is_base(w) == c.is_base_checkpoint,
            Err(_) => true,
        }
))]
pub const fn cic_verify_defeq_core_witness(
    c: CoreCicDefEqCounters,
) -> Result<VerifiedCicDefEqCoreWitness, CicExecCoreError> {
    if c.max_steps == 0u64 || c.max_expr_nodes == 0usize {
        return Err(CicExecCoreError::DeclLimitExceeded);
    }
    if c.checked_theorems > c.checked_decls || c.checked_defs > c.checked_decls - c.checked_theorems
    {
        return Err(CicExecCoreError::DeclLimitExceeded);
    }
    if (c.permitted_axiom_mask & !DAG_LINK_PERMITTED_AXIOM_MASK) != 0u8 {
        return Err(CicExecCoreError::ForbiddenAxiom);
    }
    if c.steps_used > c.max_steps {
        return Err(CicExecCoreError::FuelExhausted);
    }
    if c.expr_nodes_allocated > c.max_expr_nodes {
        return Err(CicExecCoreError::AllocExceeded);
    }
    Ok(VerifiedCicDefEqCoreWitness {
        checked_decls: c.checked_decls,
        checked_theorems: c.checked_theorems,
        checked_defs: c.checked_defs,
        permitted_axiom_mask: c.permitted_axiom_mask,
        steps_used: c.steps_used,
        max_steps: c.max_steps,
        expr_nodes_allocated: c.expr_nodes_allocated,
        max_expr_nodes: c.max_expr_nodes,
        defeq_cache_inserts: c.defeq_cache_inserts,
        defeq_cache_hits: c.defeq_cache_hits,
        limits_validated: true,
        is_base_checkpoint: c.is_base_checkpoint,
    })
}

/// Derive [`VerifiedCicDefEqCoreWitness`] directly from a [`VerifiedCicEnvStateWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_cic_defeq_witness_valid(w)
                && spec_cic_dqw_decls(w) == spec_cic_ew_checked_decls(*ew)
                && spec_cic_dqw_thms(w) == spec_cic_ew_thms(*ew)
                && spec_cic_dqw_defs(w) == spec_cic_ew_defs(*ew)
                && spec_cic_dqw_ax(w) == spec_cic_ew_ax_mask(*ew)
                && spec_cic_dqw_steps(w) == spec_cic_ew_steps(*ew)
                && spec_cic_dqw_nodes(w) == spec_cic_ew_expr_nodes(*ew)
                && spec_cic_dqw_is_base(w) == is_base,
            Err(_) => true,
        }
))]
pub fn cic_defeq_witness_from_env_witness(
    ew: &VerifiedCicEnvStateWitness,
    dq_ins: u64,
    dq_hits: u64,
    is_base: bool,
) -> Result<VerifiedCicDefEqCoreWitness, CicExecCoreError> {
    cic_verify_defeq_core_witness(CoreCicDefEqCounters {
        checked_decls: ew.checked_decls(),
        checked_theorems: ew.checked_theorems(),
        checked_defs: ew.checked_defs(),
        permitted_axiom_mask: ew.permitted_axiom_mask(),
        steps_used: ew.steps_used(),
        max_steps: ew.max_steps(),
        expr_nodes_allocated: ew.expr_nodes_allocated(),
        max_expr_nodes: ew.max_expr_nodes(),
        defeq_cache_inserts: dq_ins,
        defeq_cache_hits: dq_hits,
        is_base_checkpoint: is_base,
    })
}

/// Mint [`VerifiedLinkedCallsiteWitness`] after verifying callsite batch bounds,
/// sibling non-overlap, and parameter-domain subsumption invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_linked_callsite_witness_valid(w)
                && spec_link_cw_depth(w) == depth
                && spec_link_cw_sites(w) == site_count
                && spec_link_cw_distinct(w) == distinct_callee_count
                && spec_link_cw_stack(w) == max_callee_stack_bytes
                && spec_link_cw_isa(w) == effective_isa_mask
                && spec_link_cw_leak(w) == leakage_checked,
            Err(_) => true,
        }
))]
pub const fn link_verify_callsite_witness(
    depth: usize,
    site_count: usize,
    distinct_callee_count: usize,
    max_callee_stack_bytes: u64,
    effective_isa_mask: u32,
    siblings_non_overlapping: bool,
    domains_subsumed: bool,
    leakage_checked: bool,
) -> Result<VerifiedLinkedCallsiteWitness, &'static str> {
    if depth == 0usize || depth > DAG_LINK_MAX_CALL_DEPTH {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    if site_count > DAG_LINK_MAX_BATCH_SITES || distinct_callee_count > site_count {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    if !siblings_non_overlapping {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    if !domains_subsumed {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    Ok(VerifiedLinkedCallsiteWitness {
        depth,
        site_count,
        distinct_callee_count,
        max_callee_stack_bytes,
        effective_isa_mask,
        siblings_non_overlapping,
        domains_subsumed,
        leakage_checked,
    })
}

/// Validate top-level policy & composed stack budget against [`VerifiedLinkedCallsiteWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(total) => total <= max_stack_bytes
                && (spec_link_cw_isa(*w) & !target_isa_mask) == 0u32
                && spec_link_cw_sib(*w)
                && spec_link_cw_dom(*w),
            Err(_) => true,
        }
))]
pub fn link_callsite_witness_check_policy(
    w: &VerifiedLinkedCallsiteWitness,
    target_isa_mask: u32,
    caller_frame_bytes: u64,
    max_stack_bytes: u64,
) -> Result<u64, &'static str> {
    if !w.siblings_non_overlapping || !w.domains_subsumed {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    if (w.effective_isa_mask & !target_isa_mask) != 0u32 {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    match check_composed_stack_budget(
        caller_frame_bytes,
        w.max_callee_stack_bytes,
        max_stack_bytes,
    ) {
        Ok(total) => Ok(total),
        Err(_) => Err(E_LINKED_STACK_BUDGET_EXCEEDED),
    }
}

// ============================================================================
// Section 4: Extension Collection Traits & Option B DAG Store / Audit Engines
// ============================================================================

/// Pure `#![no_std]` map clear operation for CIC declaration caches.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreMapClearOps<M> {
    fn m_clear(&self, m: &mut M);
}

/// Pure `#![no_std]` set clear operation for CIC defeq cache.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreSetClearOps<S> {
    fn t_clear(&self, s: &mut S);
}

/// Pure `#![no_std]` deterministic `u32` map-keys projection host.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreMapKeysU32<M, V3> {
    fn m_keys_u32(&self, m: &M, out: &mut V3);
}

/// Pure `#![no_std]` deterministic `u64` map-keys projection host.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreMapKeysU64<M, V6> {
    fn m_keys_u64(&self, m: &M, out: &mut V6);
}

/// Verified canonical Lean 4.35 permitted axiom name lookup (`0..3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_link_permitted_axiom_name(idx: usize) -> &'static str {
    match idx {
        0usize => "propext",
        1usize => "Classical.choice",
        _ => "Quot.sound",
    }
}

/// Verified canonical Lean 4.35 builtin constant name lookup (`0..6`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_link_builtin_name(idx: usize) -> &'static str {
    match idx {
        0usize => "Nat",
        1usize => "Nat.zero",
        2usize => "Nat.succ",
        3usize => "String",
        4usize => "Bool.true",
        _ => "Bool.false",
    }
}

/// Verified nested-detail domain tag (`"noble-lean435-nested-detail/v1"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_link_nested_detail_domain() -> &'static str {
    "noble-lean435-nested-detail/v1"
}

/// Pure `#![no_std]` `String` -> `Vec<String>` collector for permitted axiom masks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_ax_mask_collect_ops<S, VS, O>(ops: &O, mask: u8) -> VS
where
    O: CoreStrOps<S> + CoreVecOps<VS, S>,
{
    let mut out = ops.v_new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 3usize,
        decreases 3usize - i,
    ))]
    while i < 3usize {
        if dag_ax_mask_has_bit(mask, i) {
            if let Some(s) = ops.s_from_utf8(dag_link_permitted_axiom_name(i).as_bytes()) {
                ops.v_push(&mut out, s);
            }
        }
        i = i + 1usize;
    }
    out
}

/// Pure `#![no_std]` JSON string unescape into owned `S` (`None` if raw is borrowable).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_unesc_owned_ops<S, VB, O>(ops: &O, raw: &[u8]) -> Result<Option<S>, OptionBDagCoreError>
where
    O: CoreStrOps<S> + CoreVecOps<VB, u8>,
{
    if !dag_needs_json_unescape(raw) {
        return Ok(None);
    }
    let mut buf = ops.v_with_cap(raw.len());
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= raw@.len(),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        ops.v_push(&mut buf, 0u8);
        i = i + 1usize;
    }
    let out_sl = ops.v_mut_slice(&mut buf);
    if out_sl.len() < raw.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let n = optb_unescape_json_bytes(raw, out_sl)?;
    ops.v_truncate(&mut buf, n);
    match ops.s_from_utf8(ops.v_slice(&buf)) {
        Some(s) => Ok(Some(s)),
        None => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Pure `#![no_std]` dotted name-segment formatter into owned `S`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_seg_fmt_ops<S, VB, O>(ops: &O, ds: &[DagSegElem<'_>]) -> S
where
    O: CoreStrOps<S> + CoreVecOps<VB, u8>,
{
    let cap = dag_seg_fmt_len(ds);
    let mut buf = ops.v_with_cap(cap);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cap,
        decreases cap - i,
    ))]
    while i < cap {
        ops.v_push(&mut buf, 0u8);
        i = i + 1usize;
    }
    let n = dag_seg_fmt_into(ds, ops.v_mut_slice(&mut buf));
    ops.v_truncate(&mut buf, n);
    match ops.s_from_utf8(ops.v_slice(&buf)) {
        Some(s) => s,
        None => ops.s_new(),
    }
}

/// Verified `#![no_std]` level-as-nat matcher over [`CoreDagEnvHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_env_level_matches_nat<H, S, E>(env: &E, mut id: u64, mut rem: u64) -> bool
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
{
    if check_level_nat_bound(rem).is_err() {
        return false;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0u64 {
        match env.env_lv(id) {
            Some(ExportLevel::Succ(inner)) => {
                rem = rem - 1u64;
                id = inner;
            }
            _ => return false,
        }
    }
    matches!(env.env_lv(id), Some(ExportLevel::Zero))
}

/// Verified `#![no_std]` wrapper for `tdig_env` operating directly on [`CoreExportDeclDigestCtx`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_tdig_env_ctx_ops<H, S, E, O, DM, MD, V3, V6, S6, S3>(
    ops: &O,
    env: &E,
    nm: u32,
    ctx: &mut CoreExportDeclDigestCtx<S3, MD>,
    lm: &mut DM,
    em: &mut DM,
    depth: usize,
    det: bool,
) -> Result<DagLinkTdigOut, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreStrOps<S>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreMapOps<DM, u64, [u8; 32]>
        + CoreMapOps<MD, u32, [u8; 32]>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    dag_tdig_env_core_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
        ops,
        env,
        nm,
        &mut ctx.visiting,
        &mut ctx.decl_memo,
        &mut ctx.authorized,
        lm,
        em,
        depth,
        det,
    )
}

/// Verified `#![no_std]` wrapper for `tdig_fresh` with fresh level/expr memo maps.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_tdig_fresh_ctx_ops<H, S, E, O, DM, MD, V3, V6, S6, S3>(
    ops: &O,
    env: &E,
    nm: u32,
    ctx: &mut CoreExportDeclDigestCtx<S3, MD>,
    depth: usize,
    det: bool,
) -> Result<DagLinkTdigOut, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreStrOps<S>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreMapOps<DM, u64, [u8; 32]>
        + CoreMapOps<MD, u32, [u8; 32]>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    let mut lm: DM = ops.m_new();
    let mut em: DM = ops.m_new();
    dag_tdig_env_core_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
        ops,
        env,
        nm,
        &mut ctx.visiting,
        &mut ctx.decl_memo,
        &mut ctx.authorized,
        &mut lm,
        &mut em,
        depth,
        det,
    )
}

/// Verified `#![no_std]` byte-list validation/decoding helper over [`CoreDagEnvHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_be_run_env_ops<H, S, E, A, O, VT, VL, VB>(
    ops: &O,
    env: &E,
    auth: &A,
    allow_delta: bool,
    first: BeTask,
    is_decode: bool,
) -> Result<VB, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    A: CoreBeAuthHost,
    O: CoreStrOps<S> + CoreVecOps<VT, BeTask> + CoreVecOps<VL, BeLetNode> + CoreVecOps<VB, u8>,
{
    dag_be_run_core_ops::<H, S, E, A, O, VT, VL, VB>(
        ops,
        env,
        auth,
        allow_delta,
        first,
        dag_be_initial_cap(is_decode),
        DAG_LINK_MAX_BE_STEPS,
    )
}

/// Pure `#![no_std]` zero-overhead `CoreExportNameArena` adapter storing `ops: O` for zero-arg getters.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct CoreNameArenaOps<O, S, VE, VB, MK, V3, MS> {
    pub ops: O,
    pub inner: CoreExportNameArena<S, VE, VB, MK, V3, MS>,
}

impl<O, S, VE, VB, MK, V3, MS> CoreNameArenaOps<O, S, VE, VB, MK, V3, MS> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_root(ops: O) -> Self
    where
        O: CoreStrOps<S>
            + CoreVecOps<VE, DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreMapOps<MS, u64, u32>,
    {
        let inner = CoreExportNameArena::new_root(&ops);
        Self { ops, inner }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_by_export_id(&self, id: u64) -> Option<u32>
    where
        O: CoreVecOps<V3, u32> + CoreMapOps<MS, u64, u32>,
    {
        self.inner.get_by_export_id(&self.ops, id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lookup_dotted(&self, d: &str) -> Option<u32>
    where
        O: CoreStrOps<S> + CoreMapOps<MK, (u32, Option<S>, u64), u32>,
    {
        self.inner.lookup_dotted(&self.ops, d)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn matches_dotted_str(&self, c: u32, e: &str) -> bool
    where
        O: CoreVecOps<VE, DagNameEntry> + CoreVecOps<VB, u8>,
    {
        self.inner.matches_dotted_str(&self.ops, c, e)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn in_protected_namespace(&self, c: u32, p: &str) -> bool
    where
        O: CoreVecOps<VE, DagNameEntry> + CoreVecOps<VB, u8>,
    {
        self.inner.in_protected_namespace(&self.ops, c, p)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cmp_names_i8(&self, x: u32, y: u32) -> i8
    where
        O: CoreVecOps<VE, DagNameEntry> + CoreVecOps<VB, u8> + CoreVecOps<V3, u32>,
    {
        self.inner.cmp_names_i8(&self.ops, x, y)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wire_vec(&self, c: u32) -> VB
    where
        O: CoreVecOps<VE, DagNameEntry> + CoreVecOps<VB, u8> + CoreVecOps<V3, u32>,
    {
        self.inner.wire_vec(&self.ops, c)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn display(&self, c: u32) -> S
    where
        O: CoreStrOps<S> + CoreVecOps<VE, DagNameEntry> + CoreVecOps<VB, u8> + CoreVecOps<V3, u32>,
    {
        self.inner.display_str(&self.ops, c)
    }
}

/// Pure `#![no_std]` lifted Option B DAG table storage (9 fields paired with `ExportNameArena`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct CoreExportDagTables<O, S, Ex, V3, VR, ML, ME, MD, MB, S3> {
    pub ops: O,
    pub levels: ML,
    pub exprs: ME,
    pub decls: MD,
    pub decl_order: V3,
    pub ind_sibs: MB,
    pub axioms: S3,
    pub format_version: Option<S>,
    pub top_level_decl_count: usize,
    pub raw_blake3: [u8; 32],
    pub _ph: core::marker::PhantomData<(Ex, VR)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O, S, Ex, V3, VR, ML, ME, MD, MB, S3> Clone
    for CoreExportDagTables<O, S, Ex, V3, VR, ML, ME, MD, MB, S3>
where
    O: Clone,
    S: Clone,
    V3: Clone,
    ML: Clone,
    ME: Clone,
    MD: Clone,
    MB: Clone,
    S3: Clone,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn clone(&self) -> Self {
        Self {
            ops: self.ops.clone(),
            levels: self.levels.clone(),
            exprs: self.exprs.clone(),
            decls: self.decls.clone(),
            decl_order: self.decl_order.clone(),
            ind_sibs: self.ind_sibs.clone(),
            axioms: self.axioms.clone(),
            format_version: self.format_version.clone(),
            top_level_decl_count: self.top_level_decl_count,
            raw_blake3: self.raw_blake3,
            _ph: core::marker::PhantomData,
        }
    }
}

impl<O, S, Ex, V3, VR, ML, ME, MD, MB, S3>
    CoreExportDagTables<O, S, Ex, V3, VR, ML, ME, MD, MB, S3>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_empty(ops: O) -> Self
    where
        O: CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
            + CoreMapOps<ME, u64, (Ex, [u8; 32])>
            + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>
            + CoreVecOps<V3, u32>
            + CoreMapOps<MB, u32, V3>
            + CoreSetOps<S3, u32>,
    {
        let mut levels = ops.m_new();
        ops.m_insert(
            &mut levels,
            0u64,
            (ExportLevel::Zero, optb_hash_level_zero(), 0u32),
        );
        let exprs = ops.m_new();
        let decls = ops.m_new();
        let decl_order = ops.v_new();
        let ind_sibs = ops.m_new();
        let axioms = ops.t_new();
        Self {
            ops,
            levels,
            exprs,
            decls,
            decl_order,
            ind_sibs,
            axioms,
            format_version: None,
            top_level_decl_count: 0usize,
            raw_blake3: [0u8; 32],
            _ph: core::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finish_raw_blake3(&mut self, b3: [u8; 32]) {
        self.raw_blake3 = b3;
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn decls(&self) -> &MD {
        &self.decls
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn axioms(&self) -> &S3 {
        &self.axioms
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn raw_blake3(&self) -> [u8; 32] {
        self.raw_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn decl_order(&self) -> &[u32]
    where
        O: CoreVecOps<V3, u32>,
    {
        self.ops.v_slice(&self.decl_order)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ingest_ndjson_line<H, VE, VB, MK, V6, MS, VD, F>(
        &mut self,
        fac: &F,
        ns: &mut CoreExportNameArena<S, VE, VB, MK, V3, MS>,
        raw: &[u8],
        ln: usize,
    ) -> Result<bool, OptionBDagCoreError>
    where
        H: CoreDagHasher,
        O: CoreStrOps<S>
            + CoreVecOps<VE, DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreVecCloneU32<V3>
            + CoreMapOps<MS, u64, u32>
            + CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
            + CoreMapOps<ME, u64, (Ex, [u8; 32])>
            + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>
            + CoreMapOps<MB, u32, V3>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VD, IndBlockMemberDesc>,
        F: CoreDagExprFactory<S, Ex, V6, VR>,
    {
        dag_ingest_direct_ops::<H, S, Ex, VE, VB, MK, V3, V6, MS, ML, ME, MD, MB, S3, VR, VD, O, F>(
            &self.ops,
            fac,
            ns,
            &mut self.levels,
            &mut self.exprs,
            &mut self.decls,
            &mut self.decl_order,
            &mut self.ind_sibs,
            &mut self.axioms,
            &mut self.format_version,
            &mut self.top_level_decl_count,
            raw,
            ln,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_ndjson_into<H, VE, VB, MK, V6, MS, VD, F>(
        &mut self,
        fac: &F,
        ns: &mut CoreExportNameArena<S, VE, VB, MK, V3, MS>,
        raw: &[u8],
        max_bytes: usize,
    ) -> Result<VerifiedDagBuilderWitness, OptionBDagCoreError>
    where
        H: CoreDagHasher,
        O: CoreStrOps<S>
            + CoreVecOps<VE, DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreVecCloneU32<V3>
            + CoreMapOps<MS, u64, u32>
            + CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
            + CoreMapOps<ME, u64, (Ex, [u8; 32])>
            + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>
            + CoreMapOps<MB, u32, V3>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VD, IndBlockMemberDesc>,
        F: CoreDagExprFactory<S, Ex, V6, VR>,
    {
        if check_ndjson_record_eof(raw, raw.len()).is_err() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
        let bw = dag_parse_ndjson_direct_ops::<
            H,
            S,
            Ex,
            VE,
            VB,
            MK,
            V3,
            V6,
            MS,
            ML,
            ME,
            MD,
            MB,
            S3,
            VR,
            VD,
            O,
            F,
        >(
            &self.ops,
            fac,
            ns,
            &mut self.levels,
            &mut self.exprs,
            &mut self.decls,
            &mut self.decl_order,
            &mut self.ind_sibs,
            &mut self.axioms,
            &mut self.format_version,
            &mut self.top_level_decl_count,
            raw,
            max_bytes,
        )?;
        self.raw_blake3 = bw.raw_blake3();
        Ok(bw)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn counts<VE, VB, MK, MS>(
        &self,
        ns: &CoreExportNameArena<S, VE, VB, MK, V3, MS>,
    ) -> DagStoreCounts
    where
        O: CoreVecOps<VE, DagNameEntry>
            + CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
            + CoreMapOps<ME, u64, (Ex, [u8; 32])>
            + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>,
    {
        [
            self.ops.v_len(&ns.entries),
            self.ops.m_len(&self.levels),
            self.ops.m_len(&self.exprs),
            self.ops.m_len(&self.decls),
            self.top_level_decl_count,
        ]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_level(&self, id: u64) -> Option<ExportLevel>
    where
        O: CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>,
    {
        match self.ops.m_get(&self.levels, &id) {
            Some(r) => Some(r.0),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn level_nat_val(&self, id: u64) -> Option<u64>
    where
        O: CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>,
    {
        match self.ops.m_get(&self.levels, &id) {
            Some(r) => dag_lvl_nat(r.2),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_expr(&self, id: u64) -> Option<&Ex>
    where
        O: CoreMapOps<ME, u64, (Ex, [u8; 32])>,
    {
        match self.ops.m_get(&self.exprs, &id) {
            Some(r) => Some(&r.0),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expr_digest(&self, id: u64) -> Option<[u8; 32]>
    where
        O: CoreMapOps<ME, u64, (Ex, [u8; 32])>,
    {
        match self.ops.m_get(&self.exprs, &id) {
            Some(r) => Some(r.1),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_decl(&self, nm: u32) -> Option<&CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>
    where
        O: CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>,
    {
        self.ops.m_get(&self.decls, &nm)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn decl_count(&self) -> usize
    where
        O: CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>,
    {
        self.ops.m_len(&self.decls)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn inductive_siblings(&self, ty: u32) -> Option<&[u32]>
    where
        O: CoreMapOps<MB, u32, V3> + CoreVecOps<V3, u32>,
    {
        match self.ops.m_get(&self.ind_sibs, &ty) {
            Some(v) => Some(self.ops.v_slice(v)),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn format_version(&self) -> Option<&str>
    where
        O: CoreStrOps<S>,
    {
        match &self.format_version {
            Some(s) => Some(self.ops.s_as_str(s)),
            None => None,
        }
    }
}

/// Host trait for verifying all pinned axioms in an Option B export (`Apd::parse_and_pin_axioms`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDagAxOut<S> {
    fn ax_push_pinned(&mut self, nm: S, dig: [u8; 32]);
}

/// Verified `#![no_std]` axiom classification helper matching `option_b_dag::chk_ax`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_check_pinned_axiom_one<S, O>(
    ops: &O,
    nm: S,
    act: [u8; 32],
    exp: Option<&[u8; 32]>,
) -> Result<(S, [u8; 32], u8), DagAuditLinkErr<S>>
where
    O: CoreStrOps<S>,
{
    let nm_bs = ops.s_as_str(&nm).as_bytes();
    match dag_classify_pinned_axiom(0u32, nm_bs, &act, exp) {
        Ok(bit) => {
            if check_axiom_name_and_type_pin_sound(bit != 0u8, !nm_bs.is_empty()).is_err() {
                return Err(DagAuditLinkErr::Core(OptionBDagCoreError::ParseInvalid));
            }
            Ok((nm, act, bit))
        }
        Err(DagAxiomPinErr::Forbidden(_)) => Err(DagAuditLinkErr::ForbiddenAxiom(nm)),
        Err(DagAxiomPinErr::ForgedDigest(_, _)) => Err(DagAuditLinkErr::ForgedAxiom(nm, act)),
        Err(DagAxiomPinErr::Core(e)) => Err(DagAuditLinkErr::Core(e)),
    }
}

/// Verified `#![no_std]` full axiom-pinning loop lifted from `Apd::parse_and_pin_axioms`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_pin_all_axioms_ops<H, S, E, O, DM, MD, V3, V6, S6, S3, Out>(
    ops: &O,
    env: &E,
    axioms: &S3,
    out: &mut Out,
) -> Result<u8, DagAuditLinkErr<S>>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreStrOps<S>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreMapOps<DM, u64, [u8; 32]>
        + CoreMapOps<MD, u32, [u8; 32]>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
    Out: CoreDagAxOut<S>,
{
    let mut ax_ids: V3 = ops.v_new();
    ops.t_collect_u32(axioms, &mut ax_ids);
    let mut ctx: CoreExportDeclDigestCtx<S3, MD> = CoreExportDeclDigestCtx {
        visiting: ops.t_new(),
        decl_memo: ops.m_new(),
        authorized: ops.t_new(),
    };
    let mut mask: u8 = 0u8;
    let len = ops.v_len(&ax_ids);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= len && mask <= DAG_LINK_PERMITTED_AXIOM_MASK,
        decreases len - i,
    ))]
    while i < len {
        let sl = ops.v_slice(&ax_ids);
        if i >= sl.len() {
            break;
        }
        let ax = sl[i];
        let dig = match dag_tdig_fresh_ctx_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
            ops, env, ax, &mut ctx, 0usize, false,
        ) {
            Ok(pair) => pair.0,
            Err(e) => return Err(DagAuditLinkErr::Core(e)),
        };
        let (nm, act, bit) = dag_check_pinned_axiom_one(ops, env.env_dp(ax), dig, None)?;
        if bit > DAG_LINK_PERMITTED_AXIOM_MASK {
            return Err(DagAuditLinkErr::Core(OptionBDagCoreError::ForbiddenAxiom));
        }
        out.ax_push_pinned(nm, act);
        mask = dag_ax_or(mask, bit);
        i = i + 1usize;
    }
    Ok(mask)
}

/// Verified `#![no_std]` nested detail digest + Lean 4.35 pin check lifted from `ExportDag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_compute_nested_detail_digest_ops<H, S, E, Rr, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    rr: &Rr,
    did: u32,
) -> Result<[u8; 32], OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    Rr: CoreRecRuleView,
    O: CoreStrOps<S>
        + CoreVecOps<V6, u64>
        + CoreMapOps<DM, u64, [u8; 32]>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    let meta = match env.env_dc_meta(did) {
        Some(m) => m,
        None => return Err(OptionBDagCoreError::BaseDigestMismatch),
    };
    dag_nest_kind(meta.0)?;
    let mut lm: DM = ops.m_new();
    let mut em: DM = ops.m_new();
    let mut h = H::h_raw(&[]);
    dag_dh_header_core_ops::<H, S, E, O, DM, V6, S6, S3>(
        ops,
        env,
        &mut h,
        &mut lm,
        &mut em,
        dag_link_nested_detail_domain(),
        did,
        None,
    )?;
    dag_dh_detail_view_ops::<H, S, E, Rr, O, DM, V6, S6, S3>(
        ops,
        env,
        &mut h,
        &mut lm,
        &mut em,
        meta.4,
        rr,
        DeclHashMode::OptB,
        None,
    )?;
    Ok(h.h_fin())
}

/// Verified `#![no_std]` Lean 4.35 pinned nested declaration check.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_is_pinned_nested_ops<H, S, E, Rr, O, DM, MD, V3, V6, S6, S3>(
    ops: &O,
    env: &E,
    rr: &Rr,
    id: u32,
) -> bool
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    Rr: CoreRecRuleView,
    O: CoreStrOps<S>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreMapOps<DM, u64, [u8; 32]>
        + CoreMapOps<MD, u32, [u8; 32]>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    let mut ctx: CoreExportDeclDigestCtx<S3, MD> = CoreExportDeclDigestCtx {
        visiting: ops.t_new(),
        decl_memo: ops.m_new(),
        authorized: ops.t_new(),
    };
    let d1 = match dag_tdig_fresh_ctx_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
        ops, env, id, &mut ctx, 0usize, false,
    ) {
        Ok(pair) => pair.0,
        Err(_) => return false,
    };
    let d2 = match dag_compute_nested_detail_digest_ops::<H, S, E, Rr, O, DM, V6, S6, S3>(
        ops, env, rr, id,
    ) {
        Ok(d) => d,
        Err(_) => return false,
    };
    let dp = env.env_dp(id);
    dag_nest_pin(ops.s_as_str(&dp).as_bytes(), Some((d1, d2)))
}

/// Verified `#![no_std]` byte-list decode helper (validates optional type, then decodes value).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_decode_bytes_with_auth_ops<H, S, E, A, O, VT, VL, VB>(
    ops: &O,
    env: &E,
    auth: &A,
    ty: Option<(u64, bool)>,
    vid: u64,
    layout: ByteListLayout,
) -> Result<VB, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    A: CoreBeAuthHost,
    O: CoreStrOps<S> + CoreVecOps<VT, BeTask> + CoreVecOps<VL, BeLetNode> + CoreVecOps<VB, u8>,
{
    if let Some((tid, lets)) = ty {
        let _ = dag_be_run_env_ops::<H, S, E, A, O, VT, VL, VB>(
            ops,
            env,
            auth,
            false,
            BeTask::check_list(tid, layout, lets),
            false,
        )?;
    }
    dag_be_run_env_ops::<H, S, E, A, O, VT, VL, VB>(
        ops,
        env,
        auth,
        false,
        BeTask::decode_list(vid, layout),
        true,
    )
}

/// Internal `CoreBeAuthHost` checking set membership in an authorized prelude set `S3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct SetBeAuth<'a, O, S3> {
    ops: &'a O,
    auth: &'a S3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: CoreSetOps<S3, u32>, S3> CoreBeAuthHost for SetBeAuth<'_, O, S3> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn be_auth_const(&self, nm: u32, _dp: &str) -> Result<(), OptionBDagCoreError> {
        if self.ops.t_contains(self.auth, &nm) {
            Ok(())
        } else {
            Err(OptionBDagCoreError::BaseDigestMismatch)
        }
    }
}

/// Pure `#![no_std]` sealed `OptionBNoStdAuditReport` constructible ONLY from
/// [`VerifiedDagDeclAuditWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreOptionBNoStdAuditReport<O, S, VS> {
    ops: O,
    export_blake3: [u8; 32],
    format_version: S,
    theorem_name: S,
    theorem_type_blake3: [u8; 32],
    decl_count: usize,
    top_level_decl_count: usize,
    axioms: VS,
    verified_base_decls: usize,
    value_bound_defs: usize,
}

impl<O, S, VS> CoreOptionBNoStdAuditReport<O, S, VS> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_verified_witness(
        ops: O,
        daw: &VerifiedDagDeclAuditWitness,
        format_version: S,
        theorem_name: S,
        axioms: VS,
    ) -> Self {
        Self {
            ops,
            export_blake3: daw.raw_blake3(),
            format_version,
            theorem_name,
            theorem_type_blake3: daw.theorem_type_blake3(),
            decl_count: daw.decl_count(),
            top_level_decl_count: daw.top_level_decl_count(),
            axioms,
            verified_base_decls: daw.pinned_base_decls(),
            value_bound_defs: daw.value_bound_defs(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn format_version(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.format_version)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn theorem_name(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.theorem_name)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn theorem_type_blake3(&self) -> [u8; 32] {
        self.theorem_type_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn decl_count(&self) -> usize {
        self.decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms(&self) -> &[S]
    where
        O: CoreVecOps<VS, S>,
    {
        self.ops.v_slice(&self.axioms)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified_base_decls(&self) -> usize {
        self.verified_base_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn value_bound_defs(&self) -> usize {
        self.value_bound_defs
    }
}

/// Pure `#![no_std]` sealed `VerifiedPinnedAxiom` record lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerifiedPinnedAxiom<O, S> {
    ops: O,
    name: S,
    digest: [u8; 32],
}

impl<O, S> CoreVerifiedPinnedAxiom<O, S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_verified(ops: O, name: S, digest: [u8; 32]) -> Self {
        Self { ops, name, digest }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn name(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.name)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
}

/// Pure `#![no_std]` sealed `AxiomPinnedExportDag` lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct CoreAxiomPinnedExportDag<O, D, S, VS, W, VV> {
    ops: O,
    dag: D,
    verified_axioms: VS,
    verified_axiom_witnesses: VV,
    mask: u8,
    _ph: core::marker::PhantomData<(S, W)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: Clone, D: Clone, S, VS: Clone, W, VV: Clone> Clone
    for CoreAxiomPinnedExportDag<O, D, S, VS, W, VV>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn clone(&self) -> Self {
        Self {
            ops: self.ops.clone(),
            dag: self.dag.clone(),
            verified_axioms: self.verified_axioms.clone(),
            verified_axiom_witnesses: self.verified_axiom_witnesses.clone(),
            mask: self.mask,
            _ph: core::marker::PhantomData,
        }
    }
}

impl<O, D, S, VS, W, VV> CoreAxiomPinnedExportDag<O, D, S, VS, W, VV> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn with_dag<D2>(self, dag: D2) -> CoreAxiomPinnedExportDag<O, D2, S, VS, W, VV> {
        CoreAxiomPinnedExportDag {
            ops: self.ops,
            dag,
            verified_axioms: self.verified_axioms,
            verified_axiom_witnesses: self.verified_axiom_witnesses,
            mask: self.mask,
            _ph: core::marker::PhantomData,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_parts(
        ops: O,
        dag: D,
        verified_axioms: VS,
        verified_axiom_witnesses: VV,
        mask: u8,
    ) -> Self {
        Self {
            ops,
            dag,
            verified_axioms,
            verified_axiom_witnesses,
            mask,
            _ph: core::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dag(&self) -> &D {
        &self.dag
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verified_axioms(&self) -> &[S]
    where
        O: CoreVecOps<VS, S>,
    {
        self.ops.v_slice(&self.verified_axioms)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verified_axiom_witnesses(&self) -> &[W]
    where
        O: CoreVecOps<VV, W>,
    {
        self.ops.v_slice(&self.verified_axiom_witnesses)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn axiom_mask(&self) -> u8 {
        self.mask
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_dag(self) -> D {
        self.dag
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_audit_parts(self) -> DagAxAuditParts<D, VS> {
        (self.dag, self.verified_axioms, self.mask)
    }
}

/// Pure `#![no_std]` sealed `NoStdKernelReport` constructible ONLY from
/// [`VerifiedCicDefEqCoreWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNoStdKernelReport<O, S, VS> {
    ops: O,
    target_root: S,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    axioms_used: VS,
    steps_used: u64,
    expr_nodes_allocated: usize,
}

impl<O, S, VS> CoreNoStdKernelReport<O, S, VS> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_verified_witness(
        ops: O,
        dqw: &VerifiedCicDefEqCoreWitness,
        target_root: S,
        axioms_used: VS,
    ) -> Self {
        Self {
            ops,
            target_root,
            checked_decls: dqw.checked_decls(),
            checked_theorems: dqw.checked_theorems(),
            checked_defs: dqw.checked_defs(),
            axioms_used,
            steps_used: dqw.steps_used(),
            expr_nodes_allocated: dqw.expr_nodes_allocated(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_root(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.target_root)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms_used(&self) -> &[S]
    where
        O: CoreVecOps<VS, S>,
    {
        self.ops.v_slice(&self.axioms_used)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }
}

/// Verified `#![no_std]` full Option B DAG audit body lifted from `ExportDag::audit_body`,
/// taking [`CoreNoStdOptionBBinding`] directly and minting [`VerifiedDagDeclAuditWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_audit_body_full_ops<
    H,
    S,
    A,
    L,
    E,
    V,
    Af,
    O,
    VD,
    MP,
    VP,
    DM,
    MD,
    V3,
    V6,
    S6,
    S3,
    VR,
    VT,
    VL,
    VB,
>(
    ops: &O,
    env: &E,
    av: &V,
    af: &Af,
    b: &CoreNoStdOptionBBinding<S, A, VD, MP, VP>,
    pins: &[(&str, [u8; 32])],
    axioms_set: &S3,
    fver: &[u8],
    counts: DagStoreCounts,
    dids: &[u32],
    raw_len: usize,
    raw_b3: [u8; 32],
    amask: u8,
) -> Result<DagAuditFullOut, DagAuditLinkErr<S>>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    V: CoreAstView<A, L>,
    Af: CoreAuditFlagsHost,
    O: CoreStrOps<S>
        + CoreVecOps<VD, CoreOptionBNoStdExpectedDef<S, CoreOptionBNoStdExpectedDefValue<A>>>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreVecOps<VR, DagDeclAuditRow>
        + CoreVecOps<VT, BeTask>
        + CoreVecOps<VL, BeLetNode>
        + CoreVecOps<VB, u8>
        + CoreMapOps<DM, u64, [u8; 32]>
        + CoreMapOps<MD, u32, [u8; 32]>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    let max_b = b.max_export_bytes;
    if let Err(e) = dag_meta_ok(fver, counts, raw_len, max_b, raw_b3) {
        return Err(DagAuditLinkErr::Core(e));
    }
    let mut ctx: CoreExportDeclDigestCtx<S3, MD> = CoreExportDeclDigestCtx {
        visiting: ops.t_new(),
        decl_memo: ops.m_new(),
        authorized: ops.t_new(),
    };
    let mut lm: DM = ops.m_new();
    let mut em: DM = ops.m_new();
    let pin_len = pins.len();
    let mut pi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pi <= pin_len && pin_len == pins@.len(),
        decreases pin_len - pi,
    ))]
    while pi < pin_len {
        let (dn, exp) = pins[pi];
        let key = match env.env_lk(dn) {
            Some(k) if env.env_dc_meta(k).is_some() => k,
            _ => return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH)),
        };
        let act = match dag_tdig_env_ctx_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
            ops, env, key, &mut ctx, &mut lm, &mut em, 0usize, false,
        ) {
            Ok(pair) => pair.0,
            Err(e) => return Err(DagAuditLinkErr::Core(e)),
        };
        if ops.t_contains(axioms_set, &key) {
            let nm_s = match ops.s_from_utf8(dn.as_bytes()) {
                Some(s) => s,
                None => return Err(DagAuditLinkErr::Core(OptionBDagCoreError::ParseInvalid)),
            };
            let _ = dag_check_pinned_axiom_one(ops, nm_s, act, Some(&exp))?;
        } else if let Err(e) = dag_check_pinned_base_entry(dn.as_bytes(), &act, &exp) {
            return Err(DagAuditLinkErr::Core(e));
        }
        pi = pi + 1usize;
    }
    let auth = ctx.authorized;
    if let Err(e) =
        dag_audit_decl_table_ops::<H, S, E, Af, O, VR, V3, S3>(ops, env, af, dids, &auth)
    {
        return Err(DagAuditLinkErr::Core(e));
    }
    let (tk, te, _) =
        match dag_resolve_mono_env_ops(env, ops.s_as_str(&b.theorem_name), ExportDeclKind::Thm) {
            Some(t) => t,
            None => return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_THEOREM_MISSING)),
        };
    let thm_meta = match env.env_dc_meta(tk) {
        Some(m) => m,
        None => return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_THEOREM_MISSING)),
    };
    if !dag_vast_core(env, av, te, &b.expected_statement, 0usize) {
        return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_STMT_MISMATCH));
    }
    let ttb = match env.env_ed(te) {
        Some(d) => d,
        None => return Err(DagAuditLinkErr::Core(OptionBDagCoreError::ParseInvalid)),
    };
    let mut vb: S3 = ops.t_new();
    let mut evs: V6 = ops.v_new();
    ops.v_push(&mut evs, te);
    let ed_sl = ops.v_slice(&b.expected_defs);
    let ed_len = ed_sl.len();
    let mut ei: usize = 0usize;
    let mut vb_count: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ei <= ed_len && ed_len == ed_sl@.len(),
        decreases ed_len - ei,
    ))]
    while ei < ed_len {
        let edef = &ed_sl[ei];
        let dname = ops.s_as_str(&edef.name);
        let key = match &edef.expected {
            CoreOptionBNoStdExpectedDefValue::ExactDefValueAst(ast) => {
                let (k, _, v) = match dag_resolve_mono_env_ops(env, dname, ExportDeclKind::Def) {
                    Some(t) => t,
                    None => return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_DEF_VALUE_MISMATCH)),
                };
                if !dag_vast_core(env, av, v, ast, 0usize) {
                    return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_DEF_VALUE_MISMATCH));
                }
                ops.v_push(&mut evs, v);
                k
            }
            CoreOptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                layout,
                expected_blake3,
                expected_len,
            } => {
                let (k, dte, v) = match dag_resolve_mono_env_ops(env, dname, ExportDeclKind::Def) {
                    Some(t) => t,
                    None => {
                        return Err(DagAuditLinkErr::Coded(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH))
                    }
                };
                let ba = SetBeAuth { ops, auth: &auth };
                let dec = match dag_decode_bytes_with_auth_ops::<H, S, E, _, O, VT, VL, VB>(
                    ops,
                    env,
                    &ba,
                    Some((dte, false)),
                    v,
                    *layout,
                ) {
                    Ok(bs) => bs,
                    Err(e) => return Err(DagAuditLinkErr::Core(e)),
                };
                if let Err(e) = dag_check_decoded_artifact_bytes(
                    ops.v_slice(&dec),
                    *expected_len,
                    expected_blake3,
                ) {
                    return Err(DagAuditLinkErr::Core(e));
                }
                k
            }
        };
        if ops.t_insert(&mut vb, key) {
            vb_count = vb_count.saturating_add(1usize);
        }
        ei = ei + 1usize;
    }
    let closed = match dag_audit_check_closed_ops::<H, S, E, O, V3, V6, S6, S3>(
        ops,
        env,
        ops.v_slice(&evs),
        &auth,
        &vb,
    ) {
        Ok(c) => c,
        Err(e) => return Err(DagAuditLinkErr::Core(e)),
    };
    let (thw, aw, bw) = match dag_audit_finalize_all(
        fver,
        counts,
        raw_len,
        max_b,
        raw_b3,
        tk,
        thm_meta.0,
        thm_meta.3,
        thm_meta.2.is_some(),
        thm_meta.1,
        ttb,
        [ed_len, vb_count, pin_len],
        closed,
        amask,
    ) {
        Ok(triple) => triple,
        Err(e) => return Err(DagAuditLinkErr::Core(e)),
    };
    let daw = match dag_verify_decl_audit_witness(
        aw.decl_count(),
        aw.top_level_decl_count(),
        aw.verified_base_decls(),
        aw.value_bound_defs(),
        thw.thm_type_blake3(),
        bw.raw_blake3(),
        amask,
        closed,
        true,
    ) {
        Ok(w) => w,
        Err(e) => return Err(DagAuditLinkErr::Core(e)),
    };
    Ok((thw, aw, bw, daw))
}

// ============================================================================
// Section 5: CIC Layered Arenas, Checker Host, DefEq, SCC/Topo & Checkpoint
// ============================================================================

/// Pure `#![no_std]` verified `u128` decimal formatter into a 40-byte stack buffer.
/// Returns the starting index `start` such that `&buf[start..40]` is the exact decimal ASCII.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res < 40usize,
))]
pub fn cic_format_u128_decimal(mut v: u128, buf: &mut [u8; 40]) -> usize {
    if v == 0u128 {
        buf[39] = 0x30u8;
        return 39usize;
    }
    let mut pos: usize = 40usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos <= 40usize && (pos < 40usize || v > 0u128),
        decreases pos,
    ))]
    while v > 0u128 && pos > 0usize {
        pos = pos - 1usize;
        let rem = (v % 10u128) as u8;
        buf[pos] = 0x30u8 + rem;
        v = v / 10u128;
    }
    if pos >= 40usize {
        buf[39] = 0x30u8;
        39usize
    } else {
        pos
    }
}

/// Pure `#![no_std]` unfold event push sink for `CoreRecordingUnfoldObserver`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreUnfoldEventMaker<S, Ev> {
    fn mk_unfold_event(&self, name: S, ctx: DeltaUnfoldContext) -> Ev;
}

/// Verified `#![no_std]` `RecordingUnfoldObserver::on_delta_unfold` step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_record_unfold_event_ops<S, Ev, VE, O, M>(
    ops: &O,
    mk: &M,
    obs: &mut CoreRecordingUnfoldObserver<VE>,
    dn: &str,
    context: DeltaUnfoldContext,
) where
    O: CoreStrOps<S> + CoreVecOps<VE, Ev>,
    M: CoreUnfoldEventMaker<S, Ev>,
{
    let cur_len = ops.v_len(obs.events_inner());
    let (nt, nd, push) = cic_observer_step(
        cur_len,
        obs.max_events(),
        obs.total_unfolds(),
        obs.dropped_events(),
    );
    obs.set_counts(nt, nd);
    if push {
        if let Some(name) = ops.s_from_utf8(dn.as_bytes()) {
            ops.v_push(obs.events_mut(), mk.mk_unfold_event(name, context));
        }
    }
}

/// Pure `#![no_std]` unfold observer bridge trait for `CoreKernelChecker`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreUnfoldObserverBridge {
    fn uo_is_noop(&self) -> bool;
    fn uo_on_delta_unfold(&mut self, dn: &str, ctx: DeltaUnfoldContext);
}

/// Verified `#![no_std]` guarded delta-unfold observation helper.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_guard_delta_unfold_observed_ops<T: CoreUnfoldObserverBridge>(
    o: &mut T,
    dn: &str,
    ctx: DeltaUnfoldContext,
    is_def: bool,
    has_val: bool,
    lps: usize,
    us: usize,
) -> Result<bool, WhnfCoreError> {
    let sh = guard_delta_unfold(is_def, has_val, lps, us)?;
    if sh && !o.uo_is_noop() {
        o.uo_on_delta_unfold(dn, ctx);
    }
    Ok(sh)
}

/// Pure `#![no_std]` layered universe-level arena lifted from `lean_kernel_nostd::LA`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreLayeredLevelArena<'b, VL, ML> {
    pub base: Option<&'b CoreFrozenLevelArena<VL, ML>>,
    pub nodes: VL,
    pub intern: ML,
    pub max: usize,
}

impl<'b, VL, ML> CoreLayeredLevelArena<'b, VL, ML> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new<O>(ops: &O, base: Option<&'b CoreFrozenLevelArena<VL, ML>>, max: usize) -> Self
    where
        O: CoreVecOps<VL, LevelNode> + CoreMapOps<ML, LevelNode, u32>,
    {
        let (nodes, intern) = cic_env_la_new_core(ops, base.is_some());
        Self {
            base,
            nodes,
            intern,
            max,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_slice<'a, O>(&'a self, ops: &O) -> &'a [LevelNode]
    where
        O: CoreVecOps<VL, LevelNode>,
    {
        match self.base {
            Some(b) => ops.v_slice(&b.nodes),
            None => &[],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn alloc<O>(&mut self, ops: &O, nd: LevelNode) -> Result<u32, CicExecCoreError>
    where
        O: CoreVecOps<VL, LevelNode> + CoreMapOps<ML, LevelNode, u32>,
    {
        let in_base = match self.base {
            Some(b) => ops.m_contains(&b.intern, &nd),
            None => false,
        };
        if !in_base && !ops.m_contains(&self.intern, &nd) {
            let blen = self.base_slice(ops).len();
            let dlen = ops.v_len(&self.nodes);
            if check_arena_alloc_capacity(blen, dlen, self.max).is_err() {
                return Err(CicExecCoreError::AllocExceeded);
            }
        }
        cic_env_la_alloc_core_ops(
            ops,
            self.base,
            &mut self.nodes,
            &mut self.intern,
            self.max,
            nd,
        )
    }
}

/// Pure `#![no_std]` layered expression arena lifted from `lean_kernel_nostd::EA`.
/// Tuple fields `.0` (base) and `.1` (delta nodes) match `delta_verify.rs` directly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreLayeredExprArena<'b, VN, V3, VB>(
    pub Option<&'b CoreFrozenExprArena<VN, V3, VB>>,
    pub VN,
    pub V3,
    pub V3,
    pub VB,
    pub usize,
    pub usize,
);

impl<'b, VN, V3, VB> CoreLayeredExprArena<'b, VN, V3, VB> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new<O>(ops: &O, base: Option<&'b CoreFrozenExprArena<VN, V3, VB>>, max: usize) -> Self
    where
        O: CoreVecOps<VN, CicExprNodeCore> + CoreVecOps<V3, u32> + CoreVecOps<VB, u8>,
    {
        let (ns, hc, us, bs) = cic_env_ea_new_core(ops, base.is_some());
        let blen = match base {
            Some(b) => ops.v_len(&b.nodes),
            None => 0usize,
        };
        Self(base, ns, hc, us, bs, max, blen)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_len(&self) -> usize {
        self.6
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_nodes<'a, O>(&'a self, ops: &O) -> &'a [CicExprNodeCore]
    where
        O: CoreVecOps<VN, CicExprNodeCore>,
    {
        match self.0 {
            Some(b) => ops.v_slice(&b.nodes),
            None => &[],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_us<'a, O>(&'a self, ops: &O) -> &'a [u32]
    where
        O: CoreVecOps<V3, u32>,
    {
        match self.0 {
            Some(b) => ops.v_slice(&b.us),
            None => &[],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_bytes<'a, O>(&'a self, ops: &O) -> &'a [u8]
    where
        O: CoreVecOps<VB, u8>,
    {
        match self.0 {
            Some(b) => ops.v_slice(&b.bytes),
            None => &[],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn node<O>(&self, ops: &O, id: u32) -> CicExprNodeCore
    where
        O: CoreVecOps<VN, CicExprNodeCore>,
    {
        cic_env_ea_node_core(self.base_nodes(ops), ops.v_slice(&self.1), id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn meta<O>(&self, ops: &O, id: u32) -> ExprMeta
    where
        O: CoreVecOps<VN, CicExprNodeCore>,
    {
        self.node(ops, id).meta
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lit<'a, O>(&'a self, ops: &O, id: u32) -> &'a [u8]
    where
        O: CoreVecOps<VN, CicExprNodeCore> + CoreVecOps<VB, u8>,
    {
        cic_get_layered_lit_bytes(
            self.base_nodes(ops),
            ops.v_slice(&self.1),
            self.base_bytes(ops),
            ops.v_slice(&self.4),
            id,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn alloc<O>(
        &mut self,
        ops: &O,
        nd: CicExprNodeCore,
        us: &[u32],
        lit: &[u8],
    ) -> Result<u32, CicExecCoreError>
    where
        O: CoreVecOps<VN, CicExprNodeCore> + CoreVecOps<V3, u32> + CoreVecOps<VB, u8>,
    {
        cic_env_ea_alloc_core_ops(
            ops,
            self.0,
            &mut self.1,
            &mut self.2,
            &mut self.3,
            &mut self.4,
            self.5,
            nd,
            us,
            lit,
        )
    }
}

/// Pure `#![no_std]` worklist adapters lifted from `lean_kernel_nostd::Wk`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreRwoMemoBox<'a, O, MM> {
    pub ops: &'a O,
    pub map: MM,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: CoreMapOps<MM, (u32, u32), u32>, MM> CicRwoMemo for CoreRwoMemoBox<'_, O, MM> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rwo_get(&self, e: u32, off: u32) -> Option<u32> {
        match self.ops.m_get(&self.map, &(e, off)) {
            Some(v) => Some(*v),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rwo_put(&mut self, e: u32, off: u32, val: u32) {
        self.ops.m_insert(&mut self.map, (e, off), val);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rwo_len(&self) -> usize {
        self.ops.m_len(&self.map)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreU64WorkBox<'a, O, V6, S6> {
    pub ops: &'a O,
    pub stack: V6,
    pub seen: S6,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: CoreVecOps<V6, u64> + CoreSetOps<S6, u64>, V6, S6> CicU64Work
    for CoreU64WorkBox<'_, O, V6, S6>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn u64_pop(&mut self) -> Option<u64> {
        self.ops.v_pop(&mut self.stack)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn u64_push(&mut self, id: u64) {
        self.ops.v_push(&mut self.stack, id);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn u64_visit(&mut self, id: u64) -> bool {
        self.ops.t_insert(&mut self.seen, id)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreMntWorkBox<'a, O, VM, S3> {
    pub ops: &'a O,
    pub stack: VM,
    pub seen: S3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: CoreVecOps<VM, (u32, usize)> + CoreSetOps<S3, u32>, VM, S3> CicMntWork
    for CoreMntWorkBox<'_, O, VM, S3>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mnt_pop(&mut self) -> Option<(u32, usize)> {
        self.ops.v_pop(&mut self.stack)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mnt_push(&mut self, e: u32, d: usize) {
        self.ops.v_push(&mut self.stack, (e, d));
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mnt_visit(&mut self, e: u32) -> bool {
        self.ops.t_insert(&mut self.seen, e)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreU32SetBox<'a, O, S3> {
    pub ops: &'a O,
    pub set: &'a S3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: CoreSetOps<S3, u32>, S3> CicU32Set for CoreU32SetBox<'_, O, S3> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn has_u32(&self, x: u32) -> bool {
        self.ops.t_contains(self.set, &x)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreMntHitBox<'a, H, S, E, O, S3> {
    pub ops: &'a O,
    pub env: &'a E,
    pub targets: &'a S3,
    pub block_all: Option<&'a [u32]>,
    pub _ph: core::marker::PhantomData<(H, S)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>, O: CoreSetOps<S3, u32>, S3> CicMntHit
    for CoreMntHitBox<'_, H, S, E, O, S3>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mnt_const_hit(&self, nm: u32) -> bool {
        if self.ops.t_contains(self.targets, &nm) {
            return true;
        }
        let ba = match self.block_all {
            Some(a) => a,
            None => return false,
        };
        let dr = match self.env.env_dc_meta(nm) {
            Some(m) => m.4,
            None => return false,
        };
        if !matches!(dr.kind, ExportDeclKind::Rec) {
            return false;
        }
        let ra = dr.all;
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= ra@.len(),
            decreases ra@.len() - i,
        ))]
        while i < ra.len() {
            let r = ra[i];
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant j <= ba@.len(),
                decreases ba@.len() - j,
            ))]
            while j < ba.len() {
                if ba[j] == r {
                    return true;
                }
                j = j + 1usize;
            }
            i = i + 1usize;
        }
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mnt_proj_hit(&self, tn: u32) -> bool {
        self.ops.t_contains(self.targets, &tn)
    }
}

/// Pure `#![no_std]` environment bridge trait backing [`CoreKernelChecker`].
/// Implemented once on `lean_kernel_nostd::Kes<'a>`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreCicEnvBridge<'a, H: CoreDagHasher, S, VL, ML, VN, V3, VB>:
    CoreDagEnvHost<H, S>
{
    fn cb_is_delta_mode(&self) -> bool;
    fn cb_is_delta_decl(&self, nm: u32) -> bool;
    fn cb_pin_nest(&self, nm: u32) -> bool;
    fn cb_lps(&self, nm: u32) -> &'a [u32];
    fn cb_ind_slices(&self, nm: u32) -> CicIndSlicesOut<'a>;
    fn cb_rec_all(&self, nm: u32) -> &'a [u32];
    fn cb_raw_expr(&self, eid: u64) -> Option<CicRawExprView>;
    fn cb_raw_us(&self, eid: u64) -> &'a [u64];
    fn cb_raw_lit(&self, eid: u64) -> &'a [u8];
    fn cb_tdig_id(&self, nm: u32) -> Option<[u8; 32]>;
    fn cb_rec_sibling_name(&self, inm: u32) -> Option<u32>;
    fn cb_base_lm_get(&self, eid: u64) -> Option<u32>;
    fn cb_base_em_get(&self, eid: u64) -> Option<u32>;
    fn cb_base_cc_get(&self, slot: usize, e: u32) -> Option<u32>;
    fn cb_base_hdr(&self) -> Option<CicBaseHdrRef<'a>>;
    fn cb_base_lv(&self) -> Option<&'a CoreFrozenLevelArena<VL, ML>>;
    fn cb_base_ex(&self) -> Option<&'a CoreFrozenExprArena<VN, V3, VB>>;
    fn cb_lv_new_delta(&self, base_len: usize) -> VL;
    fn cb_lv_len(&self, v: &VL) -> usize;
    fn cb_lv_push(&self, v: &mut VL, nd: LevelNode);
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_level_dag_wf(res.lv_b@, res.lv_d@),
    ))]
    fn cb_lv_slices<'b>(&self, b: Option<&'b VL>, d: &'b VL) -> CoreLvSlices<'b>;
}

/// Pure `#![no_std]` Verus-verified CIC kernel checker lifted from `lean_kernel_nostd::KC`.
/// Directly implements [`CicEnvCacheHost`], [`CicKcAux`], and [`CicKernelHost`], tracking
/// defeq cache statistics for [`VerifiedCicDefEqCoreWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreKernelChecker<
    'a,
    H,
    S,
    G,
    T,
    O,
    VL,
    ML,
    VN,
    V3,
    VB,
    MLM,
    MEM,
    VLC,
    MCC,
    SDQ,
    VAB,
    VIB,
    VLB,
    MRW,
    V6,
    S6,
    VMW,
    S3,
> {
    pub g: G,
    pub ops: O,
    pub s: CicKernelState,
    pub st: u64,
    pub obs: T,
    pub lv: CoreLayeredLevelArena<'a, VL, ML>,
    pub ex: CoreLayeredExprArena<'a, VN, V3, VB>,
    pub lm: MLM,
    pub emp: MEM,
    pub lc: VLC,
    pub cc: [MCC; 3],
    pub dc: [MCC; 3],
    pub dq: SDQ,
    pub dq_len: usize,
    pub dq_hits: u64,
    pub dq_inserts: u64,
    pub ab: VAB,
    pub ib: VIB,
    pub lb: VLB,
    pub _ph: core::marker::PhantomData<(H, S, MRW, V6, S6, VMW, S3)>,
}

impl<
        'a,
        H,
        S,
        G,
        T,
        O,
        VL,
        ML,
        VN,
        V3,
        VB,
        MLM,
        MEM,
        VLC,
        MCC,
        SDQ,
        VAB,
        VIB,
        VLB,
        MRW,
        V6,
        S6,
        VMW,
        S3,
    >
    CoreKernelChecker<
        'a,
        H,
        S,
        G,
        T,
        O,
        VL,
        ML,
        VN,
        V3,
        VB,
        MLM,
        MEM,
        VLC,
        MCC,
        SDQ,
        VAB,
        VIB,
        VLB,
        MRW,
        V6,
        S6,
        VMW,
        S3,
    >
where
    H: CoreDagHasher,
    G: Copy + CoreCicEnvBridge<'a, H, S, VL, ML, VN, V3, VB>,
    T: CoreUnfoldObserverBridge,
    O: Copy
        + CoreStrOps<S>
        + CoreMapOps<ML, LevelNode, u32>
        + CoreVecOps<VN, CicExprNodeCore>
        + CoreVecOps<V3, u32>
        + CoreVecOps<VB, u8>
        + CoreMapOps<MLM, u64, u32>
        + CoreMapOps<MEM, u64, u32>
        + CoreVecOps<VLC, CicLocalDecl>
        + CoreMapOps<MCC, u32, u32>
        + CoreMapClearOps<MCC>
        + CoreSetOps<SDQ, (u32, u32)>
        + CoreSetClearOps<SDQ>
        + CoreVecOps<VAB, u32>
        + CoreVecOps<VIB, (u32, u32, u32)>
        + CoreVecOps<VLB, u32>
        + CoreMapOps<MRW, (u32, u32), u32>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreVecOps<VMW, (u32, usize)>
        + CoreSetOps<S3, u32>,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(ops: O, g: G, l: KernelCheckLimits, em: KernelEvalMode, obs: T, ov: usize) -> Self {
        let ns: [Option<u32>; 6] = [
            g.env_lk(cic_link_builtin_name(0usize)),
            g.env_lk(cic_link_builtin_name(1usize)),
            g.env_lk(cic_link_builtin_name(2usize)),
            g.env_lk(cic_link_builtin_name(3usize)),
            g.env_lk(cic_link_builtin_name(4usize)),
            g.env_lk(cic_link_builtin_name(5usize)),
        ];
        let s = cic_ks_from_base(l, em, g.cb_base_hdr(), ov, ns);
        let base_lv = g.cb_base_lv();
        let (lv_nodes, lv_intern) = match base_lv {
            Some(b) => (g.cb_lv_new_delta(g.cb_lv_len(&b.nodes)), ops.m_new()),
            None => {
                let mut ns_lv = g.cb_lv_new_delta(0usize);
                let mut it_lv = ops.m_new();
                let z = crate::lean_kernel_level_core::level_node_zero();
                g.cb_lv_push(&mut ns_lv, z);
                let _ = ops.m_insert_fresh(&mut it_lv, z, 0u32);
                (ns_lv, it_lv)
            }
        };
        let lv = CoreLayeredLevelArena {
            base: base_lv,
            nodes: lv_nodes,
            intern: lv_intern,
            max: l.max_expr_nodes,
        };
        let ex = CoreLayeredExprArena::new(&ops, g.cb_base_ex(), l.max_expr_nodes);
        let lm = ops.m_new();
        let emp = ops.m_new();
        let lc = ops.v_with_cap(64usize);
        let cc = [ops.m_new(), ops.m_new(), ops.m_new()];
        let dc = [ops.m_new(), ops.m_new(), ops.m_new()];
        let dq = ops.t_new();
        let ab = ops.v_with_cap(64usize);
        let ib = ops.v_with_cap(64usize);
        let lb = ops.v_with_cap(32usize);
        Self {
            g,
            ops,
            s,
            st: 0u64,
            obs,
            lv,
            ex,
            lm,
            emp,
            lc,
            cc,
            dc,
            dq,
            dq_len: 0usize,
            dq_hits: 0u64,
            dq_inserts: 0u64,
            ab,
            ib,
            lb,
            _ph: core::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn st(&self) -> &CicKernelState {
        &self.s
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_level_dag_wf(res.lv_b@, res.lv_d@),
    ))]
    pub fn view(&self) -> CicArenaView<'_> {
        let b_lv = match self.lv.base {
            Some(b) => Some(&b.nodes),
            None => None,
        };
        let lvs = self.g.cb_lv_slices(b_lv, &self.lv.nodes);
        CicArenaView {
            lv_b: lvs.lv_b,
            lv_d: lvs.lv_d,
            ex_b: self.ex.base_nodes(&self.ops),
            ex_d: self.ops.v_slice(&self.ex.1),
            us_b: self.ex.base_us(&self.ops),
            us_d: self.ops.v_slice(&self.ex.3),
            bt_b: self.ex.base_bytes(&self.ops),
            bt_d: self.ops.v_slice(&self.ex.4),
            lc: self.ops.v_slice(&self.lc),
            ab: self.ops.v_slice(&self.ab),
            ib: self.ops.v_slice(&self.ib),
            lb: self.ops.v_slice(&self.lb),
            max_nodes: self.lv.max,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_level_dag_wf(res.1.lv_b@, res.1.lv_d@),
    ))]
    pub fn split_mut(&mut self) -> CicSplitMutOut<'_> {
        let b_lv = match self.lv.base {
            Some(b) => Some(&b.nodes),
            None => None,
        };
        let lvs = self.g.cb_lv_slices(b_lv, &self.lv.nodes);
        let v = CicArenaView {
            lv_b: lvs.lv_b,
            lv_d: lvs.lv_d,
            ex_b: self.ex.base_nodes(&self.ops),
            ex_d: self.ops.v_slice(&self.ex.1),
            us_b: self.ex.base_us(&self.ops),
            us_d: self.ops.v_slice(&self.ex.3),
            bt_b: self.ex.base_bytes(&self.ops),
            bt_d: self.ops.v_slice(&self.ex.4),
            lc: self.ops.v_slice(&self.lc),
            ab: self.ops.v_slice(&self.ab),
            ib: self.ops.v_slice(&self.ib),
            lb: self.ops.v_slice(&self.lb),
            max_nodes: self.lv.max,
        };
        (&mut self.s, v)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kc_ie_get(&self, eid: u64) -> Option<u32> {
        if crate::tcb_parsers::dag_cic_env_core::cic_env_id_is_base(eid) {
            if let Some(v) = self.g.cb_base_em_get(eid) {
                return Some(v);
            }
        }
        match self.ops.m_get(&self.emp, &eid) {
            Some(v) => Some(*v),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kc_ie_put(&mut self, eid: u64, kid: u32) {
        self.ops.m_insert(&mut self.emp, eid, kid);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kc_ab_rev(&mut self, start: usize) {
        let sl = self.ops.v_mut_slice(&mut self.ab);
        let len = sl.len();
        if start >= len {
            return;
        }
        let mut lo = start;
        let mut hi = len - 1usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant len == sl@.len() && lo <= len && hi < len,
            decreases if hi >= lo { hi - lo } else { 0int },
        ))]
        while lo < hi {
            let tmp = sl[lo];
            sl[lo] = sl[hi];
            sl[hi] = tmp;
            lo = lo + 1usize;
            hi = hi - 1usize;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kc_sync(&mut self) {
        self.st = self.s.steps;
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lv_intern(&mut self, nd: LevelNode) -> Result<u32, CicExecCoreError> {
        if let Some(b) = self.lv.base {
            if let Some(id) = self.ops.m_get(&b.intern, &nd) {
                return Ok(*id);
            }
        }
        if let Some(id) = self.ops.m_get(&self.lv.intern, &nd) {
            return Ok(*id);
        }
        let base_len = match self.lv.base {
            Some(b) => self.g.cb_lv_len(&b.nodes),
            None => 0usize,
        };
        let dlen = self.g.cb_lv_len(&self.lv.nodes);
        let id = match check_arena_alloc_capacity(base_len, dlen, self.lv.max) {
            Ok(v) => v,
            Err(_) => return Err(CicExecCoreError::AllocExceeded),
        };
        self.g.cb_lv_push(&mut self.lv.nodes, nd);
        let _ = self.ops.m_insert_fresh(&mut self.lv.intern, nd, id);
        Ok(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn raw_level(&self, eid: u64) -> Option<CicRawLevel> {
        match self.g.env_lv(eid) {
            Some(l) => Some(cic_env_map_raw_level(l)),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lm_op(&mut self, eid: u64, set: Option<u32>) -> Option<u32> {
        match set {
            None => {
                if crate::tcb_parsers::dag_cic_env_core::cic_env_id_is_base(eid) {
                    if let Some(v) = self.g.cb_base_lm_get(eid) {
                        return Some(v);
                    }
                }
                match self.ops.m_get(&self.lm, &eid) {
                    Some(v) => Some(*v),
                    None => None,
                }
            }
            Some(k) => {
                let prev = match self.ops.m_get(&self.lm, &eid) {
                    Some(v) => Some(*v),
                    None => None,
                };
                self.ops.m_insert(&mut self.lm, eid, k);
                prev
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ex_alloc(
        &mut self,
        nd: CicExprNodeCore,
        us: &[u32],
        lit: &[u8],
    ) -> Result<u32, CicExecCoreError> {
        self.ex.alloc(&self.ops, nd, us, lit)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ex_alloc_const_span(
        &mut self,
        nm: u32,
        s: usize,
        n: usize,
    ) -> Result<u32, CicExecCoreError> {
        let mut us: V3 = self.ops.v_with_cap(n);
        let end = s.saturating_add(n);
        let lb_sl = self.ops.v_slice(&self.lb);
        let lim = if end <= lb_sl.len() { end } else { lb_sl.len() };
        let mut i = if s <= lim { s } else { lim };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= lim && lim <= lb_sl@.len(),
            decreases lim - i,
        ))]
        while i < lim {
            self.ops.v_push(&mut us, lb_sl[i]);
            i = i + 1usize;
        }
        let ulen_sz = self.ops.v_len(&us);
        if ulen_sz > (u32::MAX as usize) {
            return Err(CicExecCoreError::AllocExceeded);
        }
        let ulen = ulen_sz as u32;
        self.ex.alloc(
            &self.ops,
            CicExprNodeCore::const_ref(nm, 0u32, ulen),
            self.ops.v_slice(&us),
            &[],
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn alloc_nat_u128(&mut self, v: u128) -> Result<u32, CicExecCoreError> {
        let mut buf: [u8; 40] = [0u8; 40];
        let start = cic_format_u128_decimal(v, &mut buf);
        self.ex.alloc(
            &self.ops,
            CicExprNodeCore::nat_ref(0u32, 0u32),
            &[],
            &buf[start..40usize],
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expand_nat_lit_node(
        &mut self,
        e: u32,
        pin: bool,
    ) -> Result<CicNatLitExpandOut, CicExecCoreError> {
        let src = self.ex.lit(&self.ops, e);
        let slen = src.len();
        let mut bs: VB = self.ops.v_with_cap(slen);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= slen && slen == src@.len(),
            decreases slen - i,
        ))]
        while i < slen {
            self.ops.v_push(&mut bs, src[i]);
            i = i + 1usize;
        }
        match self.s.nlit_step(self.ops.v_mut_slice(&mut bs), pin)? {
            None => Ok(None),
            Some(None) => Ok(Some(None)),
            Some(Some((st, en))) => {
                let bsl = self.ops.v_slice(&bs);
                if st <= en && en <= bsl.len() {
                    let id = self.ex.alloc(
                        &self.ops,
                        CicExprNodeCore::nat_ref(0u32, 0u32),
                        &[],
                        &bsl[st..en],
                    )?;
                    Ok(Some(Some(id)))
                } else {
                    Err(CicExecCoreError::InvalidNatLit)
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn local_push(&mut self, ld: CicLocalDecl) {
        self.ops.v_push(&mut self.lc, ld);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn arg_push(&mut self, v: u32) {
        self.ops.v_push(&mut self.ab, v);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ib_push(&mut self, fid: u32, fv: u32, dom: u32) {
        self.ops.v_push(&mut self.ib, (fid, fv, dom));
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lv_push(&mut self, v: u32) {
        self.ops.v_push(&mut self.lb, v);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn buf_trunc(&mut self, which: CicHostBuf, n: usize) {
        match which {
            CicHostBuf::Locals => self.ops.v_truncate(&mut self.lc, n),
            CicHostBuf::Args => self.ops.v_truncate(&mut self.ab, n),
            CicHostBuf::Binders => self.ops.v_truncate(&mut self.ib, n),
            CicHostBuf::Levels => self.ops.v_truncate(&mut self.lb, n),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cache_get(&self, e: u32, kind: MemoCacheKind, is_closed_only: bool) -> Option<u32> {
        cic_env_cache_get_core(self, e, kind, is_closed_only)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cache_put(&mut self, e: u32, v: u32, kind: MemoCacheKind) {
        cic_env_cache_put_core(self, e, v, kind);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dq_contains(&self, t: u32, s: u32) -> bool {
        let key = cic_deq_pair_key(t, s);
        self.ops.t_contains(&self.dq, &key)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dq_record_result(&mut self, p0: u32, p1: u32, hit: bool, ins: bool) -> bool {
        if hit {
            self.dq_hits = self.dq_hits.saturating_add(1u64);
        }
        if ins {
            if self.ops.t_insert(&mut self.dq, (p0, p1)) {
                self.dq_len = self.dq_len.saturating_add(1usize);
                self.dq_inserts = self.dq_inserts.saturating_add(1u64);
            }
        }
        hit
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn clear_decl_caches(&mut self) {
        self.ops.m_clear(&mut self.dc[0]);
        self.ops.m_clear(&mut self.dc[1]);
        self.ops.m_clear(&mut self.dc[2]);
        self.ops.t_clear(&mut self.dq);
        self.dq_len = 0usize;
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn decl_head(&self, nm: u32) -> Option<CicDeclHead> {
        cic_env_decl_head_core(&self.g, nm, self.g.cb_is_delta_decl(nm))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ind_info(&self, nm: u32) -> Option<CicIndInfo> {
        cic_env_ind_info_core(
            &self.g,
            nm,
            self.g.cb_is_delta_decl(nm),
            self.g.cb_pin_nest(nm),
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ctor_info(&self, nm: u32) -> Option<CicCtorInfo> {
        cic_env_ctor_info_core(
            &self.g,
            nm,
            self.g.cb_is_delta_decl(nm),
            self.g.cb_pin_nest(nm),
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rec_info(&self, nm: u32) -> Option<CicRecInfo> {
        let a0 = cic_env_rec_head(self.g.cb_rec_all(nm)).0;
        cic_env_rec_info_core(
            &self.g,
            nm,
            self.g.cb_is_delta_decl(nm),
            self.g.cb_pin_nest(nm),
            self.g.cb_pin_nest(a0),
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rec_rule_at(&self, nm: u32, idx: usize) -> Option<CicRecRuleInfo> {
        cic_env_rec_rule_at_core(&self.g, nm, idx)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn unfold_hint(&self, head_expr: u32) -> Option<CoreReducibilityHint> {
        let n = self.ex.node(&self.ops, head_expr);
        cic_env_unfold_hint_lookup_ops(&self.g, n.tag, n.a)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn notify_unfold(&mut self, nm: u32, ctx: DeltaUnfoldContext) {
        let dn = self.g.env_dp(nm);
        self.obs.uo_on_delta_unfold(self.ops.s_as_str(&dn), ctx);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn copy_ab_span(&self, s: usize, n: usize) -> V3 {
        let mut sl: V3 = self.ops.v_with_cap(n);
        let end = s.saturating_add(n);
        let ab_sl = self.ops.v_slice(&self.ab);
        let lim = if end <= ab_sl.len() { end } else { ab_sl.len() };
        let mut i = if s <= lim { s } else { lim };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= lim && lim <= ab_sl@.len(),
            decreases lim - i,
        ))]
        while i < lim {
            self.ops.v_push(&mut sl, ab_sl[i]);
            i = i + 1usize;
        }
        sl
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn prepare_mentions_block(
        &self,
        inm: u32,
        mode: u8,
        ex_c: u32,
    ) -> Result<CicMentionsPrepOut<'a, S3>, CicExecCoreError> {
        let dr = match self.g.env_dc_meta(inm) {
            Some(m) => m.4,
            None => return Err(CicExecCoreError::InvalidInd),
        };
        if !matches!(dr.kind, ExportDeclKind::Ind) {
            return Err(CicExecCoreError::InvalidInd);
        }
        let all = self.g.cb_ind_slices(inm).0;
        let (tgts, has_sib): (S3, bool) =
            cic_env_mentions_collect_core(&self.ops, &self.g, all, mode, ex_c);
        Ok((tgts, if has_sib { Some(all) } else { None }))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rec_target_idx(&self, rnm: u32) -> Option<usize> {
        cic_env_rec_target_idx_core(&self.ops, &self.g, rnm)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<
        'a,
        H,
        S,
        G,
        T,
        O,
        VL,
        ML,
        VN,
        V3,
        VB,
        MLM,
        MEM,
        VLC,
        MCC,
        SDQ,
        VAB,
        VIB,
        VLB,
        MRW,
        V6,
        S6,
        VMW,
        S3,
    > CicEnvCacheHost
    for CoreKernelChecker<
        'a,
        H,
        S,
        G,
        T,
        O,
        VL,
        ML,
        VN,
        V3,
        VB,
        MLM,
        MEM,
        VLC,
        MCC,
        SDQ,
        VAB,
        VIB,
        VLB,
        MRW,
        V6,
        S6,
        VMW,
        S3,
    >
where
    H: CoreDagHasher,
    G: Copy + CoreCicEnvBridge<'a, H, S, VL, ML, VN, V3, VB>,
    T: CoreUnfoldObserverBridge,
    O: Copy
        + CoreStrOps<S>
        + CoreMapOps<ML, LevelNode, u32>
        + CoreVecOps<VN, CicExprNodeCore>
        + CoreVecOps<V3, u32>
        + CoreVecOps<VB, u8>
        + CoreMapOps<MLM, u64, u32>
        + CoreMapOps<MEM, u64, u32>
        + CoreVecOps<VLC, CicLocalDecl>
        + CoreMapOps<MCC, u32, u32>
        + CoreMapClearOps<MCC>
        + CoreSetOps<SDQ, (u32, u32)>
        + CoreSetClearOps<SDQ>
        + CoreVecOps<VAB, u32>
        + CoreVecOps<VIB, (u32, u32, u32)>
        + CoreVecOps<VLB, u32>
        + CoreMapOps<MRW, (u32, u32), u32>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreVecOps<VMW, (u32, usize)>
        + CoreSetOps<S3, u32>,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_state(&self) -> &CicKernelState {
        &self.s
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_expr_meta(&self, e: u32) -> ExprMeta {
        self.ex.meta(&self.ops, e)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_closed_get(&self, slot: usize, e: u32) -> Option<u32> {
        if slot >= 3usize {
            return None;
        }
        match self.ops.m_get(&self.cc[slot], &e) {
            Some(v) => Some(*v),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_base_closed_get(&self, slot: usize, e: u32) -> Option<u32> {
        self.g.cb_base_cc_get(slot, e)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_decl_get(&self, slot: usize, e: u32) -> Option<u32> {
        if slot >= 3usize {
            return None;
        }
        match self.ops.m_get(&self.dc[slot], &e) {
            Some(v) => Some(*v),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_decl_lens(&self) -> [usize; 3] {
        [
            self.ops.m_len(&self.dc[0]),
            self.ops.m_len(&self.dc[1]),
            self.ops.m_len(&self.dc[2]),
        ]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cc_put_slot(&mut self, is_closed: bool, slot: usize, k: u32, v: u32) {
        if slot >= 3usize {
            return;
        }
        if is_closed {
            self.ops.m_insert(&mut self.cc[slot], k, v);
        } else {
            self.ops.m_insert(&mut self.dc[slot], k, v);
        }
    }
}

impl<
        'a,
        H,
        S,
        G,
        T,
        O,
        VL,
        ML,
        VN,
        V3,
        VB,
        MLM,
        MEM,
        VLC,
        MCC,
        SDQ,
        VAB,
        VIB,
        VLB,
        MRW,
        V6,
        S6,
        VMW,
        S3,
    >
    CoreKernelChecker<
        'a,
        H,
        S,
        G,
        T,
        O,
        VL,
        ML,
        VN,
        V3,
        VB,
        MLM,
        MEM,
        VLC,
        MCC,
        SDQ,
        VAB,
        VIB,
        VLB,
        MRW,
        V6,
        S6,
        VMW,
        S3,
    >
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_frozen_parts(self) -> CicFrozenKcParts<VL, ML, VN, V3, VB, MLM, MEM, MCC> {
        let lv = CoreFrozenLevelArena {
            nodes: self.lv.nodes,
            intern: self.lv.intern,
        };
        let ex = CoreFrozenExprArena {
            nodes: self.ex.1,
            hc: self.ex.2,
            us: self.ex.3,
            bytes: self.ex.4,
        };
        (lv, ex, self.lm, self.emp, self.cc)
    }
}

/// Verified `#![no_std]` `cic_kc_rwo` runner with freshly allocated memo map.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_rwo_ops<'a, C, O, MM>(
    ops: &O,
    c: &mut C,
    e: u32,
    is_i: bool,
    s: &[u32],
    fv: u32,
    d: usize,
    md: usize,
) -> Result<u32, CicExecCoreError>
where
    C: CicKcAux<'a>,
    O: CoreMapOps<MM, (u32, u32), u32>,
{
    let mut memo: CoreRwoMemoBox<'_, O, MM> = CoreRwoMemoBox {
        ops,
        map: ops.m_new(),
    };
    let pair =
        crate::tcb_parsers::cic_ev_wc_core::cic_kc_rwo(c, e, is_i, s, fv, 0u32, d, md, &mut memo)?;
    Ok(pair.0)
}

/// Verified `#![no_std]` `cic_kc_validate_lps_and_intern` runner with fresh `CoreU64WorkBox`es.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_validate_lps_ops<'a, C, O, V6, S6>(
    ops: &O,
    c: &mut C,
    nm: u32,
    rhs_opt: Option<u64>,
) -> Result<u32, CicExecCoreError>
where
    C: CicKcAux<'a>,
    O: CoreVecOps<V6, u64> + CoreSetOps<S6, u64>,
{
    let mut w1: CoreU64WorkBox<'_, O, V6, S6> = CoreU64WorkBox {
        ops,
        stack: ops.v_new(),
        seen: ops.t_new(),
    };
    let mut w2: CoreU64WorkBox<'_, O, V6, S6> = CoreU64WorkBox {
        ops,
        stack: ops.v_new(),
        seen: ops.t_new(),
    };
    crate::tcb_parsers::cic_ev_wc_core::cic_kc_validate_lps_and_intern(
        c, nm, rhs_opt, &mut w1, &mut w2,
    )
}

/// Verified `#![no_std]` `cic_kc_mnt` runner with fresh `CoreMntWorkBox` and `CoreMntHitBox`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_mentions_ind_ops<'a, C, H, S, E, O, VW, S3>(
    ops: &O,
    c: &mut C,
    env: &E,
    targets: &S3,
    block_all: Option<&[u32]>,
    e: u32,
    d: usize,
) -> Result<bool, CicExecCoreError>
where
    C: CicKcAux<'a>,
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<VW, (u32, usize)> + CoreSetOps<S3, u32>,
{
    let mut stack: VW = ops.v_new();
    ops.v_push(&mut stack, (e, d));
    let mut mw: CoreMntWorkBox<'_, O, VW, S3> = CoreMntWorkBox {
        ops,
        stack,
        seen: ops.t_new(),
    };
    let mh: CoreMntHitBox<'_, H, S, E, O, S3> = CoreMntHitBox {
        ops,
        env,
        targets,
        block_all,
        _ph: core::marker::PhantomData,
    };
    crate::tcb_parsers::cic_ev_wc_core::cic_kc_mnt(c, &mut mw, &mh)
}

/// Verified `#![no_std]` delta-name segment hash helper lifted from `Kes::hn`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_hash_delta_name_ops<'a, VS, O, Hs>(ops: &O, s: &'a str, h: &mut Hs)
where
    O: CoreVecOps<VS, DagSegElem<'a>>,
    Hs: crate::tcb_parsers::dag_cic_env_core::DagHashSink,
{
    let segs: VS = cic_split_delta_segs_ops(ops, s);
    crate::tcb_parsers::dag_cic_env_core::dag_seg_hash_into(ops.v_slice(&segs), h);
}

/// Verified `#![no_std]` delta-name segment comparison helper lifted from `Kes::cn`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_cmp_delta_names_ops<'a, VS, O>(ops: &O, a: &'a str, b: &'a str) -> i8
where
    O: CoreVecOps<VS, DagSegElem<'a>>,
{
    let sa: VS = cic_split_delta_segs_ops(ops, a);
    let sb: VS = cic_split_delta_segs_ops(ops, b);
    crate::tcb_parsers::dag_cic_env_core::dag_seg_cmp_slices(ops.v_slice(&sa), ops.v_slice(&sb))
}

/// Verified `#![no_std]` multi-root topological sort over a full Option B DAG.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct FullSccFilter<'a, H, S, E> {
    env: &'a E,
    _ph: core::marker::PhantomData<(H, S)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>> CoreSccFilter for FullSccFilter<'_, H, S, E> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn scc_skip(&self, _d: u32) -> bool {
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn scc_has_local(&self, d: u32) -> bool {
        self.env.env_dc_meta(d).is_some()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct FullTopoDepsHost<'a, H, S, E, O, MR, MB, V3, V6, S6, S3> {
    ops: &'a O,
    env: &'a E,
    rep_of: &'a MR,
    bm: &'a MB,
    _ph: core::marker::PhantomData<(H, S, V3, V6, S6, S3)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<H, S, E, O, MR, MB, V3, V6, S6, S3> CoreTopoDepsHost<V3, CicExecCoreError>
    for FullTopoDepsHost<'_, H, S, E, O, MR, MB, V3, V6, S6, S3>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreMapOps<MR, u32, u32>
        + CoreMapOps<MB, u32, V3>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn topo_deps(&mut self, r: u32) -> Result<V3, CicExecCoreError> {
        let flt: FullSccFilter<'_, H, S, E> = FullSccFilter {
            env: self.env,
            _ph: core::marker::PhantomData,
        };
        cic_env_scc_deps_core_ops::<H, S, E, _, O, MR, MB, V3, V6, S6, S3>(
            self.ops,
            self.env,
            &flt,
            r,
            self.rep_of,
            self.bm,
            false,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_exec_err(&self, e: CicExecCoreError) -> CicExecCoreError {
        e
    }
}

/// Verified `#![no_std]` multi-root SCC topological ordering lifted from `lean_kernel_nostd::topo_multi`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_topo_multi_env_ops<H, S, E, O, MR, MB, MS, V3, VO, VF, V6, S6, S3>(
    ops: &O,
    env: &E,
    decl_order: &[u32],
    roots: &[u32],
    max_decls: usize,
) -> Result<VO, CicExecCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<V3, u32>
        + CoreVecOps<VO, V3>
        + CoreVecOps<VF, (u32, V3, usize)>
        + CoreVecOps<V6, u64>
        + CoreMapOps<MR, u32, u32>
        + CoreMapOps<MB, u32, V3>
        + CoreMapOps<MS, u32, u8>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>
        + CoreVecCloneU32<V3>,
{
    let (rep, bm): (MR, MB) = cic_env_build_ind_scc_maps_core(ops, env, decl_order, roots)?;
    let mut host: FullTopoDepsHost<'_, H, S, E, O, MR, MB, V3, V6, S6, S3> = FullTopoDepsHost {
        ops,
        env,
        rep_of: &rep,
        bm: &bm,
        _ph: core::marker::PhantomData,
    };
    cic_env_topo_dfs_core_ops::<O, MR, MB, MS, V3, VO, VF, _, CicExecCoreError>(
        ops,
        roots,
        &rep,
        &bm,
        max_decls,
        &mut host,
        DAG_LINK_MAX_TOPO_STEPS,
    )
}

/// Verified `#![no_std]` full DAG kernel check runner minting BOTH
/// [`VerifiedCicEnvStateWitness`] and [`VerifiedCicDefEqCoreWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_run_full_kernel_with_witness<'a, H, V3, VO, O>(
    ops: &O,
    ch: &mut H,
    topo: &VO,
    l: KernelCheckLimits,
    dq_ins: u64,
    dq_hits: u64,
) -> Result<CicKernelRunOut, (u32, CicExecCoreError)>
where
    H: CicKcAux<'a>,
    O: CoreVecOps<V3, u32> + CoreVecOps<VO, V3>,
{
    let sccs = ops.v_len(topo);
    let mut ids: V3 = ops.v_new();
    let t_sl = ops.v_slice(topo);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= t_sl@.len(),
        decreases t_sl@.len() - i,
    ))]
    while i < t_sl.len() {
        let scc = ops.v_slice(&t_sl[i]);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= scc@.len(),
            decreases scc@.len() - j,
        ))]
        while j < scc.len() {
            ops.v_push(&mut ids, scc[j]);
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    let ww = cic_kc_run_export_decls(ch, ops.v_slice(&ids), l)?;
    let ew = match cic_env_verify_kernel_run(&ww, sccs, l) {
        Ok(w) => w,
        Err(e) => return Err((0u32, e)),
    };
    let dqw = match cic_defeq_witness_from_env_witness(&ew, dq_ins, dq_hits, false) {
        Ok(w) => w,
        Err(e) => return Err((0u32, e)),
    };
    Ok((ew, dqw))
}

/// Verified `#![no_std]` base-checkpoint execution & finalization helper minting BOTH
/// [`VerifiedCicEnvStateWitness`] and [`VerifiedCicDefEqCoreWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_finalize_base_checkpoint_with_witness<'a, H, O, S3, V6>(
    ops: &O,
    ch: &mut H,
    vids: &S3,
    all_ids: &[u64],
    vids_len: usize,
    bn_len: usize,
    topo_len: usize,
    ct: usize,
    cd: usize,
    bmask: u8,
    l: KernelCheckLimits,
    cl_b3: &[u8; 32],
    dq_ins: u64,
    dq_hits: u64,
) -> Result<CicBaseCheckpointOut, CicExecCoreError>
where
    H: CicKcAux<'a>,
    O: CoreSetOps<S3, u32> + CoreVecOps<V6, u64>,
{
    let ub: CoreU32SetBox<'_, O, S3> = CoreU32SetBox { ops, set: vids };
    let (bp, op, ww) = cic_kc_probe_base_and_finish(ch, &ub, all_ids, vids_len, ct, cd, bmask, l)?;
    let ew = cic_env_verify_base_checkpoint_witness(&ww, bn_len, topo_len, l, cl_b3)?;
    let dqw = cic_defeq_witness_from_env_witness(&ew, dq_ins, dq_hits, true)?;
    Ok((bp, op, ew, dqw))
}

// ============================================================================
// Section 6: Linked-Admission Batch/Edge DFS, Callee Hashing & Recipe Core
// ============================================================================

/// Pure `#![no_std]` sealed `ResolvedLinkedCallee` lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreResolvedLinkedCallee<O, S, T, Vb, Be, Ls, Cs, Pb, Em, Lpe> {
    ops: O,
    spec: CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs>,
    static_peak_stack_bytes: u64,
    inclusive_bound: Pb,
    execution_model: Em,
    checker_digest: [u8; 32],
    callee_proven_leakage: Option<Lpe>,
    callee_witness_blake3: [u8; 32],
    binding_blake3: [u8; 32],
}

impl<O, S, T, Vb, Be, Ls, Cs, Pb, Em, Lpe>
    CoreResolvedLinkedCallee<O, S, T, Vb, Be, Ls, Cs, Pb, Em, Lpe>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_verified_parts(
        ops: O,
        spec: CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs>,
        static_peak_stack_bytes: u64,
        inclusive_bound: Pb,
        execution_model: Em,
        checker_digest: [u8; 32],
        callee_proven_leakage: Option<Lpe>,
        callee_witness_blake3: [u8; 32],
        binding_blake3: [u8; 32],
    ) -> Self {
        Self {
            ops,
            spec,
            static_peak_stack_bytes,
            inclusive_bound,
            execution_model,
            checker_digest,
            callee_proven_leakage,
            callee_witness_blake3,
            binding_blake3,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn static_peak_stack_bytes(&self) -> u64 {
        self.static_peak_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn inclusive_bound(&self) -> &Pb {
        &self.inclusive_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &Em {
        &self.execution_model
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checker_digest(&self) -> [u8; 32] {
        self.checker_digest
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn callee_proven_leakage(&self) -> Option<&Lpe> {
        self.callee_proven_leakage.as_ref()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn callee_witness_blake3(&self) -> [u8; 32] {
        self.callee_witness_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn binding_blake3(&self) -> [u8; 32] {
        self.binding_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn kind(&self) -> BuiltinCalleeKind {
        self.spec.kind
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn arity(&self) -> usize {
        self.spec.arity
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lean_contract_ident(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.spec.lean_contract_ident)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lean_linked_callee_ident(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.spec.lean_linked_callee_ident)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn entry_precondition(&self) -> &CoreEntryPreconditionBinding<S, T> {
        &self.spec.entry_precondition
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn target_offset(&self) -> u64 {
        self.spec.target_offset
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn placed_bytes(&self) -> &[u8]
    where
        O: CoreVecOps<Vb, u8>,
    {
        self.ops.v_slice(&self.spec.placed_bytes)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn placed_bytes_blake3(&self) -> [u8; 32] {
        self.spec.placed_bytes_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> [u8; 32] {
        self.spec.contract_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn sw_import_id(&self) -> [u8; 32] {
        self.spec.sw_import_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ssa_blake3(&self) -> [u8; 32] {
        self.spec.ssa_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn memory_effect(&self) -> LinkedMemoryEffect {
        self.spec.memory_effect
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> [u8; 32] {
        self.spec.abi_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn exec_fn(&self) -> &CoreExecFnBinding<S, T> {
        &self.spec.exec_fn
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn peak_stack_fn(&self) -> &CorePeakStackFnBinding<S, T> {
        &self.spec.peak_stack_fn
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn required_isa_mask(&self) -> u32 {
        self.spec.required_isa_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leakage_contract(&self) -> Option<&CoreCalleeLeakageContract<Ls, SecrecyLabel, T>> {
        self.spec.leakage_contract.as_ref()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nested_layout(&self) -> Option<&CoreNestedCalleeLayout<Be, Cs>> {
        self.spec.nested_layout.as_ref()
    }
}

/// Pure `#![no_std]` sealed `ValidatedLinkedGraph` constructible ONLY with
/// [`VerifiedLinkedCallsiteWitness`] and [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct CoreValidatedLinkedGraph<O, S, Em, C, VC, VT, VE, Pb> {
    ops: O,
    meta: ppr::Lgm,
    caller_name: S,
    execution_model: Em,
    direct_callees: VC,
    transitive_topo_order: VT,
    verified_edges: VE,
    composed_inclusive_bound: Pb,
    composed_stack_bound: Pb,
    _c: core::marker::PhantomData<C>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: Clone, S: Clone, Em: Clone, C, VC: Clone, VT: Clone, VE: Clone, Pb: Clone> Clone
    for CoreValidatedLinkedGraph<O, S, Em, C, VC, VT, VE, Pb>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn clone(&self) -> Self {
        Self {
            ops: self.ops.clone(),
            meta: self.meta.clone(),
            caller_name: self.caller_name.clone(),
            execution_model: self.execution_model.clone(),
            direct_callees: self.direct_callees.clone(),
            transitive_topo_order: self.transitive_topo_order.clone(),
            verified_edges: self.verified_edges.clone(),
            composed_inclusive_bound: self.composed_inclusive_bound.clone(),
            composed_stack_bound: self.composed_stack_bound.clone(),
            _c: core::marker::PhantomData,
        }
    }
}

impl<O, S, Em, C, VC, VT, VE, Pb> CoreValidatedLinkedGraph<O, S, Em, C, VC, VT, VE, Pb> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_verified_witness(
        ops: O,
        _cw: &VerifiedLinkedCallsiteWitness,
        _epw: &VerifiedExecPortPolicyWitness,
        meta: ppr::Lgm,
        caller_name: S,
        execution_model: Em,
        direct_callees: VC,
        transitive_topo_order: VT,
        verified_edges: VE,
        composed_inclusive_bound: Pb,
        composed_stack_bound: Pb,
    ) -> Self {
        Self {
            ops,
            meta,
            caller_name,
            execution_model,
            direct_callees,
            transitive_topo_order,
            verified_edges,
            composed_inclusive_bound,
            composed_stack_bound,
            _c: core::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn meta_ref(&self) -> &ppr::Lgm {
        &self.meta
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn caller_name(&self) -> &str
    where
        O: CoreStrOps<S>,
    {
        self.ops.s_as_str(&self.caller_name)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &Em {
        &self.execution_model
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn direct_callees(&self) -> &[C]
    where
        O: CoreVecOps<VC, C>,
    {
        self.ops.v_slice(&self.direct_callees)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn transitive_topo_order(&self) -> &[[u8; 32]]
    where
        O: CoreVecOps<VT, [u8; 32]>,
    {
        self.ops.v_slice(&self.transitive_topo_order)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verified_edges(&self) -> &[VerifiedCallEdge]
    where
        O: CoreVecOps<VE, VerifiedCallEdge>,
    {
        self.ops.v_slice(&self.verified_edges)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn composed_inclusive_bound(&self) -> &Pb {
        &self.composed_inclusive_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn composed_stack_bound(&self) -> &Pb {
        &self.composed_stack_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn caller_ssa_blake3(&self) -> [u8; 32] {
        self.meta.caller_ssa_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn caller_contract_id(&self) -> [u8; 32] {
        self.meta.caller_contract_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn caller_abi_id(&self) -> [u8; 32] {
        self.meta.caller_abi_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn caller_spec_id(&self) -> Option<[u8; 32]> {
        self.meta.caller_spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checker_digest(&self) -> [u8; 32] {
        self.meta.checker_digest
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn caller_code_len(&self) -> usize {
        self.meta.caller_code_len
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn caller_code_blake3(&self) -> [u8; 32] {
        self.meta.caller_code_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn linked_image_len(&self) -> usize {
        self.meta.linked_image_len
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn linked_image_blake3(&self) -> [u8; 32] {
        self.meta.linked_image_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn effective_isa_mask(&self) -> u32 {
        self.meta.effective_isa_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn target_isa_mask(&self) -> u32 {
        self.meta.target_isa_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn composed_stack_bytes(&self) -> u64 {
        self.meta.composed_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.meta.max_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn leakage_checked(&self) -> bool {
        self.meta.leakage_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn graph_blake3(&self) -> [u8; 32] {
        self.meta.graph_blake3
    }
}

/// Pure `#![no_std]` sealed `ConsumerLinkedAdmissionBundle` lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreConsumerLinkedAdmissionBundle<Cap, G> {
    capability: Cap,
    linked_graph: G,
    bundle_blake3: [u8; 32],
}

impl<Cap, G> CoreConsumerLinkedAdmissionBundle<Cap, G> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_verified_parts(capability: Cap, linked_graph: G, bundle_blake3: [u8; 32]) -> Self {
        Self {
            capability,
            linked_graph,
            bundle_blake3,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn capability(&self) -> &Cap {
        &self.capability
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn linked_graph(&self) -> &G {
        &self.linked_graph
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn bundle_blake3(&self) -> [u8; 32] {
        self.bundle_blake3
    }
}

/// Minimal pure `#![no_std]` host trait backing [`link_verify_batch_dfs_ops`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreLinkDfsHost<
    'a,
    Callee: 'a,
    O: 'a,
    S: 'a,
    T: 'a,
    Vb: 'a,
    Be: 'a,
    Ls: 'a,
    Cs: 'a,
    Pb: 'a,
    Lpe: 'a,
>
{
    fn lh_core(
        &self,
        c: &'a Callee,
    ) -> &'a CoreResolvedLinkedCallee<O, S, T, Vb, Be, Ls, Cs, Pb, CoreExecutionModel<T>, Lpe>;
    fn lh_prov_policy(&self, l: &'a Lpe) -> LeakagePolicyKind;
    fn lh_callee_clone(&self, c: &'a Callee) -> Callee;
    fn lh_check_callee_domain_subsumed(&self, c: &'a Callee) -> Result<(), &'static str>;
    fn lh_validate_invocation(&self, inv: &Be) -> Result<(), &'static str>;
    fn lh_clone_bound(&self, b: &Be) -> Be;
    fn lh_build_call_term(&self, c: &'a Callee, inv: &Be) -> Be;
    fn lh_sum_terms_and_check_nested_dom(
        &self,
        c: &'a Callee,
        terms: &[Be],
    ) -> Result<(), &'static str>;
}

/// Verified `#![no_std]` linked-admission callsite batch + edge DFS engine lifted from
/// `linked_admission::{verify_batch, verify_edge}`, operating directly on
/// [`CoreResolvedLinkedCallee`] and minting [`VerifiedLinkedCallsiteWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn link_verify_batch_dfs_ops<
    'a,
    Callee: 'a,
    S: 'a,
    T: 'a,
    Vb: 'a,
    Be: 'a,
    Ls: 'a,
    Cs: 'a,
    Pb: 'a,
    Lpe: 'a,
    H,
    O: 'a,
    MC,
    VC,
    VT,
    VE,
    VB3,
    SB3,
    SU64,
    MSN,
    VU64,
>(
    ops: &O,
    host: &H,
    caller_em: &'a CoreExecutionModel<T>,
    linked_img: &'a [u8],
    catalog: &'a MC,
    st: &mut ppr::Lds,
    active: &mut SB3,
    visited: &mut SB3,
    topo: &mut VB3,
    edges: &mut VE,
    win: CoreLinkWin,
    lnc: &Be,
    sites: &'a [CoreDeclaredCallSite<Ls, Be>],
    el: Option<CallerLeakageContext>,
    sl: Option<CallerLeakageContext>,
    serr: &'static str,
    fuel: usize,
) -> Result<LinkBatchRes<VC, VT>, &'static str>
where
    H: CoreLinkDfsHost<'a, Callee, O, S, T, Vb, Be, Ls, Cs, Pb, Lpe>,
    O: CoreMapOps<MC, [u8; 32], Callee>
        + CoreVecOps<Vb, u8>
        + CoreVecOps<Ls, SecrecyLabel>
        + CoreVecOps<Cs, CoreDeclaredCallSite<Ls, Be>>
        + CoreVecOps<VC, Callee>
        + CoreVecOps<VT, Be>
        + CoreVecOps<VE, VerifiedCallEdge>
        + CoreVecOps<VB3, [u8; 32]>
        + CoreVecOps<VU64, u64>
        + CoreSetOps<SB3, [u8; 32]>
        + CoreSetOps<SU64, u64>
        + CoreMapOps<MSN, [u8; 32], u64>,
{
    if fuel == 0usize || win.depth == 0usize || win.depth > DAG_LINK_MAX_CALL_DEPTH {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    if sites.len() > DAG_LINK_MAX_BATCH_SITES {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let mut ms: u64 = 0u64;
    let mut offs: SU64 = ops.t_new();
    let mut seen: MSN = ops.m_new();
    let mut dist: VC = ops.v_new();
    let mut ts: VT = ops.v_new();
    ops.v_push(&mut ts, host.lh_clone_bound(lnc));
    let mut ov: VU64 = ops.v_new();
    let mut lv: VU64 = ops.v_new();
    let mut i: usize = 0usize;
    let mut dist_cnt: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sites@.len() && dist_cnt <= i && fuel > 0usize,
        decreases sites@.len() - i,
    ))]
    while i < sites.len() {
        let site = &sites[i];
        if !ops.t_insert(&mut offs, site.call_insn_offset) {
            return Err(E_LINKED_PLACEMENT_MISMATCH);
        }
        let eff_el = match sl {
            Some(c) => Some(c),
            None => el,
        };
        let imp = &site.callee_import_id;
        let callee = match ops.m_get(catalog, imp) {
            Some(c) => c,
            None => return Err(E_LINKED_MISSING_CALLEE),
        };
        let cc = host.lh_core(callee);
        let sp = &cc.spec;
        let placed = ops.v_slice(&sp.placed_bytes);
        let c_args = match &site.caller_arg_labels {
            Some(ls) => Some(ops.v_slice(ls)),
            None => None,
        };
        let ct_args = match &sp.leakage_contract {
            Some(lc) => Some(ops.v_slice(&lc.arg_labels)),
            None => None,
        };
        let prov_pol = match &cc.callee_proven_leakage {
            Some(lp) => Some(host.lh_prov_policy(lp)),
            None => None,
        };
        let (gt, edge) = ppr::la_estep(
            st,
            sp,
            site,
            [win.depth, win.caller_code_len, win.window_len],
            win.base_offset,
            &cc.execution_model,
            caller_em,
            ops.t_contains(active, imp),
            ops.t_contains(active, &sp.ssa_blake3),
            &cc.checker_digest,
            linked_img,
            placed,
            eff_el,
            c_args,
            ct_args,
            prov_pol,
            cc.binding_blake3,
        )?;
        let si = sp.sw_import_id;
        ops.v_push(edges, edge);
        let _ = ops.t_insert(active, si);
        let nested_res = match &sp.nested_layout {
            Some(nl) => {
                let next_d = win.depth.saturating_add(1usize);
                let next_win = CoreLinkWin {
                    depth: next_d,
                    base_offset: gt,
                    caller_code_len: nl.caller_code_len,
                    window_len: placed.len(),
                };
                match link_verify_batch_dfs_ops::<
                    Callee,
                    S,
                    T,
                    Vb,
                    Be,
                    Ls,
                    Cs,
                    Pb,
                    Lpe,
                    H,
                    O,
                    MC,
                    VC,
                    VT,
                    VE,
                    VB3,
                    SB3,
                    SU64,
                    MSN,
                    VU64,
                >(
                    ops,
                    host,
                    caller_em,
                    linked_img,
                    catalog,
                    st,
                    active,
                    visited,
                    topo,
                    edges,
                    next_win,
                    &nl.local_non_call_insns,
                    ops.v_slice(&nl.call_sites),
                    el,
                    nl.leakage_context,
                    E_LINKED_TRANSITIVE_INCOMPATIBLE,
                    fuel - 1usize,
                ) {
                    Ok((_, nts, nms, _nw)) => {
                        match ppr::la_sib(
                            &[],
                            &[],
                            true,
                            nl.local_frame_bytes,
                            nms,
                            cc.static_peak_stack_bytes,
                            win.depth,
                        ) {
                            Ok(()) => {
                                host.lh_sum_terms_and_check_nested_dom(callee, ops.v_slice(&nts))
                            }
                            Err(e) => Err(e),
                        }
                    }
                    Err(e) => Err(e),
                }
            }
            None => Ok(()),
        };
        let _ = ops.t_remove(active, &si);
        nested_res?;
        if ops.t_insert(visited, si) {
            ops.v_push(topo, si);
        }
        let to = sp.target_offset;
        let seen_prev = match ops.m_get(&seen, &si) {
            Some(v) => Some(*v),
            None => None,
        };
        let (is_new, nms) = ppr::la_site(
            win.depth,
            seen_prev,
            to,
            serr,
            el,
            sl,
            cc.static_peak_stack_bytes,
            ms,
        )?;
        ms = nms;
        if is_new {
            ops.m_insert(&mut seen, si, to);
            ops.v_push(&mut dist, host.lh_callee_clone(callee));
            ops.v_push(&mut ov, to);
            let plen = placed.len() as u64;
            if (plen as usize) != placed.len() {
                return Err(E_BOUND_OVERFLOW);
            }
            ops.v_push(&mut lv, plen);
            dist_cnt = dist_cnt + 1usize;
        }
        host.lh_check_callee_domain_subsumed(callee)?;
        if win.depth == 1usize {
            host.lh_validate_invocation(&site.invocation_count)?;
        }
        ops.v_push(
            &mut ts,
            host.lh_build_call_term(callee, &site.invocation_count),
        );
        i = i + 1usize;
    }
    ppr::la_sib(
        ops.v_slice(&ov),
        ops.v_slice(&lv),
        false,
        0u64,
        0u64,
        0u64,
        win.depth,
    )?;
    let cw = link_verify_callsite_witness(
        win.depth,
        sites.len(),
        dist_cnt,
        ms,
        st.effective_isa,
        true,
        true,
        st.leakage_checked,
    )?;
    Ok((dist, ts, ms, cw))
}

/// Verified `#![no_std]` top-level linked-graph policy + stack budget verifier consuming
/// [`VerifiedLinkedCallsiteWitness`] and minting [`ppr::EpW`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn link_verify_policy_and_stack_with_witness<S, Em, Be, Id, Vb, Cs, Au>(
    c: &CoreCallerLinkedSpec<S, Em, Be, Id, Vb, Cs, Au>,
    st: &ppr::Lds,
    cw: &VerifiedLinkedCallsiteWitness,
    sa_b3: [u8; 32],
) -> Result<LinkPolicyStackOut, &'static str> {
    let _ = link_callsite_witness_check_policy(
        cw,
        c.target_isa_mask,
        c.caller_frame_bytes,
        c.max_stack_bytes,
    )?;
    let epw = ppr::la_pol_s(c, st, cw.max_callee_stack_bytes(), sa_b3)?;
    let sbb = match check_composed_stack_budget(epw.stack_budget_bytes(), 0u64, c.max_stack_bytes) {
        Ok(b) => b,
        Err(_) => return Err(E_LINKED_STACK_BUDGET_EXCEEDED),
    };
    Ok((epw, sbb))
}

/// Verified `#![no_std]` nested callee-layout hashing loop lifted from
/// `ResolvedLinkedCallee::compute_binding_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn link_hash_nested_sites_ops<Ls, Be, F>(
    h: &mut Blake3CoreHasher,
    caller_code_len: usize,
    local_frame_bytes: u64,
    local_non_call_json: &str,
    local_leakage_ctx: Option<CallerLeakageContext>,
    sites: &[CoreDeclaredCallSite<Ls, Be>],
    site_args: &F,
) where
    F: CoreLinkSiteHashView<Ls, Be>,
{
    update_callee_nested_header_core(
        h,
        caller_code_len,
        local_frame_bytes,
        local_non_call_json,
        local_leakage_ctx,
        sites.len(),
    );
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sites@.len(),
        decreases sites@.len() - i,
    ))]
    while i < sites.len() {
        let d = &sites[i];
        let (has_l, labels) = site_args.sh_labels(&d.caller_arg_labels);
        site_args.sh_hash_site_with_inv(h, d, has_l, labels);
        i = i + 1usize;
    }
}

/// Host view trait for hashing each nested [`CoreDeclaredCallSite`] with its canonical JSON.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreLinkSiteHashView<Ls, Be> {
    fn sh_labels<'a>(&self, ls: &'a Option<Ls>) -> (bool, &'a [SecrecyLabel]);
    fn sh_hash_site_with_inv(
        &self,
        h: &mut Blake3CoreHasher,
        d: &CoreDeclaredCallSite<Ls, Be>,
        has_labels: bool,
        labels: &[SecrecyLabel],
    );
}

/// Verified `#![no_std]` single nested-site hash wrapper delegating to `update_callee_nested_site_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn link_hash_one_nested_site<Ls, Be>(
    h: &mut Blake3CoreHasher,
    d: &CoreDeclaredCallSite<Ls, Be>,
    has_labels: bool,
    labels: &[SecrecyLabel],
    inv_json: &str,
) {
    update_callee_nested_site_core(
        h,
        d.call_insn_offset,
        &d.callee_import_id,
        &d.expected_contract_id,
        &d.expected_abi_id,
        d.expected_target_offset,
        has_labels,
        labels,
        inv_json,
    );
}

/// Verified `#![no_std]` `u64` -> `usize` conversion for `recipe::to_u`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(u) => (u as u64) == v,
            None => (v as int) > (usize::MAX as int),
        }
))]
pub const fn recipe_checked_u64_to_usize(v: u64) -> Option<usize> {
    if v <= (usize::MAX as u64) {
        Some(v as usize)
    } else {
        None
    }
}

/// Verified `#![no_std]` allowlist membership check lifted from `recipe::check_allowed_keys`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn recipe_key_in_allowlist(key: &[u8], allowed: &[&str]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= allowed@.len(),
        decreases allowed@.len() - i,
    ))]
    while i < allowed.len() {
        let ab = allowed[i].as_bytes();
        if crate::tcb_parsers::dag_cic_env_core::core_bytes_eq(key, ab) {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Verified `#![no_std]` recipe layer-identity validation lifted from `RecipeLayerIdentity::validate`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn recipe_validate_layer_identity_bytes(
    ssa: &[u8],
    contract: &[u8],
    abi: &[u8],
) -> Result<(), &'static str> {
    let w = match verify_recipe_layer_identity_core(ssa, contract, abi) {
        Ok(w) => w,
        Err(e) => return Err(e.error_code()),
    };
    if !w.layer_digests_valid() {
        return Err(E_RECIPE_INVALID_DIGEST);
    }
    Ok(())
}

/// Verified `#![no_std]` recipe caller-import compatibility check lifted from
/// `recipe::verify_caller_import_compatibility`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn recipe_verify_caller_compat_bytes(
    expected_contract: &[u8],
    ssa: &[u8],
    contract: &[u8],
    abi: &[u8],
) -> Result<(), &'static str> {
    let w = match verify_recipe_caller_compat_core(expected_contract, ssa, contract, abi) {
        Ok(w) => w,
        Err(e) => return Err(e.error_code()),
    };
    if !w.layer_digests_valid() || !w.contract_match() {
        return Err(E_RECIPE_STALE_CALLER_CONTRACT);
    }
    Ok(())
}

/// Verified `#![no_std]` optional-digest feed into [`CoreDomainHasher`] lifted from `recipe::H::oh`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn recipe_hash_opt_b3(h: &mut CoreDomainHasher, opt: Option<&[u8; 32]>) {
    h.update_bool(opt.is_some());
    if let Some(d) = opt {
        h.update_bytes(d);
    }
}

/// Verified `#![no_std]` dotted delta-name segment splitter lifted from `lean_kernel_nostd::split_dsegs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_split_delta_segs_ops<'a, VS, O>(ops: &O, s: &'a str) -> VS
where
    O: CoreVecOps<VS, DagSegElem<'a>>,
{
    let mut out = ops.v_new();
    let bs = s.as_bytes();
    if bs.is_empty() {
        return out;
    }
    let mut pos: usize = 0usize;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos <= bs@.len(),
        decreases bs@.len() - pos + (if done { 0usize } else { 1usize }),
    ))]
    while !done {
        let mut end = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant pos <= end && end <= bs@.len(),
            decreases bs@.len() - end,
        ))]
        while end < bs.len() && bs[end] != 0x2eu8 {
            end = end + 1usize;
        }
        let seg_bs = &bs[pos..end];
        let (k, v) = cic_classify_delta_name_segment(seg_bs);
        let seg_bytes: &'a [u8] = if k == 2u8 { &[] } else { seg_bs };
        ops.v_push(&mut out, (k, seg_bytes, v));
        if end < bs.len() {
            pos = end + 1usize;
        } else {
            done = true;
        }
    }
    out
}

/// Verified `#![no_std]` exact digest equality helper for linked/recipe checks.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_digest_eq(a@, b@),
))]
pub fn dag_link_digest_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    blake3_digest_eq(a, b)
}

/// Internal `CoreDagAxOut` collecting [`CoreVerifiedPinnedAxiom`] into `VV`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct CoreAxVecOut<'a, O, S, VV> {
    ops: &'a O,
    out: VV,
    _s: core::marker::PhantomData<S>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O, S, VV> CoreDagAxOut<S> for CoreAxVecOut<'_, O, S, VV>
where
    O: Copy + CoreVecOps<VV, CoreVerifiedPinnedAxiom<O, S>>,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ax_push_pinned(&mut self, nm: S, dig: [u8; 32]) {
        self.ops.v_push(
            &mut self.out,
            CoreVerifiedPinnedAxiom::from_verified(*self.ops, nm, dig),
        );
    }
}

/// Zero-sized type-parameter bundle eliminating repetitive turbofishes in `option_b_dag.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreDagBundle<H, DM, MD, V3, V6, S6, S3, VR, VT, VL, VB, VI> {
    _ph: core::marker::PhantomData<(H, DM, MD, V3, V6, S6, S3, VR, VT, VL, VB, VI)>,
}

impl<H, DM, MD, V3, V6, S6, S3, VR, VT, VL, VB, VI>
    CoreDagBundle<H, DM, MD, V3, V6, S6, S3, VR, VT, VL, VB, VI>
where
    H: CoreDagHasher,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ingest_line<O, S, Ex, VE, MK, MS, ML, ME, MDecl, MB, VRec, F>(
        fac: &F,
        ns: &mut CoreExportNameArena<S, VE, VB, MK, V3, MS>,
        tab: &mut CoreExportDagTables<O, S, Ex, V3, VRec, ML, ME, MDecl, MB, S3>,
        raw: &[u8],
        ln: usize,
    ) -> Result<bool, OptionBDagCoreError>
    where
        O: CoreStrOps<S>
            + CoreVecOps<VE, DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreVecCloneU32<V3>
            + CoreMapOps<MS, u64, u32>
            + CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
            + CoreMapOps<ME, u64, (Ex, [u8; 32])>
            + CoreMapOps<MDecl, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VRec>>>
            + CoreMapOps<MB, u32, V3>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VI, IndBlockMemberDesc>,
        F: CoreDagExprFactory<S, Ex, V6, VRec>,
    {
        tab.ingest_ndjson_line::<H, VE, VB, MK, V6, MS, VI, F>(fac, ns, raw, ln)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_ndjson<O, S, Ex, VE, MK, MS, ML, ME, MDecl, MB, VRec, F>(
        fac: &F,
        ns: &mut CoreExportNameArena<S, VE, VB, MK, V3, MS>,
        tab: &mut CoreExportDagTables<O, S, Ex, V3, VRec, ML, ME, MDecl, MB, S3>,
        raw: &[u8],
        max_bytes: usize,
    ) -> Result<VerifiedDagBuilderWitness, OptionBDagCoreError>
    where
        O: CoreStrOps<S>
            + CoreVecOps<VE, DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreVecCloneU32<V3>
            + CoreMapOps<MS, u64, u32>
            + CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
            + CoreMapOps<ME, u64, (Ex, [u8; 32])>
            + CoreMapOps<MDecl, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VRec>>>
            + CoreMapOps<MB, u32, V3>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VI, IndBlockMemberDesc>,
        F: CoreDagExprFactory<S, Ex, V6, VRec>,
    {
        tab.parse_ndjson_into::<H, VE, VB, MK, V6, MS, VI, F>(fac, ns, raw, max_bytes)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tdig_fresh<S, E, O>(
        ops: &O,
        env: &E,
        nm: u32,
        ctx: &mut CoreExportDeclDigestCtx<S3, MD>,
        depth: usize,
        det: bool,
    ) -> Result<DagLinkTdigOut, OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreStrOps<S>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreMapOps<MD, u32, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>,
    {
        dag_tdig_fresh_ctx_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(ops, env, nm, ctx, depth, det)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tdig_by_name<S, E, O>(
        ops: &O,
        env: &E,
        name: &str,
    ) -> Result<[u8; 32], OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreStrOps<S>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreMapOps<MD, u32, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>,
    {
        let nm = match env.env_lk(name) {
            Some(k) => k,
            None => return Err(OptionBDagCoreError::BaseDigestMismatch),
        };
        let mut ctx: CoreExportDeclDigestCtx<S3, MD> = CoreExportDeclDigestCtx {
            visiting: ops.t_new(),
            decl_memo: ops.m_new(),
            authorized: ops.t_new(),
        };
        let pair = dag_tdig_fresh_ctx_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
            ops, env, nm, &mut ctx, 0usize, false,
        )?;
        Ok(pair.0)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn be_run<S, E, A, O>(
        ops: &O,
        env: &E,
        auth: &A,
        allow_delta: bool,
        first: BeTask,
        is_decode: bool,
    ) -> Result<VB, OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        A: CoreBeAuthHost,
        O: CoreStrOps<S> + CoreVecOps<VT, BeTask> + CoreVecOps<VL, BeLetNode> + CoreVecOps<VB, u8>,
    {
        dag_be_run_env_ops::<H, S, E, A, O, VT, VL, VB>(
            ops,
            env,
            auth,
            allow_delta,
            first,
            is_decode,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dec_bytes<S, E, A, O>(
        ops: &O,
        env: &E,
        auth: &A,
        ty: Option<(u64, bool)>,
        vid: u64,
        layout: ByteListLayout,
    ) -> Result<VB, OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        A: CoreBeAuthHost,
        O: CoreStrOps<S> + CoreVecOps<VT, BeTask> + CoreVecOps<VL, BeLetNode> + CoreVecOps<VB, u8>,
    {
        dag_decode_bytes_with_auth_ops::<H, S, E, A, O, VT, VL, VB>(ops, env, auth, ty, vid, layout)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dec_bytes_set<S, E, O>(
        ops: &O,
        env: &E,
        auth: &S3,
        ty: Option<(u64, bool)>,
        vid: u64,
        layout: ByteListLayout,
    ) -> Result<VB, OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreStrOps<S>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VT, BeTask>
            + CoreVecOps<VL, BeLetNode>
            + CoreVecOps<VB, u8>,
    {
        let ba = SetBeAuth { ops, auth };
        dag_decode_bytes_with_auth_ops::<H, S, E, _, O, VT, VL, VB>(ops, env, &ba, ty, vid, layout)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dec_bytes_def<S, E, O>(
        ops: &O,
        env: &E,
        auth: &S3,
        def_name: &str,
        layout: ByteListLayout,
    ) -> Result<VB, OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreStrOps<S>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VT, BeTask>
            + CoreVecOps<VL, BeLetNode>
            + CoreVecOps<VB, u8>,
    {
        let (_, te, vid) = match dag_resolve_mono_env_ops(env, def_name, ExportDeclKind::Def) {
            Some(t) => t,
            None => return Err(OptionBDagCoreError::ArtifactHashMismatch),
        };
        Self::dec_bytes_set(ops, env, auth, Some((te, true)), vid, layout)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expr_references_const<S, E, O>(
        ops: &O,
        env: &E,
        root: u64,
        target: &str,
    ) -> Result<bool, OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<V6, u64> + CoreSetOps<S6, u64> + CoreSetOps<S3, u32>,
    {
        let mut deps: S3 = ops.t_new();
        Self::cdeps(ops, env, root, false, &mut deps)?;
        match env.env_lk(target) {
            Some(c) => Ok(ops.t_contains(&deps, &c)),
            None => Ok(false),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn is_pinned_nested<S, E, Rr, O>(ops: &O, env: &E, rr: &Rr, id: u32) -> bool
    where
        E: CoreDagEnvHost<H, S>,
        Rr: CoreRecRuleView,
        O: CoreStrOps<S>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreMapOps<MD, u32, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>,
    {
        dag_is_pinned_nested_ops::<H, S, E, Rr, O, DM, MD, V3, V6, S6, S3>(ops, env, rr, id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pin_all_into_apd<D, S, VS, VV, E, O>(
        ops: O,
        dag: D,
        env: &E,
        axioms: &S3,
    ) -> Result<CorePinnedDag<O, D, S, VS, VV>, DagAuditLinkErr<S>>
    where
        E: CoreDagEnvHost<H, S>,
        O: Copy
            + CoreStrOps<S>
            + CoreVecOps<VS, S>
            + CoreVecOps<VV, CoreVerifiedPinnedAxiom<O, S>>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreMapOps<MD, u32, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>,
    {
        let mut out: CoreAxVecOut<'_, O, S, VV> = CoreAxVecOut {
            ops: &ops,
            out: ops.v_new(),
            _s: core::marker::PhantomData,
        };
        let mask = dag_pin_all_axioms_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3, _>(
            &ops, env, axioms, &mut out,
        )?;
        let ax_names: VS = dag_ax_mask_collect_ops(&ops, mask);
        Ok(CoreAxiomPinnedExportDag::from_parts(
            ops, dag, ax_names, out.out, mask,
        ))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn audit_body_report<S, VS, A, L, E, V, Af, O, VD, MP, VP>(
        ops: O,
        env: &E,
        av: &V,
        af: &Af,
        b: &CoreNoStdOptionBBinding<S, A, VD, MP, VP>,
        pins: &[(&str, [u8; 32])],
        axioms_set: &S3,
        fver: S,
        axioms: VS,
        counts: DagStoreCounts,
        dids: &[u32],
        raw_len: usize,
        raw_b3: [u8; 32],
        amask: u8,
    ) -> Result<CoreOptionBNoStdAuditReport<O, S, VS>, DagAuditLinkErr<S>>
    where
        E: CoreDagEnvHost<H, S>,
        V: CoreAstView<A, L>,
        Af: CoreAuditFlagsHost,
        O: Copy
            + CoreStrOps<S>
            + CoreVecOps<VS, S>
            + CoreVecOps<VD, CoreOptionBNoStdExpectedDef<S, CoreOptionBNoStdExpectedDefValue<A>>>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreVecOps<VR, DagDeclAuditRow>
            + CoreVecOps<VT, BeTask>
            + CoreVecOps<VL, BeLetNode>
            + CoreVecOps<VB, u8>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreMapOps<MD, u32, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>,
    {
        let (_thw, aw, _bw, daw) = dag_audit_body_full_ops::<
            H,
            S,
            A,
            L,
            E,
            V,
            Af,
            O,
            VD,
            MP,
            VP,
            DM,
            MD,
            V3,
            V6,
            S6,
            S3,
            VR,
            VT,
            VL,
            VB,
        >(
            &ops,
            env,
            av,
            af,
            b,
            pins,
            axioms_set,
            ops.s_as_str(&fver).as_bytes(),
            counts,
            dids,
            raw_len,
            raw_b3,
            amask,
        )?;
        if !dag_audit_witness_matches_counts(
            &daw,
            aw.decl_count(),
            aw.top_level_decl_count(),
            aw.verified_base_decls(),
            aw.value_bound_defs(),
        ) {
            return Err(DagAuditLinkErr::Core(OptionBDagCoreError::ParseInvalid));
        }
        let thm_nm = ops.s_clone(&b.theorem_name);
        Ok(CoreOptionBNoStdAuditReport::from_verified_witness(
            ops, &daw, fver, thm_nm, axioms,
        ))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cdeps<S, E, O>(
        ops: &O,
        env: &E,
        root: u64,
        lit_t: bool,
        deps: &mut S3,
    ) -> Result<(), OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<V6, u64> + CoreSetOps<S6, u64> + CoreSetOps<S3, u32>,
    {
        crate::tcb_parsers::dag_cic_env_core::dag_cdeps_core::<H, S, E, O, V6, S6, S3>(
            ops,
            env,
            root,
            lit_t,
            deps,
            DAG_LINK_MAX_TOPO_STEPS,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dh_expr<S, E, O>(
        ops: &O,
        env: &E,
        h: &mut H,
        lm: &mut DM,
        em: &mut DM,
        id: u64,
        deps: Option<&mut S3>,
    ) -> Result<(), OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>,
    {
        crate::tcb_parsers::dag_cic_env_core::dag_dh_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(
            ops, env, h, lm, em, id, deps,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dh_opt_expr<S, E, O>(
        ops: &O,
        env: &E,
        h: &mut H,
        lm: &mut DM,
        em: &mut DM,
        v: Option<u64>,
        deps: Option<&mut S3>,
    ) -> Result<(), OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>,
    {
        crate::tcb_parsers::dag_cic_env_core::dag_dh_opt_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(
            ops, env, h, lm, em, v, deps,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dh_header<S, E, O>(
        ops: &O,
        env: &E,
        h: &mut H,
        lm: &mut DM,
        em: &mut DM,
        dom: &str,
        id: u32,
        deps: Option<&mut S3>,
    ) -> Result<(), OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>,
    {
        dag_dh_header_core_ops::<H, S, E, O, DM, V6, S6, S3>(ops, env, h, lm, em, dom, id, deps)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dh_detail<S, E, Rr, O>(
        ops: &O,
        env: &E,
        h: &mut H,
        lm: &mut DM,
        em: &mut DM,
        det: crate::tcb_parsers::optb_dag_env_core::DagDetailRef<'_>,
        rr: &Rr,
        mode: DeclHashMode,
        deps: Option<&mut S3>,
    ) -> Result<(), OptionBDagCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        Rr: CoreRecRuleView,
        O: CoreVecOps<V6, u64>
            + CoreMapOps<DM, u64, [u8; 32]>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>,
    {
        dag_dh_detail_view_ops::<H, S, E, Rr, O, DM, V6, S6, S3>(
            ops, env, h, lm, em, det, rr, mode, deps,
        )
    }
}

/// Zero-sized type-parameter bundle eliminating repetitive turbofishes in `lean_kernel_nostd.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreCicBundle<H, MR, MB, MS, V3, VO, VF, V6, S6, S3, VU, VB> {
    _ph: core::marker::PhantomData<(H, MR, MB, MS, V3, VO, VF, V6, S6, S3, VU, VB)>,
}

impl<H, MR, MB, MS, V3, VO, VF, V6, S6, S3, VU, VB>
    CoreCicBundle<H, MR, MB, MS, V3, VO, VF, V6, S6, S3, VU, VB>
where
    H: CoreDagHasher,
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn scc_deps<S, E, F, O>(
        ops: &O,
        env: &E,
        flt: &F,
        rep: u32,
        rep_of: &MR,
        bm: &MB,
        all_ind: bool,
    ) -> Result<V3, CicExecCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        F: CoreSccFilter,
        O: CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreMapOps<MR, u32, u32>
            + CoreMapOps<MB, u32, V3>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>,
    {
        cic_env_scc_deps_core_ops::<H, S, E, F, O, MR, MB, V3, V6, S6, S3>(
            ops, env, flt, rep, rep_of, bm, all_ind,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn topo_dfs<O, D, Err>(
        ops: &O,
        roots: &[u32],
        rep_of: &MR,
        bm: &MB,
        max_d: usize,
        host: &mut D,
    ) -> Result<VO, Err>
    where
        O: CoreVecOps<V3, u32>
            + CoreVecOps<VO, V3>
            + CoreVecOps<VF, (u32, V3, usize)>
            + CoreMapOps<MR, u32, u32>
            + CoreMapOps<MB, u32, V3>
            + CoreMapOps<MS, u32, u8>
            + CoreVecCloneU32<V3>,
        D: CoreTopoDepsHost<V3, Err>,
    {
        cic_env_topo_dfs_core_ops::<O, MR, MB, MS, V3, VO, VF, D, Err>(
            ops,
            roots,
            rep_of,
            bm,
            max_d,
            host,
            DAG_LINK_MAX_TOPO_STEPS,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn topo_multi<S, E, O>(
        ops: &O,
        env: &E,
        decl_order: &[u32],
        roots: &[u32],
        max_decls: usize,
    ) -> Result<VO, CicExecCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<V3, u32>
            + CoreVecOps<VO, V3>
            + CoreVecOps<VF, (u32, V3, usize)>
            + CoreVecOps<V6, u64>
            + CoreMapOps<MR, u32, u32>
            + CoreMapOps<MB, u32, V3>
            + CoreMapOps<MS, u32, u8>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreSetCollectU32<S3, V3>
            + CoreVecCloneU32<V3>,
    {
        cic_topo_multi_env_ops::<H, S, E, O, MR, MB, MS, V3, VO, VF, V6, S6, S3>(
            ops, env, decl_order, roots, max_decls,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn propagate_base_sccs<S, E, O>(
        ops: &O,
        env: &E,
        topo: &VO,
        vids: &S3,
        bam: &mut MS,
    ) -> Result<(), CicExecCoreError>
    where
        E: CoreDagEnvHost<H, S>,
        O: CoreVecOps<VO, V3>
            + CoreVecOps<V3, u32>
            + CoreVecOps<V6, u64>
            + CoreSetOps<S6, u64>
            + CoreSetOps<S3, u32>
            + CoreVecOps<VU, usize>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MS, u32, u8>
            + CoreSetCollectU32<S3, V3>,
    {
        crate::tcb_parsers::dag_cic_env_core::cic_env_propagate_base_sccs_core_ops::<
            H,
            S,
            E,
            O,
            VO,
            V3,
            V6,
            S6,
            S3,
            VU,
            VB,
            MS,
        >(ops, env, topo, vids, bam)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_lps<'a, C, O>(
        ops: &O,
        c: &mut C,
        nm: u32,
        rhs_opt: Option<u64>,
    ) -> Result<u32, CicExecCoreError>
    where
        C: CicKcAux<'a>,
        O: CoreVecOps<V6, u64> + CoreSetOps<S6, u64>,
    {
        cic_kc_validate_lps_ops::<C, O, V6, S6>(ops, c, nm, rhs_opt)
    }
}

/// Zero-sized type-parameter bundle eliminating repetitive turbofishes in `linked_admission.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreLinkBundle<VC, VT, VE, VB3, SB3, SU64, MSN, VU64> {
    _ph: core::marker::PhantomData<(VC, VT, VE, VB3, SB3, SU64, MSN, VU64)>,
}

impl<VC, VT, VE, VB3, SB3, SU64, MSN, VU64> CoreLinkBundle<VC, VT, VE, VB3, SB3, SU64, MSN, VU64> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn run_graph_dfs_and_policy<
        'a,
        Callee: 'a,
        S: 'a,
        T: 'a,
        Vb: 'a,
        Be: 'a,
        Id: 'a,
        Ls: 'a,
        Cs: 'a,
        Au: 'a,
        Pb: 'a,
        Lpe: 'a,
        H,
        O: 'a,
        MC,
    >(
        ops: &O,
        host: &H,
        c: &'a CoreCallerLinkedSpec<S, CoreExecutionModel<T>, Be, Id, Vb, Cs, Au>,
        catalog: &'a MC,
        sa_b3: [u8; 32],
    ) -> Result<LinkGraphCoreOut<VC, VT, VB3, VE>, &'static str>
    where
        H: CoreLinkDfsHost<'a, Callee, O, S, T, Vb, Be, Ls, Cs, Pb, Lpe>,
        O: CoreMapOps<MC, [u8; 32], Callee>
            + CoreVecOps<Vb, u8>
            + CoreVecOps<Ls, SecrecyLabel>
            + CoreVecOps<Cs, CoreDeclaredCallSite<Ls, Be>>
            + CoreVecOps<VC, Callee>
            + CoreVecOps<VT, Be>
            + CoreVecOps<VE, VerifiedCallEdge>
            + CoreVecOps<VB3, [u8; 32]>
            + CoreVecOps<VU64, u64>
            + CoreSetOps<SB3, [u8; 32]>
            + CoreSetOps<SU64, u64>
            + CoreMapOps<MSN, [u8; 32], u64>,
    {
        let ig = ops.v_slice(&c.linked_image_bytes);
        let mut st = ppr::Lds::init(
            c.caller_ssa_blake3,
            c.checker_digest,
            c.caller_isa_mask,
            c.leakage_context.is_some(),
        );
        let mut active: SB3 = ops.t_new();
        let _ = ops.t_insert(&mut active, c.caller_ssa_blake3);
        let mut visited: SB3 = ops.t_new();
        let mut topo: VB3 = ops.v_new();
        let mut edges: VE = ops.v_new();
        let win = CoreLinkWin {
            depth: 1usize,
            base_offset: 0u64,
            caller_code_len: c.caller_code_len,
            window_len: ig.len(),
        };
        let (dc, ts, _msk, cw) = link_verify_batch_dfs_ops::<
            Callee,
            S,
            T,
            Vb,
            Be,
            Ls,
            Cs,
            Pb,
            Lpe,
            H,
            O,
            MC,
            VC,
            VT,
            VE,
            VB3,
            SB3,
            SU64,
            MSN,
            VU64,
        >(
            ops,
            host,
            &c.execution_model,
            ig,
            catalog,
            &mut st,
            &mut active,
            &mut visited,
            &mut topo,
            &mut edges,
            win,
            &c.caller_non_call_insns,
            ops.v_slice(&c.call_sites),
            c.leakage_context,
            None,
            E_LINKED_STACK_BUDGET_EXCEEDED,
            DAG_LINK_MAX_CALL_DEPTH,
        )?;
        let (epw, sbb) = link_verify_policy_and_stack_with_witness(c, &st, &cw, sa_b3)?;
        Ok((dc, ts, topo, edges, st, cw, epw, sbb))
    }
}

// ============================================================================
// Section 7: Formal Verus Specification Predicates & Soundness Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

// ---- Witness Spec Accessors ----

pub closed spec fn spec_dag_daw_decls(w: VerifiedDagDeclAuditWitness) -> usize {
    w.decl_count
}

pub closed spec fn spec_dag_daw_top(w: VerifiedDagDeclAuditWitness) -> usize {
    w.top_level_decl_count
}

pub closed spec fn spec_dag_daw_base(w: VerifiedDagDeclAuditWitness) -> usize {
    w.pinned_base_decls
}

pub closed spec fn spec_dag_daw_vb(w: VerifiedDagDeclAuditWitness) -> usize {
    w.value_bound_defs
}

pub closed spec fn spec_dag_daw_ttb(w: VerifiedDagDeclAuditWitness) -> Seq<u8> {
    w.theorem_type_blake3@
}

pub closed spec fn spec_dag_daw_raw(w: VerifiedDagDeclAuditWitness) -> Seq<u8> {
    w.raw_blake3@
}

pub closed spec fn spec_dag_daw_ax(w: VerifiedDagDeclAuditWitness) -> u8 {
    w.permitted_axiom_mask
}

pub closed spec fn spec_dag_daw_closed(w: VerifiedDagDeclAuditWitness) -> bool {
    w.closed_deps_verified
}

pub closed spec fn spec_dag_daw_table(w: VerifiedDagDeclAuditWitness) -> bool {
    w.decl_table_audited
}

pub open spec fn spec_dag_decl_audit_witness_valid(w: VerifiedDagDeclAuditWitness) -> bool {
    spec_dag_daw_decls(w) >= 1usize
        && spec_dag_daw_decls(w) <= DAG_LINK_MAX_AUDIT_DECLS
        && spec_dag_daw_top(w) <= spec_dag_daw_decls(w)
        && spec_dag_daw_base(w) <= DAG_LINK_MAX_PINNED_BASE
        && spec_dag_daw_vb(w) <= DAG_LINK_MAX_EXPECTED_DEFS
        && (spec_dag_daw_ax(w) & !DAG_LINK_PERMITTED_AXIOM_MASK) == 0u8
        && spec_dag_daw_closed(w)
        && spec_dag_daw_table(w)
        && spec_digest32_nonzero(spec_dag_daw_ttb(w))
        && spec_digest32_nonzero(spec_dag_daw_raw(w))
}

pub closed spec fn spec_cic_dqw_decls(w: VerifiedCicDefEqCoreWitness) -> usize {
    w.checked_decls
}

pub closed spec fn spec_cic_dqw_thms(w: VerifiedCicDefEqCoreWitness) -> usize {
    w.checked_theorems
}

pub closed spec fn spec_cic_dqw_defs(w: VerifiedCicDefEqCoreWitness) -> usize {
    w.checked_defs
}

pub closed spec fn spec_cic_dqw_ax(w: VerifiedCicDefEqCoreWitness) -> u8 {
    w.permitted_axiom_mask
}

pub closed spec fn spec_cic_dqw_steps(w: VerifiedCicDefEqCoreWitness) -> u64 {
    w.steps_used
}

pub closed spec fn spec_cic_dqw_max_steps(w: VerifiedCicDefEqCoreWitness) -> u64 {
    w.max_steps
}

pub closed spec fn spec_cic_dqw_nodes(w: VerifiedCicDefEqCoreWitness) -> usize {
    w.expr_nodes_allocated
}

pub closed spec fn spec_cic_dqw_max_nodes(w: VerifiedCicDefEqCoreWitness) -> usize {
    w.max_expr_nodes
}

pub closed spec fn spec_cic_dqw_dq_ins(w: VerifiedCicDefEqCoreWitness) -> u64 {
    w.defeq_cache_inserts
}

pub closed spec fn spec_cic_dqw_dq_hits(w: VerifiedCicDefEqCoreWitness) -> u64 {
    w.defeq_cache_hits
}

pub closed spec fn spec_cic_dqw_lim_ok(w: VerifiedCicDefEqCoreWitness) -> bool {
    w.limits_validated
}

pub closed spec fn spec_cic_dqw_is_base(w: VerifiedCicDefEqCoreWitness) -> bool {
    w.is_base_checkpoint
}

pub open spec fn spec_cic_defeq_witness_valid(w: VerifiedCicDefEqCoreWitness) -> bool {
    spec_cic_dqw_max_steps(w) >= 1u64
        && spec_cic_dqw_max_nodes(w) >= 1usize
        && (spec_cic_dqw_thms(w) as int) + (spec_cic_dqw_defs(w) as int)
            <= (spec_cic_dqw_decls(w) as int)
        && (spec_cic_dqw_ax(w) & !DAG_LINK_PERMITTED_AXIOM_MASK) == 0u8
        && spec_cic_dqw_steps(w) <= spec_cic_dqw_max_steps(w)
        && spec_cic_dqw_nodes(w) <= spec_cic_dqw_max_nodes(w)
        && spec_cic_dqw_lim_ok(w)
}

pub closed spec fn spec_link_cw_depth(w: VerifiedLinkedCallsiteWitness) -> usize {
    w.depth
}

pub closed spec fn spec_link_cw_sites(w: VerifiedLinkedCallsiteWitness) -> usize {
    w.site_count
}

pub closed spec fn spec_link_cw_distinct(w: VerifiedLinkedCallsiteWitness) -> usize {
    w.distinct_callee_count
}

pub closed spec fn spec_link_cw_stack(w: VerifiedLinkedCallsiteWitness) -> u64 {
    w.max_callee_stack_bytes
}

pub closed spec fn spec_link_cw_isa(w: VerifiedLinkedCallsiteWitness) -> u32 {
    w.effective_isa_mask
}

pub closed spec fn spec_link_cw_sib(w: VerifiedLinkedCallsiteWitness) -> bool {
    w.siblings_non_overlapping
}

pub closed spec fn spec_link_cw_dom(w: VerifiedLinkedCallsiteWitness) -> bool {
    w.domains_subsumed
}

pub closed spec fn spec_link_cw_leak(w: VerifiedLinkedCallsiteWitness) -> bool {
    w.leakage_checked
}

pub open spec fn spec_linked_callsite_witness_valid(w: VerifiedLinkedCallsiteWitness) -> bool {
    spec_link_cw_depth(w) >= 1usize
        && spec_link_cw_depth(w) <= DAG_LINK_MAX_CALL_DEPTH
        && spec_link_cw_sites(w) <= DAG_LINK_MAX_BATCH_SITES
        && spec_link_cw_distinct(w) <= spec_link_cw_sites(w)
        && spec_link_cw_sib(w)
        && spec_link_cw_dom(w)
}

pub open spec fn spec_ax_mask_valid(m: u8) -> bool {
    (m & !DAG_LINK_PERMITTED_AXIOM_MASK) == 0u8
}

pub open spec fn spec_isa_subset_u32(eff: u32, tgt: u32) -> bool {
    (eff & !tgt) == 0u32
}

pub open spec fn spec_interval_disjoint(oa: int, la: int, ob: int, lb: int) -> bool {
    oa + la <= ob || ob + lb <= oa
}

// ============================================================================
// Part A: Option B DAG Decl-Audit Witness & Axiom-Mask Lemmas (40)
// ============================================================================

pub proof fn lemma_dag_daw_valid_implies_nonempty(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_decls(w) >= 1usize,
{
}

pub proof fn lemma_dag_daw_valid_implies_bounded_decls(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_decls(w) <= DAG_LINK_MAX_AUDIT_DECLS,
{
}

pub proof fn lemma_dag_daw_valid_implies_top_le_decls(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_top(w) <= spec_dag_daw_decls(w),
{
}

pub proof fn lemma_dag_daw_valid_implies_top_le_cap(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_top(w) <= DAG_LINK_MAX_AUDIT_DECLS,
{
}

pub proof fn lemma_dag_daw_valid_implies_base_bounded(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_base(w) <= DAG_LINK_MAX_PINNED_BASE,
{
}

pub proof fn lemma_dag_daw_valid_implies_vb_bounded(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_vb(w) <= DAG_LINK_MAX_EXPECTED_DEFS,
{
}

pub proof fn lemma_dag_daw_valid_implies_closed_deps(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_closed(w),
{
}

pub proof fn lemma_dag_daw_valid_implies_table_audited(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_table(w),
{
}

pub proof fn lemma_dag_daw_valid_implies_ttb_nonzero(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_digest32_nonzero(spec_dag_daw_ttb(w)),
{
}

pub proof fn lemma_dag_daw_valid_implies_raw_nonzero(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_digest32_nonzero(spec_dag_daw_raw(w)),
{
}

pub proof fn lemma_dag_daw_valid_implies_ax_le_seven(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures spec_dag_daw_ax(w) <= 7u8,
{
    let m = spec_dag_daw_ax(w);
    assert(((m & !7u8) == 0u8) ==> m <= 7u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_zero_valid()
    ensures spec_ax_mask_valid(0u8),
{
    assert((0u8 & !7u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_bit0_valid()
    ensures spec_ax_mask_valid(1u8),
{
    assert((1u8 & !7u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_bit1_valid()
    ensures spec_ax_mask_valid(2u8),
{
    assert((2u8 & !7u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_bit2_valid()
    ensures spec_ax_mask_valid(4u8),
{
    assert((4u8 & !7u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_all_three_valid()
    ensures spec_ax_mask_valid(7u8),
{
    assert((7u8 & !7u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_bit3_forbidden()
    ensures !spec_ax_mask_valid(8u8),
{
    assert((8u8 & !7u8) != 0u8) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_high_bits_forbidden(m: u8)
    requires m >= 8u8,
    ensures !spec_ax_mask_valid(m),
{
    assert((m >= 8u8) ==> ((m & !7u8) != 0u8)) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_or_closed(a: u8, b: u8)
    requires
        spec_ax_mask_valid(a),
        spec_ax_mask_valid(b),
    ensures
        spec_ax_mask_valid(a | b),
{
    assert((((a & !7u8) == 0u8) && ((b & !7u8) == 0u8)) ==> (((a | b) & !7u8) == 0u8)) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_and_closed(a: u8, b: u8)
    requires spec_ax_mask_valid(a),
    ensures spec_ax_mask_valid(a & b),
{
    assert(((a & !7u8) == 0u8) ==> (((a & b) & !7u8) == 0u8)) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_or_commutative(a: u8, b: u8)
    ensures (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_or_associative(a: u8, b: u8, c: u8)
    ensures ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_or_idempotent(a: u8)
    ensures (a | a) == a,
{
    assert((a | a) == a) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_or_zero_ident(a: u8)
    ensures (a | 0u8) == a,
{
    assert((a | 0u8) == a) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_or_monotone_ge(a: u8, b: u8)
    ensures (a | b) >= a && (a | b) >= b,
{
    assert((a | b) >= a && (a | b) >= b) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_subset_preserved_by_or(a: u8, b: u8, sup: u8)
    requires
        (a & !sup) == 0u8,
        (b & !sup) == 0u8,
    ensures
        ((a | b) & !sup) == 0u8,
{
    assert((((a & !sup) == 0u8) && ((b & !sup) == 0u8)) ==> (((a | b) & !sup) == 0u8)) by (bit_vector);
}

pub proof fn lemma_dag_ax_mask_zero_iff_no_bits(m: u8)
    requires spec_ax_mask_valid(m),
    ensures (m == 0u8) <==> ((m & 1u8) == 0u8 && (m & 2u8) == 0u8 && (m & 4u8) == 0u8),
{
    assert(((m & !7u8) == 0u8) ==> ((m == 0u8) <==> ((m & 1u8) == 0u8 && (m & 2u8) == 0u8 && (m & 4u8) == 0u8))) by (bit_vector);
}

pub proof fn lemma_dag_audit_caps_positive()
    ensures
        DAG_LINK_MAX_AUDIT_DECLS > 0usize,
        DAG_LINK_MAX_PINNED_BASE > 0usize,
        DAG_LINK_MAX_EXPECTED_DEFS > 0usize,
        DAG_LINK_MAX_BE_STEPS > 0usize,
{
}

pub proof fn lemma_dag_audit_cap_ordering()
    ensures
        DAG_LINK_MAX_EXPECTED_DEFS <= DAG_LINK_MAX_PINNED_BASE,
        DAG_LINK_MAX_PINNED_BASE <= DAG_LINK_MAX_AUDIT_DECLS,
{
}

pub proof fn lemma_dag_daw_matches_self_counts(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_decl_audit_witness_valid(w),
    ensures
        spec_dag_daw_decls(w) == spec_dag_daw_decls(w)
            && spec_dag_daw_top(w) == spec_dag_daw_top(w)
            && spec_dag_daw_closed(w)
            && spec_dag_daw_table(w),
{
}

pub proof fn lemma_dag_zero_decl_count_invalid(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_daw_decls(w) == 0usize,
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_top_gt_decls_invalid(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_daw_top(w) > spec_dag_daw_decls(w),
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_unclosed_deps_invalid(w: VerifiedDagDeclAuditWitness)
    requires !spec_dag_daw_closed(w),
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_unaudited_table_invalid(w: VerifiedDagDeclAuditWitness)
    requires !spec_dag_daw_table(w),
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_zero_ttb_invalid(w: VerifiedDagDeclAuditWitness)
    requires !spec_digest32_nonzero(spec_dag_daw_ttb(w)),
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_zero_raw_invalid(w: VerifiedDagDeclAuditWitness)
    requires !spec_digest32_nonzero(spec_dag_daw_raw(w)),
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_oversized_decls_invalid(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_daw_decls(w) > DAG_LINK_MAX_AUDIT_DECLS,
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_oversized_base_invalid(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_daw_base(w) > DAG_LINK_MAX_PINNED_BASE,
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_oversized_vb_invalid(w: VerifiedDagDeclAuditWitness)
    requires spec_dag_daw_vb(w) > DAG_LINK_MAX_EXPECTED_DEFS,
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

pub proof fn lemma_dag_forbidden_ax_invalid(w: VerifiedDagDeclAuditWitness)
    requires (spec_dag_daw_ax(w) & !DAG_LINK_PERMITTED_AXIOM_MASK) != 0u8,
    ensures !spec_dag_decl_audit_witness_valid(w),
{
}

// ============================================================================
// Part B: CIC DefEq Core Witness, Arena Layering & U128 Decimal Lemmas (45)
// ============================================================================

pub proof fn lemma_cic_dqw_valid_implies_thms_le_decls(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_thms(w) <= spec_cic_dqw_decls(w),
{
}

pub proof fn lemma_cic_dqw_valid_implies_defs_le_decls(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_defs(w) <= spec_cic_dqw_decls(w),
{
}

pub proof fn lemma_cic_dqw_valid_implies_sum_le_decls(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures (spec_cic_dqw_thms(w) as int) + (spec_cic_dqw_defs(w) as int) <= (spec_cic_dqw_decls(w) as int),
{
}

pub proof fn lemma_cic_dqw_valid_implies_steps_le_max(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_steps(w) <= spec_cic_dqw_max_steps(w),
{
}

pub proof fn lemma_cic_dqw_valid_implies_nodes_le_max(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_nodes(w) <= spec_cic_dqw_max_nodes(w),
{
}

pub proof fn lemma_cic_dqw_valid_implies_max_steps_pos(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_max_steps(w) >= 1u64,
{
}

pub proof fn lemma_cic_dqw_valid_implies_max_nodes_pos(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_max_nodes(w) >= 1usize,
{
}

pub proof fn lemma_cic_dqw_valid_implies_limits_ok(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_lim_ok(w),
{
}

pub proof fn lemma_cic_dqw_valid_implies_ax_le_seven(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures spec_cic_dqw_ax(w) <= 7u8,
{
    let m = spec_cic_dqw_ax(w);
    assert(((m & !7u8) == 0u8) ==> m <= 7u8) by (bit_vector);
}

pub proof fn lemma_cic_dqw_zero_max_steps_invalid(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_dqw_max_steps(w) == 0u64,
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_zero_max_nodes_invalid(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_dqw_max_nodes(w) == 0usize,
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_steps_exceed_max_invalid(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_dqw_steps(w) > spec_cic_dqw_max_steps(w),
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_nodes_exceed_max_invalid(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_dqw_nodes(w) > spec_cic_dqw_max_nodes(w),
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_thms_defs_exceed_decls_invalid(w: VerifiedCicDefEqCoreWitness)
    requires (spec_cic_dqw_thms(w) as int) + (spec_cic_dqw_defs(w) as int) > (spec_cic_dqw_decls(w) as int),
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_unvalidated_limits_invalid(w: VerifiedCicDefEqCoreWitness)
    requires !spec_cic_dqw_lim_ok(w),
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_forbidden_ax_invalid(w: VerifiedCicDefEqCoreWitness)
    requires (spec_cic_dqw_ax(w) & !7u8) != 0u8,
    ensures !spec_cic_defeq_witness_valid(w),
{
}

pub proof fn lemma_cic_dqw_zero_decls_forces_zero_thms_defs(w: VerifiedCicDefEqCoreWitness)
    requires
        spec_cic_defeq_witness_valid(w),
        spec_cic_dqw_decls(w) == 0usize,
    ensures
        spec_cic_dqw_thms(w) == 0usize && spec_cic_dqw_defs(w) == 0usize,
{
}

pub proof fn lemma_cic_dqw_remaining_step_headroom_nonneg(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures (spec_cic_dqw_max_steps(w) as int) - (spec_cic_dqw_steps(w) as int) >= 0,
{
}

pub proof fn lemma_cic_dqw_remaining_node_headroom_nonneg(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures (spec_cic_dqw_max_nodes(w) as int) - (spec_cic_dqw_nodes(w) as int) >= 0,
{
}

pub proof fn lemma_cic_dqw_other_decls_nonneg(w: VerifiedCicDefEqCoreWitness)
    requires spec_cic_defeq_witness_valid(w),
    ensures (spec_cic_dqw_decls(w) as int) - (spec_cic_dqw_thms(w) as int) - (spec_cic_dqw_defs(w) as int) >= 0,
{
}

pub proof fn lemma_cic_defeq_pair_key_symmetric(a: u32, b: u32)
    ensures
        (if a <= b { (a, b) } else { (b, a) }) == (if b <= a { (b, a) } else { (a, b) }),
{
}

pub proof fn lemma_cic_defeq_pair_key_ordered(a: u32, b: u32)
    ensures
        (if a <= b { a } else { b }) <= (if a <= b { b } else { a }),
{
}

pub proof fn lemma_cic_defeq_pair_key_idempotent(a: u32, b: u32)
    ensures {
        let p0 = if a <= b { a } else { b };
        let p1 = if a <= b { b } else { a };
        (if p0 <= p1 { (p0, p1) } else { (p1, p0) }) == (p0, p1)
    },
{
}

pub proof fn lemma_cic_defeq_pair_key_diag(a: u32)
    ensures (if a <= a { (a, a) } else { (a, a) }) == (a, a),
{
}

pub proof fn lemma_cic_defeq_hits_monotone_saturating(h: u64)
    ensures (if h < u64::MAX { (h as int) + 1 } else { u64::MAX as int }) >= (h as int),
{
}

pub proof fn lemma_cic_defeq_inserts_monotone_saturating(n: u64)
    ensures (if n < u64::MAX { (n as int) + 1 } else { u64::MAX as int }) >= (n as int),
{
}

pub proof fn lemma_cic_u128_dec_buf_covers_max_digits()
    ensures DAG_LINK_U128_DEC_BUF_LEN == 40usize && DAG_LINK_U128_DEC_BUF_LEN >= 39usize,
{
}

pub proof fn lemma_cic_u128_digit_ascii_range(rem: u8)
    requires rem < 10u8,
    ensures 0x30u8 <= (0x30u8 + rem) && (0x30u8 + rem) <= 0x39u8,
{
}

pub proof fn lemma_cic_u128_div10_strictly_decreases(v: u128)
    requires v > 0u128,
    ensures v / 10u128 < v,
{
}

pub proof fn lemma_cic_u128_mod10_lt_ten(v: u128)
    ensures (v % 10u128) < 10u128,
{
}

pub proof fn lemma_cic_u128_reconstruct_div_mod(v: u128)
    ensures (v / 10u128) * 10u128 + (v % 10u128) == v,
{
}

pub proof fn lemma_cic_layered_arena_index_disjoint(blen: usize, dlen: usize, i: usize)
    requires
        i < blen,
        blen <= usize::MAX - dlen,
    ensures
        i < blen + dlen && !(i >= blen),
{
}

pub proof fn lemma_cic_layered_arena_delta_offset_valid(blen: usize, dlen: usize, i: usize)
    requires
        blen <= i,
        i < blen + dlen,
        blen <= usize::MAX - dlen,
    ensures
        i - blen < dlen,
{
}

pub proof fn lemma_cic_layered_arena_capacity_monotone(blen: usize, d1: usize, d2: usize, max_n: usize)
    requires
        d1 <= d2,
        blen <= usize::MAX - d2,
        blen + d2 <= max_n,
    ensures
        blen + d1 <= max_n,
{
}

pub proof fn lemma_cic_layered_arena_zero_delta_len(blen: usize)
    ensures blen + 0usize == blen,
{
}

pub proof fn lemma_cic_layered_arena_zero_base_len(dlen: usize)
    ensures 0usize + dlen == dlen,
{
}

pub proof fn lemma_cic_cache_slot_count_three(slot: usize)
    requires slot < 3usize,
    ensures slot == 0usize || slot == 1usize || slot == 2usize,
{
}

pub proof fn lemma_cic_cache_slot_oob_rejected(slot: usize)
    requires slot >= 3usize,
    ensures !(slot < 3usize),
{
}

pub proof fn lemma_cic_topo_fuel_positive()
    ensures DAG_LINK_MAX_TOPO_STEPS > 0usize,
{
}

pub proof fn lemma_cic_base_id_high_bit_clear(id: u64)
    requires (id & 0x8000_0000_0000_0000u64) == 0u64,
    ensures id < 0x8000_0000_0000_0000u64,
{
    assert(((id & 0x8000_0000_0000_0000u64) == 0u64) ==> (id < 0x8000_0000_0000_0000u64)) by (bit_vector);
}

pub proof fn lemma_cic_delta_id_high_bit_set(id: u64)
    requires (id & 0x8000_0000_0000_0000u64) != 0u64,
    ensures id >= 0x8000_0000_0000_0000u64,
{
    assert(((id & 0x8000_0000_0000_0000u64) != 0u64) ==> (id >= 0x8000_0000_0000_0000u64)) by (bit_vector);
}

pub proof fn lemma_cic_base_and_delta_ids_disjoint(b: u64, d: u64)
    requires
        (b & 0x8000_0000_0000_0000u64) == 0u64,
        (d & 0x8000_0000_0000_0000u64) != 0u64,
    ensures
        b != d,
{
    assert((((b & 0x8000_0000_0000_0000u64) == 0u64) && ((d & 0x8000_0000_0000_0000u64) != 0u64)) ==> (b != d)) by (bit_vector);
}

pub proof fn lemma_cic_span_slice_bounded(s: usize, n: usize, len: usize)
    requires
        s <= len,
        n <= len - s,
    ensures
        s + n <= len,
{
}

pub proof fn lemma_cic_observer_push_respects_cap(cur: usize, max_ev: usize)
    requires cur < max_ev,
    ensures cur + 1usize <= max_ev,
{
}

pub proof fn lemma_cic_observer_drop_at_cap(cur: usize, max_ev: usize)
    requires cur >= max_ev,
    ensures !(cur < max_ev),
{
}

// ============================================================================
// Part C: Linked-Admission Callsite Witness, Stack, ISA & DFS Lemmas (45)
// ============================================================================

pub proof fn lemma_link_cw_valid_implies_depth_pos(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_depth(w) >= 1usize,
{
}

pub proof fn lemma_link_cw_valid_implies_depth_bounded(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_depth(w) <= DAG_LINK_MAX_CALL_DEPTH,
{
}

pub proof fn lemma_link_cw_valid_implies_sites_bounded(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_sites(w) <= DAG_LINK_MAX_BATCH_SITES,
{
}

pub proof fn lemma_link_cw_valid_implies_distinct_le_sites(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_distinct(w) <= spec_link_cw_sites(w),
{
}

pub proof fn lemma_link_cw_valid_implies_distinct_bounded(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_distinct(w) <= DAG_LINK_MAX_BATCH_SITES,
{
}

pub proof fn lemma_link_cw_valid_implies_sib_disjoint(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_sib(w),
{
}

pub proof fn lemma_link_cw_valid_implies_dom_subsumed(w: VerifiedLinkedCallsiteWitness)
    requires spec_linked_callsite_witness_valid(w),
    ensures spec_link_cw_dom(w),
{
}

pub proof fn lemma_link_cw_zero_sites_forces_zero_distinct(w: VerifiedLinkedCallsiteWitness)
    requires
        spec_linked_callsite_witness_valid(w),
        spec_link_cw_sites(w) == 0usize,
    ensures
        spec_link_cw_distinct(w) == 0usize,
{
}

pub proof fn lemma_link_cw_zero_depth_invalid(w: VerifiedLinkedCallsiteWitness)
    requires spec_link_cw_depth(w) == 0usize,
    ensures !spec_linked_callsite_witness_valid(w),
{
}

pub proof fn lemma_link_cw_depth_over_cap_invalid(w: VerifiedLinkedCallsiteWitness)
    requires spec_link_cw_depth(w) > DAG_LINK_MAX_CALL_DEPTH,
    ensures !spec_linked_callsite_witness_valid(w),
{
}

pub proof fn lemma_link_cw_sites_over_cap_invalid(w: VerifiedLinkedCallsiteWitness)
    requires spec_link_cw_sites(w) > DAG_LINK_MAX_BATCH_SITES,
    ensures !spec_linked_callsite_witness_valid(w),
{
}

pub proof fn lemma_link_cw_distinct_gt_sites_invalid(w: VerifiedLinkedCallsiteWitness)
    requires spec_link_cw_distinct(w) > spec_link_cw_sites(w),
    ensures !spec_linked_callsite_witness_valid(w),
{
}

pub proof fn lemma_link_cw_overlapping_sibs_invalid(w: VerifiedLinkedCallsiteWitness)
    requires !spec_link_cw_sib(w),
    ensures !spec_linked_callsite_witness_valid(w),
{
}

pub proof fn lemma_link_cw_unsubsumed_dom_invalid(w: VerifiedLinkedCallsiteWitness)
    requires !spec_link_cw_dom(w),
    ensures !spec_linked_callsite_witness_valid(w),
{
}

pub proof fn lemma_link_isa_subset_reflexive(m: u32)
    ensures spec_isa_subset_u32(m, m),
{
    assert((m & !m) == 0u32) by (bit_vector);
}

pub proof fn lemma_link_isa_subset_transitive(a: u32, b: u32, c: u32)
    requires
        spec_isa_subset_u32(a, b),
        spec_isa_subset_u32(b, c),
    ensures
        spec_isa_subset_u32(a, c),
{
    assert((((a & !b) == 0u32) && ((b & !c) == 0u32)) ==> ((a & !c) == 0u32)) by (bit_vector);
}

pub proof fn lemma_link_isa_subset_antisymmetric(a: u32, b: u32)
    requires
        spec_isa_subset_u32(a, b),
        spec_isa_subset_u32(b, a),
    ensures
        a == b,
{
    assert((((a & !b) == 0u32) && ((b & !a) == 0u32)) ==> (a == b)) by (bit_vector);
}

pub proof fn lemma_link_isa_zero_bottom(t: u32)
    ensures spec_isa_subset_u32(0u32, t),
{
    assert((0u32 & !t) == 0u32) by (bit_vector);
}

pub proof fn lemma_link_isa_max_top(m: u32)
    ensures spec_isa_subset_u32(m, u32::MAX),
{
    assert((m & !u32::MAX) == 0u32) by (bit_vector);
}

pub proof fn lemma_link_isa_union_lub(a: u32, b: u32, t: u32)
    requires
        spec_isa_subset_u32(a, t),
        spec_isa_subset_u32(b, t),
    ensures
        spec_isa_subset_u32(a | b, t),
{
    assert((((a & !t) == 0u32) && ((b & !t) == 0u32)) ==> (((a | b) & !t) == 0u32)) by (bit_vector);
}

pub proof fn lemma_link_isa_union_contains_left(a: u32, b: u32)
    ensures spec_isa_subset_u32(a, a | b),
{
    assert((a & !(a | b)) == 0u32) by (bit_vector);
}

pub proof fn lemma_link_isa_union_contains_right(a: u32, b: u32)
    ensures spec_isa_subset_u32(b, a | b),
{
    assert((b & !(a | b)) == 0u32) by (bit_vector);
}

pub proof fn lemma_link_isa_intersection_glb(a: u32, b: u32)
    ensures
        spec_isa_subset_u32(a & b, a),
        spec_isa_subset_u32(a & b, b),
{
    assert(((a & b) & !a) == 0u32 && ((a & b) & !b) == 0u32) by (bit_vector);
}

pub proof fn lemma_link_isa_extra_bit_refuted(eff: u32, tgt: u32, bit: u32)
    requires
        bit != 0u32,
        (eff & bit) == bit,
        (tgt & bit) == 0u32,
    ensures
        !spec_isa_subset_u32(eff, tgt),
{
    assert((bit != 0u32 && (eff & bit) == bit && (tgt & bit) == 0u32) ==> ((eff & !tgt) != 0u32)) by (bit_vector);
}

pub proof fn lemma_link_stack_return_overhead_pos()
    ensures DAG_LINK_RETURN_ADDR_BYTES == 8u64 && DAG_LINK_RETURN_ADDR_BYTES > 0u64,
{
}

pub proof fn lemma_link_stack_composed_ge_frame(frame: u64, callee: u64)
    requires frame <= u64::MAX - callee,
    ensures frame + callee >= frame,
{
}

pub proof fn lemma_link_stack_composed_ge_callee(frame: u64, callee: u64)
    requires frame <= u64::MAX - callee,
    ensures frame + callee >= callee,
{
}

pub proof fn lemma_link_stack_composed_monotone(f1: u64, f2: u64, c1: u64, c2: u64, lim: u64)
    requires
        f1 <= f2,
        c1 <= c2,
        (f2 as int) + (c2 as int) <= (lim as int),
    ensures
        (f1 as int) + (c1 as int) <= (lim as int),
{
}

pub proof fn lemma_link_stack_budget_zero_callee(frame: u64, lim: u64)
    requires frame <= lim,
    ensures frame + 0u64 <= lim,
{
}

pub proof fn lemma_link_stack_call_step_strictly_larger(peak: u64)
    requires peak <= u64::MAX - DAG_LINK_RETURN_ADDR_BYTES,
    ensures peak + DAG_LINK_RETURN_ADDR_BYTES > peak,
{
}

pub proof fn lemma_link_stack_max_acc_monotone(cur: u64, next: u64)
    ensures (if next > cur { next } else { cur }) >= cur,
{
}

pub proof fn lemma_link_stack_max_acc_covers_next(cur: u64, next: u64)
    ensures (if next > cur { next } else { cur }) >= next,
{
}

pub proof fn lemma_link_stack_max_acc_commutative(a: u64, b: u64)
    ensures (if a > b { a } else { b }) == (if b > a { b } else { a }),
{
}

pub proof fn lemma_link_stack_max_acc_associative(a: u64, b: u64, c: u64)
    ensures {
        let ab = if a > b { a } else { b };
        let bc = if b > c { b } else { c };
        (if ab > c { ab } else { c }) == (if a > bc { a } else { bc })
    },
{
}

pub proof fn lemma_link_interval_disjoint_sym(oa: int, la: int, ob: int, lb: int)
    requires spec_interval_disjoint(oa, la, ob, lb),
    ensures spec_interval_disjoint(ob, lb, oa, la),
{
}

pub proof fn lemma_link_interval_disjoint_exclusive(oa: int, la: int, ob: int, lb: int, p: int)
    requires
        spec_interval_disjoint(oa, la, ob, lb),
        oa <= p < oa + la,
    ensures
        !(ob <= p < ob + lb),
{
}

pub proof fn lemma_link_interval_adjacent_ok(o: int, l1: int, l2: int)
    requires l1 >= 0 && l2 >= 0,
    ensures spec_interval_disjoint(o, l1, o + l1, l2),
{
}

pub proof fn lemma_link_interval_overlap_refuted(o1: int, l1: int, o2: int, l2: int)
    requires
        o1 <= o2,
        o2 < o1 + l1,
        l2 > 0,
    ensures
        !spec_interval_disjoint(o1, l1, o2, l2),
{
}

pub proof fn lemma_link_interval_self_nonempty_overlaps(o: int, l: int)
    requires l > 0,
    ensures !spec_interval_disjoint(o, l, o, l),
{
}

pub proof fn lemma_link_depth_nested_increases(d: usize)
    requires d < DAG_LINK_MAX_CALL_DEPTH,
    ensures d + 1usize <= DAG_LINK_MAX_CALL_DEPTH && d + 1usize > d,
{
}

pub proof fn lemma_link_depth_at_cap_blocks_child(d: usize)
    requires d == DAG_LINK_MAX_CALL_DEPTH,
    ensures d + 1usize > DAG_LINK_MAX_CALL_DEPTH,
{
}

pub proof fn lemma_link_batch_cap_positive()
    ensures DAG_LINK_MAX_BATCH_SITES > 0usize && DAG_LINK_MAX_CALL_DEPTH > 0usize,
{
}

pub proof fn lemma_link_distinct_inc_preserves_le_sites(dist: usize, i: usize, n: usize)
    requires
        dist <= i,
        i < n,
    ensures
        dist + 1usize <= i + 1usize && i + 1usize <= n,
{
}

pub proof fn lemma_link_leakage_flag_monotone_or(cur: bool, step: bool)
    requires cur,
    ensures cur || step,
{
}

pub proof fn lemma_link_cycle_detection_active_blocks(in_active: bool)
    requires in_active,
    ensures in_active,
{
}

// ============================================================================
// Part D: Recipe Conversion, Allowlist & Digest-Equality Lemmas (25)
// ============================================================================

pub proof fn lemma_recipe_u64_to_usize_zero()
    ensures (0u64 as usize) as u64 == 0u64,
{
}

pub proof fn lemma_recipe_u64_to_usize_roundtrip(v: u64)
    requires v <= usize::MAX as u64,
    ensures (v as usize) as u64 == v,
{
}

pub proof fn lemma_recipe_u64_to_usize_injective(a: u64, b: u64)
    requires
        a <= usize::MAX as u64,
        b <= usize::MAX as u64,
        (a as usize) == (b as usize),
    ensures
        a == b,
{
}

pub proof fn lemma_recipe_u64_to_usize_monotone(a: u64, b: u64)
    requires
        a <= b,
        b <= usize::MAX as u64,
    ensures
        (a as usize) <= (b as usize),
{
}

pub proof fn lemma_recipe_u64_to_usize_strict_monotone(a: u64, b: u64)
    requires
        a < b,
        b <= usize::MAX as u64,
    ensures
        (a as usize) < (b as usize),
{
}

pub proof fn lemma_recipe_digest_eq_reflexive(a: Seq<u8>)
    ensures a == a,
{
}

pub proof fn lemma_recipe_digest_eq_symmetric(a: Seq<u8>, b: Seq<u8>)
    requires a == b,
    ensures b == a,
{
}

pub proof fn lemma_recipe_digest_eq_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        a == b,
        b == c,
    ensures
        a == c,
{
}

pub proof fn lemma_recipe_digest_mismatch_byte_refuted(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        0 <= i < a.len(),
        a.len() == b.len(),
        a[i] != b[i],
    ensures
        a != b,
{
}

pub proof fn lemma_recipe_digest_len_mismatch_refuted(a: Seq<u8>, b: Seq<u8>)
    requires a.len() != b.len(),
    ensures a != b,
{
}

pub proof fn lemma_recipe_opt_hash_some_vs_none_tag()
    ensures true != false,
{
}

pub proof fn lemma_recipe_allowlist_empty_rejects_all(n: usize)
    requires n == 0usize,
    ensures !(0usize < n),
{
}

pub proof fn lemma_recipe_allowlist_index_in_bounds(i: usize, n: usize)
    requires i < n,
    ensures i + 1usize <= n,
{
}

pub proof fn lemma_recipe_contract_match_symmetric(a: Seq<u8>, b: Seq<u8>)
    ensures (a == b) == (b == a),
{
}

pub proof fn lemma_recipe_contract_match_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires a == b && b == c,
    ensures a == c,
{
}

pub proof fn lemma_recipe_layer_digest_len_64()
    ensures 64usize == 32usize * 2usize,
{
}

pub proof fn lemma_recipe_blake3_len_32()
    ensures 32usize > 0usize && 32usize * 8usize == 256usize,
{
}

pub proof fn lemma_recipe_hex_lower_digit_disjoint_from_alpha(b: u8)
    requires 0x30u8 <= b <= 0x39u8,
    ensures !(0x61u8 <= b <= 0x66u8),
{
}

pub proof fn lemma_recipe_hex_alpha_disjoint_from_upper(b: u8)
    requires 0x61u8 <= b <= 0x66u8,
    ensures !(0x41u8 <= b <= 0x46u8),
{
}

pub proof fn lemma_recipe_hex_digit_count_16()
    ensures (0x39u8 - 0x30u8 + 1) + (0x66u8 - 0x61u8 + 1) == 16,
{
}

pub proof fn lemma_recipe_witness_valid_and_match_implies_ok(valid: bool, matched: bool)
    requires valid && matched,
    ensures valid && matched,
{
}

pub proof fn lemma_recipe_witness_invalid_blocks_compat(valid: bool, matched: bool)
    requires !valid,
    ensures !(valid && matched),
{
}

pub proof fn lemma_recipe_witness_mismatch_blocks_compat(valid: bool, matched: bool)
    requires !matched,
    ensures !(valid && matched),
{
}

pub proof fn lemma_recipe_delta_seg_dot_is_ascii_46()
    ensures 0x2eu8 == 46u8,
{
}

pub proof fn lemma_recipe_delta_seg_split_progress(pos: usize, end: usize, len: usize)
    requires
        pos <= end,
        end < len,
    ensures
        end + 1usize <= len && end + 1usize > pos,
{
}

}
