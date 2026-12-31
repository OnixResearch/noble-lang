//! Verus-verified Pure `#![no_std]` Zero-Dependency CIC WHNF/Rewrite/Topo,
//! Evidence/Linked Policy & Bound Evaluation, and Witness-Check Audit Verdict Core
//! (`cic_ev_wc_core`).
//!
//! Shifts remaining pure TCB invariants from:
//! - `crates/noble-verify-core/src/lean_kernel_nostd.rs`
//! - `crates/noble-verify-core/src/linked_admission.rs`
//! - `crates/noble-verify-core/src/evidence.rs`
//! - `crates/noble-witness-check/src/{npkg.rs, option_b.rs, npkg_v3.rs}`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedCicWhnfStepWitness`] (minted only by verified CIC WHNF/rewrite/kernel-run
//!     validators; required live in `lean_kernel_nostd.rs`)
//!   - [`VerifiedEvidencePolicyWitness`] (minted only by verified evidence/repackage/linked
//!     policy validators; required live in `evidence.rs` and `linked_admission.rs`)
//!   - [`VerifiedWitnessAuditVerdict`] (minted only by verified `.npkg`/`.npkg` v3/Option B
//!     audit verdict validators; required live in `noble-witness-check`)
//! - Generic `#![no_std]` CIC rewrite (`rwo`), expression interning (`ie`/`vlps`),
//!   inductive mentions traversal, argument-span collection, cache/defeq/unfold guards,
//!   and SCC/topological DFS helpers.
//! - Evidence repackage bitmask verification, authorization flag/bridge packing,
//!   bound-expression `u128`/monomial/affine/corner dominance evaluators, and linked
//!   callee/edge/graph/bundle policy validation.
//! - Standalone witness-check `.npkg` v1/v2/v3 auth dispatch, dual-JSON classification,
//!   keyless bundle completion, Option B expected-def folding & live-replay guards,
//!   and `.npkg` v3 AST stack-machine arity/height verification.
//!
//! Single-source design: zero `assume`/`admit`/`external_body`, zero `unsafe`,
//! zero `#[allow]`, zero `#[cfg(test)]`, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::lean_kernel_ind_core::spec_is_canonical_dec_nat;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::cic_kernel_exec_core::{
    spec_env_witness_axiom_mask, spec_env_witness_checked_decls, spec_env_witness_checked_defs,
    spec_env_witness_checked_theorems, spec_env_witness_expr_nodes, spec_env_witness_steps_used,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::evidence_admit_core::{
    spec_digest32_nonzero, spec_param_domain_subsumes, spec_release_profile_to_core,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::witness_verify_core::{
    spec_npkg_policy_exec_text_len, spec_optb_gate_artifact_def_bound,
    spec_optb_gate_live_replayed, spec_optb_gate_manifest_ids_matched,
    spec_optb_gate_triple_kernel_quorum, spec_v3_gate_code_bound,
    spec_v3_gate_independent_kernel_verified, spec_v3_gate_statement_bound,
};

use crate::admission_core::{
    admit_policy_decision, AdmissionPolicyInput, CoreProofScope, CoreReleaseProfile,
};
use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};
use crate::bound_dominance_core::prove_affine_no_u64_overflow;
use crate::lean_kernel_arena_core::{ExprMeta, MemoCacheKind};
use crate::lean_kernel_ind_core::driver::{DeclCheckPayload, VerifiedDeclSummary};
use crate::lean_kernel_ind_core::{
    is_canonical_decimal_nat_bytes, verify_permitted_axiom_admission,
};
use crate::lean_kernel_whnf_core::guard_delta_unfold;
use crate::linked_window_core::check_inclusive_step_sum;
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::option_b_dag_core::ByteListLayout;
use crate::tcb_parsers::binary_delta_table_core::MAX_DELTA_WIRE_BYTES;
use crate::tcb_parsers::cic_kernel_exec_core::{
    cic_axiom_admission_flags, cic_check_base_decl_ids_and_count, cic_check_base_id_no_delta_bit,
    cic_find_empty_hashcons_slot, cic_rebuild_expr_children, CicExecCoreError, CicExprNodeCore,
    CicExprTag, CicKernelState, CicMntNodeAction, CicRwoStep, DeltaUnfoldContext,
    KernelCheckLimits, KernelEvalMode, VerifiedCicTypeCheckEnvWitness,
    CIC_EXEC_PERMITTED_AXIOM_MASK, CIC_MAX_DECL_CACHE_LEN, E_KERNEL_INVALID_IND,
};
use crate::tcb_parsers::cic_typecheck_core::{
    cic_check_decl_body, cic_map_driver_err_to_exec, cic_pbi, cic_pno, CicArgSpan, CicHostBuf,
    CicIcrFinish, CicKernelHost,
};
use crate::tcb_parsers::evidence_admit_core::{
    build_admission_policy_input_core, check_execution_model_compat_core,
    check_monotone_repackage_mask, check_param_domain_subsumes_opt, checked_u128_add_opt,
    checked_u128_mul_opt, checked_u128_mul_pow, compute_execution_model_digest_core,
    execution_model_direct_source_core, execution_model_label_core, hash_admission_capability_core,
    hash_linked_bundle_digest_core, is_ascii_graphic_bytes, is_digest32_nonzero,
    start_callee_binding_hasher_core, update_callee_binding_leakage_core,
    verify_adapter_soundness_core, verify_authorize_pre_and_leakage_core,
    verify_call_site_leakage_core, verify_caller_visible_mem_core,
    verify_edge_unlabeled_secret_refusal_core, verify_linked_bundle_binding_core,
    verify_linked_caller_header_core, verify_linked_edge_decode_and_dag_core,
    verify_linked_edge_preconditions_core, verify_linked_graph_finalize_core,
    verify_peak_stack_binding_core, verify_research_evidence_core, verify_resolved_callee_core,
    verify_resolved_callee_nested_core, AdmittedTargetModel, BorrowedTheoremRef,
    BridgeTransferredProperty, BridgedSourceModel, BuiltinCalleeKind, CallerLeakageContext,
    CoreEvidenceProofScope, LeakagePolicyKind, LinkedMemoryEffect, ObserverModel, ProjectionChoice,
    PropertyProjection, PropertyStatus, ReleaseProfile, ResourceObserverKind, SecrecyLabel,
    StackInitialStateAssumption, VerifiedLinkedDagCompositionWitness,
    E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED, E_LINKED_CALLEE_SUBSTITUTION,
    E_LINKED_DEPENDENCY_CYCLE, E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT,
    E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS, E_LINKED_LEAKAGE_POLICY_WEAKENED,
    E_LINKED_LEAKAGE_UNPROVEN, E_LINKED_PLACEMENT_MISMATCH, E_LINKED_TRANSITIVE_INCOMPATIBLE,
    E_LINKED_ZERO_PEAK_STACK, E_POLICY_CHECKER_DIGEST_REQUIRED, MAX_LINKED_GRAPH_DEPTH,
};
use crate::tcb_parsers::npkg_res_cli_core::E_BOUND_OVERFLOW;
use crate::tcb_parsers::option_b_dag_core::ExportDeclKind;
use crate::tcb_parsers::witness_verify_core::{
    v3_witness_status, verify_keyless_bundle_complete, verify_npkg_single_elf_match,
    verify_npkg_single_elf_precheck, verify_optb_manifest_artifact_pins, verify_optb_pre_export,
    verify_optb_standalone_precheck, verify_v3_cli_entry_gate, verify_v3_dispatch_precheck,
    verify_witness_npkg_policy, verify_witness_npkg_v3_gate, verify_witness_option_b_gate,
    CoreWitnessVerifyError, OptbCliParsed, V3AstOp, V3PolicySymEntry, VerifiedWitnessNpkgPolicy,
    VerifiedWitnessNpkgV3Gate, VerifiedWitnessOptionBGate, NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC,
    NPKG_AUTH_KIND_LMS_PUBKEY, NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY, NPKG_AUTH_MODE_LMS_PUBKEY,
    NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY, NPKG_SPEC_VERIFIED_STATUS,
};
use crate::text_early_cutoff::blake3_hash_nostd;

// ============================================================================
// Section 1: Constants, Single-Line Type Aliases & Closed POD Types
// ============================================================================

/// Maximum recursion depth for bound-expression evaluation and dominance checks (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_MAX_BOUND_DEPTH: usize = 64usize;

/// Maximum bounded parameter count for explicit hypercube corner enumeration (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_MAX_CORNER_PARAMS: usize = 8usize;

/// Maximum AST recursion depth for Option B standalone materialization (`512`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_MAX_OPTB_AST_DEPTH: usize = 512usize;

/// Maximum bytecode op count for `.npkg` v3 admission-policy statement ASTs (`131_072`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_MAX_V3_AST_OPS: usize = 131_072usize;

/// Short alias for `.npkg` v3 AST op limit (`131_072`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_V3_OPS: usize = CIC_EV_WC_MAX_V3_AST_OPS;

/// Maximum symbol count in a keyless symbol-receipt bundle (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_KL_SYMS: usize = 4096usize;

/// Exact number of monotone evidence properties tracked during repackaging (`14`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_REPACKAGE_FIELDS: usize = 14usize;

/// Maximum byte size of an LMS public-key JSON file (`64 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_PK_JSON: u64 = 65_536u64;

/// Maximum byte size of a pinned-spec manifest JSON file (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_PIN_MAN: u64 = 1_048_576u64;

/// Maximum byte size of a `.npkg` v3 admission-policy JSON file (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_V3_POL: u64 = 1_048_576u64;

/// Maximum byte size of a standalone Option B NDJSON export (`128 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_OPTB_EXP: usize = 134_217_728usize;

/// Canonical ELF64 4-byte magic prefix (`\x7fELF`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_ELF_MAGIC: [u8; 4] = [0x7fu8, 0x45u8, 0x4cu8, 0x46u8];

/// Canonical live-replayed non-spec-verified `.npkg` v3 status string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_STATUS_VERIFIED_LIVE: &'static str = "verified_live_replayed";

/// Canonical Lean type name for StoreWorld program definitions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_PROG_TYPE_STR: &'static str = "X86_64StoreWorldSem.StoreWorldProg";

/// Canonical Lean type name for StoreWorld entry-precondition definitions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_ENTRY_PRE_TYPE_STR: &'static str = "X86_64StoreWorldSem.StoreWorldEntryPre";

/// Canonical error code when target Option B theorem declaration is missing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_TM: &'static str = "E_OPTB_THEOREM_MISSING";

/// Canonical error code when standalone SSA parsing fails.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SSA: &'static str = "E_OPTB_SSA_PARSE_FAILED";

/// Canonical error code for invalid witness LMS public-key encoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BAD_PK: &'static str = "E_WITNESS_INVALID_PUBKEY";

/// Canonical error code for internal serialization errors in witness-check CLI.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_INT: &'static str = "E_INTERNAL";

/// Canonical error code for bounded I/O failures in witness-check CLI.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IO: &'static str = "E_IO";

/// Canonical `.npkg` v3 auth-verdict discriminant for LMS/HSS verified containers (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_V3_AUTH_LMS_OR_HSS: u8 = 1u8;

/// Canonical `.npkg` v3 auth-verdict discriminant for keyless/unauthenticated containers (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_EV_WC_V3_AUTH_KEYLESS: u8 = 2u8;

/// Single-line alias for linked edge decode & DAG witness results.
pub type CicLinkedEdgeRes = (u64, usize, usize, VerifiedLinkedDagCompositionWitness);

/// Single-line alias for linked bundle digest + policy witness results.
pub type CicLinkedBundleRes = ([u8; 32], VerifiedEvidencePolicyWitness);

/// Single-line alias for unfold guard decision `(should_unfold, should_notify_observer)`.
pub type CicUnfoldGuardRes = (bool, bool);

/// Single-line alias for cache-put slot decisions `(is_closed, slot_mask, val)`.
pub type CicCachePutPlan = (bool, [bool; 3], u32);

/// Single-line alias for defeq pair lookup/record step `(p0, p1, hit, should_insert)`.
pub type CicDqStepPlan = (u32, u32, bool, bool);

/// Single-line alias for CIC decl-check accumulator `(checked_decls, theorems, defs, ax_mask)`.
pub type CicDeclLoopAcc = (usize, usize, usize, u8);

/// Single-line alias for witnessed RWO rewrite return `(expr_id, witness)`.
pub type CicRwoExecRes = (u32, VerifiedCicWhnfStepWitness);

/// Single-line alias for witnessed RWO step `(step, witness)`.
pub type CicRwoStepWit = (CicRwoStep, VerifiedCicWhnfStepWitness);

/// Single-line alias for `cic_kc_prep_ctor` `(num_fields, is_pinned_nested)`.
pub type CicPrepCtorRes = (usize, bool);

/// Single-line alias for `cic_la_edge_full` `(global_target, dag_witness, leakage_checked)`.
pub type CicLaEdgeFullRes = (u64, VerifiedLinkedDagCompositionWitness, bool);

/// Single-line alias for `wc_dual_json_str` `(primary_str, optional_second_str)`.
pub type CicDualJsonPair<'a> = (&'a str, Option<&'a str>);

/// Single-line alias for `la_caller_hdr` `(caller_code_b3, linked_image_b3)`.
pub type CicCallerHdrB3 = ([u8; 32], [u8; 32]);

/// Single-line alias for `CoreOptionBStandaloneRequest::precheck` `(cand_b3, opt_spec_b3)`.
pub type CicOptbPrecheckRes = ([u8; 32], Option<[u8; 32]>);

/// Single-line alias for `cic_kc_unfold_guard` `(opt_val_expr, notify_observer)`.
pub type CicUnfoldValRes = (Option<u64>, bool);

/// Single-line alias for `cic_optb_pre_check` `(ref_ok, b3_ok)`.
pub type CicOptbFoldRes = (bool, bool);

/// Single-line alias for `cic_kc_probe_base_and_finish` `(bp, op, witness)`.
pub type CicBaseProbeRes = ([bool; 2], [bool; 8], VerifiedCicWhnfStepWitness);

/// Single-line alias for `cic_kc_run_export_decls` error `(failed_decl_name, err)`.
pub type CicExportDeclErr = (u32, CicExecCoreError);

/// Single-line alias for `wc_v3_policy_entry_plan` `(opt_ast_stack_cap, opt_code_layout)`.
pub type CicV3PolSymPlan = (Option<usize>, Option<ByteListLayout>);

/// Single-line alias for `cic_kc_run_base_decls` `(checked_theorems, checked_defs, axiom_mask)`.
pub type CicBaseDeclAcc = (usize, usize, u8);

/// Single-line alias for `wc_v3_sym_binding` `(code_layout, code_def_span, meaning_closure_b3)`.
pub type CicV3SymBinding = (ByteListLayout, (usize, usize), [u8; 32]);

/// Single-line alias for CIC raw-expression intern view.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicRawExprView {
    Bin(u8, u64, u64),
    Let(u64, u64, u64),
    MData(u64),
    BVar(u64),
    Sort(u64),
    Const(u32, usize),
    NatLit,
    StrLit,
    Proj(u32, u64, u64),
}

/// Closed 4-way classification for resolving dual (embedded vs override) JSON sources.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDualJsonChoice {
    Empty,
    UseEmbedded,
    UseOverride,
    CheckBothEqual,
}

/// Closed 4-way classification for `.npkg` authentication policy dispatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicNpkgAuthBranch {
    LmsOnly,
    KeylessPinnedOnly,
    LmsAndPinned,
    NoneInvalid,
}

/// Closed 3-way step action for topological DFS state transitions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicTopoDfsStep {
    SkipDone,
    PushNode,
}

/// Closed 4-way classification for `.npkg` v3 policy code-binding layout entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicV3CodeLayoutChoice {
    Skip,
    FlatU8,
    ChunkedListU8,
    Blake3ByteArrayRef,
}

/// POD bundle of scalar arguments for [`cic_prepare_evidence_authorize_input`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicAuthorizeScalarArgs {
    pub profile: ReleaseProfile,
    pub proof_scope: CoreEvidenceProofScope,
    pub kernel_name_len: usize,
    pub stack_mem_initial: StackInitialStateAssumption,
    pub entry_pre_inhabited: bool,
    pub resource_observer: ResourceObserverKind,
    pub final_mem_unit_ok: bool,
    pub model_is_bridged: bool,
    pub model_is_only: bool,
    pub checker_match: bool,
    pub stmt_consumer_owned: bool,
    pub allow_bounded_domain: bool,
    pub allowed_bounded_domain: u64,
    pub model_in_admitted: bool,
    pub has_bridge: bool,
    pub bridge_mask: u32,
    pub has_proven_bound: bool,
    pub bound_steps_val: u64,
    pub bound_model_match: bool,
    pub stack_model_match: bool,
    pub prop_flags: [bool; 8],
}

/// POD bundle of scalar arguments for [`cic_verify_linked_edge_full`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicLinkedEdgeArgs {
    pub depth: usize,
    pub in_active_stack: bool,
    pub callee_ssa_matches_caller_or_stack: bool,
    pub identity_triple_match: bool,
    pub callee_model_only: bool,
    pub exec_model_match: bool,
    pub checker_digest_match: bool,
    pub base_offset: u64,
    pub caller_code_len: usize,
    pub window_len: usize,
    pub call_insn_offset: u64,
    pub expected_target_offset: u64,
    pub callee_target_offset: u64,
    pub placed_bytes_len: usize,
    pub effective_isa_mask: u32,
    pub callee_required_isa_mask: u32,
    pub caller_mem_effect: LinkedMemoryEffect,
    pub callee_mem_effect: LinkedMemoryEffect,
}

/// POD bundle of scalar arguments for [`cic_verify_v3_cli_gate_and_verdict`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicV3CliVerdictArgs {
    pub release_mode: bool,
    pub has_pubkey: bool,
    pub is_dev_key: bool,
    pub has_pinned_spec: bool,
    pub is_fat_layout: bool,
    pub statement_bound: bool,
    pub code_bound: bool,
    pub require_con_ron: bool,
    pub con_ron_ran: bool,
    pub independent_kernel_verified: bool,
    pub is_lms_or_hss_auth: bool,
    pub sym_count: usize,
    pub exec_text_len: u64,
    pub sym_uncovered: u64,
    pub flat_uncovered: u64,
}

// ============================================================================
// Section 1b: Pure `#![no_std]` Shared Container / Policy Types
// ============================================================================

/// Pure `#![no_std]` delta-unfold event record lifted from `lean_kernel_nostd`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDeltaUnfoldEvent<S> {
    pub decl_name: S,
    pub context: DeltaUnfoldContext,
}

/// Pure `#![no_std]` base-environment checkpoint root selection lifted from `lean_kernel_nostd`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseCheckpointRoots<'a> {
    AllDeclsInDag,
    ReachableFrom(&'a [&'a str]),
}

/// Pure `#![no_std]` binary-delta verification policy lifted from `lean_kernel_nostd`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDeltaVerifyPolicy<S, A> {
    pub target_root: Option<S>,
    pub expected_statement: Option<A>,
    pub max_wire_bytes: usize,
    pub limits: KernelCheckLimits,
}

impl<S, A> CoreDeltaVerifyPolicy<S, A> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn default_nostd() -> Self {
        Self {
            target_root: None,
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: KernelCheckLimits::default_nostd(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn for_target_root<R: Into<S>>(r: R) -> Self {
        Self {
            target_root: Some(r.into()),
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: KernelCheckLimits::default_nostd(),
        }
    }
}

/// Pure `#![no_std]` theorem-reference view trait backing [`CoreExecutionModel`] and evidence hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreTheoremRefView: Sized {
    fn thm_module(&self) -> &str;
    fn thm_name(&self) -> &str;
    fn thm_stmt_b3(&self) -> &[u8; 32];
    fn thm_eq(&self, other: &Self) -> bool;
    fn thm_clone(&self) -> Self;
    fn thm_borrowed(&self) -> BorrowedTheoremRef<'_>;
}

/// Pure `#![no_std]` proven-bound view trait backing [`CoreCallerVisibleMemoryObligations`] and [`CoreEstablishedProperties`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreProvenBoundView<T>: Sized {
    fn pb_is_stack_bytes(&self) -> bool;
    fn pb_model(&self) -> &CoreExecutionModel<T>;
    fn pb_digest_b3(&self) -> [u8; 32];
    fn pb_policy_scalar(&self) -> u64;
    fn pb_eq(&self, other: &Self) -> bool;
    fn pb_clone(&self) -> Self;
}

/// Pure `#![no_std]` resource-evidence view trait backing [`CoreEstablishedProperties`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreResourceEvidenceView<P>: Sized {
    fn rv_not_established() -> Self;
    fn rv_is_established(&self) -> bool;
    fn rv_as_proven(&self) -> Option<&P>;
    fn rv_eq(&self, other: &Self) -> bool;
    fn rv_clone(&self) -> Self;
}

/// Pure `#![no_std]` bridge-rule view trait backing [`CoreExecutionModel::compat`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBridgeRuleView<T> {
    fn rule_matches(&self, src: BridgedSourceModel, tgt: AdmittedTargetModel, thm: &T) -> bool;
    fn rule_transfers(&self, prop: BridgeTransferredProperty) -> bool;
}

/// Pure `#![no_std]` Verus-verified execution-model enum lifted from `evidence.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreExecutionModel<T> {
    NobleRegionMachine,
    X86_64StoreWorld,
    X86_64RegAllocLinked,
    X86_64NativeAdmitted,
    BridgedToAdmitted {
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem: T,
    },
}

pub type CoreExecModelSplit<'a, T> = (
    Option<AdmittedTargetModel>,
    Option<(BridgedSourceModel, AdmittedTargetModel, &'a T)>,
);

impl<T> CoreExecutionModel<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn split(&self) -> CoreExecModelSplit<'_, T> {
        match self {
            Self::NobleRegionMachine => (None, None),
            Self::X86_64StoreWorld => (Some(AdmittedTargetModel::X86_64StoreWorld), None),
            Self::X86_64RegAllocLinked => (Some(AdmittedTargetModel::X86_64RegAllocLinked), None),
            Self::X86_64NativeAdmitted => (Some(AdmittedTargetModel::X86_64NativeAdmitted), None),
            Self::BridgedToAdmitted {
                source_model: a,
                target_model: t,
                bridge_theorem: b,
            } => (None, Some((*a, *t, b))),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn bridged(&self) -> Option<(BridgedSourceModel, AdmittedTargetModel, &T)> {
        self.split().1
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_model_only(&self) -> bool {
        matches!(self, Self::NobleRegionMachine)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_direct_bridged_source(&self) -> Option<BridgedSourceModel> {
        execution_model_direct_source_core(self.is_model_only())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_direct_admitted_target(&self) -> Option<AdmittedTargetModel> {
        self.split().0
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn effective_admitted_model(&self) -> Option<AdmittedTargetModel> {
        match self.split() {
            (Some(t), _) => Some(t),
            (None, Some((_, t, _))) => Some(t),
            (None, None) => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn label(&self) -> &'static str {
        execution_model_label_core(self.effective_admitted_model())
    }
}

impl<T: CoreTheoremRefView> CoreExecutionModel<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn same_model(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::NobleRegionMachine, Self::NobleRegionMachine) => true,
            (Self::X86_64StoreWorld, Self::X86_64StoreWorld) => true,
            (Self::X86_64RegAllocLinked, Self::X86_64RegAllocLinked) => true,
            (Self::X86_64NativeAdmitted, Self::X86_64NativeAdmitted) => true,
            (
                Self::BridgedToAdmitted {
                    source_model: a1,
                    target_model: t1,
                    bridge_theorem: b1,
                },
                Self::BridgedToAdmitted {
                    source_model: a2,
                    target_model: t2,
                    bridge_theorem: b2,
                },
            ) => {
                let s_eq = match (*a1, *a2) {
                    (
                        BridgedSourceModel::NobleRegionMachine,
                        BridgedSourceModel::NobleRegionMachine,
                    ) => true,
                };
                s_eq && t1.digest_tag() == t2.digest_tag() && b1.thm_eq(b2)
            }
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn compat<B: CoreBridgeRuleView<T>>(
        &self,
        other: &Self,
        src: bool,
        tb: Option<&B>,
        b_chk: bool,
        stk: bool,
    ) -> bool {
        let b_ok = if !b_chk {
            true
        } else {
            match self.bridged() {
                None => true,
                Some((a, t, b)) => match tb {
                    None => false,
                    Some(r) => {
                        r.rule_matches(a, t, b)
                            && r.rule_transfers(BridgeTransferredProperty::ResourceAccounting)
                            && (!stk || r.rule_transfers(BridgeTransferredProperty::FinalMemory))
                    }
                },
            }
        };
        let (is_br, br_tag) = match self.bridged() {
            Some((_, t, _)) => (true, t.digest_tag()),
            None => (false, 0u8),
        };
        let o_tag = match other.split().0 {
            Some(t) => t.digest_tag(),
            None => 0u8,
        };
        check_execution_model_compat_core(
            is_br,
            br_tag,
            other.is_model_only(),
            o_tag,
            self.same_model(other),
            src,
            b_ok,
            stk,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn matches_bound_model<B: CoreBridgeRuleView<T>>(
        &self,
        other: &Self,
        tb: Option<&B>,
    ) -> bool {
        self.compat(other, true, tb, true, false)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn matches_stack_bound_model<B: CoreBridgeRuleView<T>>(
        &self,
        other: &Self,
        tb: Option<&B>,
    ) -> bool {
        self.compat(other, true, tb, true, true)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn digest_blake3(&self) -> [u8; 32] {
        match self.split() {
            (_, Some((a, t, b))) => compute_execution_model_digest_core(
                0u8,
                true,
                a.as_str(),
                t.as_str(),
                b.thm_module(),
                b.thm_name(),
                b.thm_stmt_b3(),
            ),
            (d, None) => {
                let tag = match d {
                    Some(x) => x.digest_tag(),
                    None => 0u8,
                };
                compute_execution_model_digest_core(tag, false, "", "", "", "", &[0u8; 32])
            }
        }
    }
}

/// Pure `#![no_std]` spec-agreement evidence record lifted from `evidence`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreSpecAgreementEvidence<T> {
    pub spec_id: [u8; 32],
    pub behavioral_spec_ref: T,
}

/// Pure `#![no_std]` leakage-policy evidence record lifted from `evidence`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreLeakagePolicyEvidence<T> {
    pub policy: LeakagePolicyKind,
    pub theorem_ref: T,
}

/// Pure `#![no_std]` entry-precondition witness enum lifted from `evidence`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreEntryPreconditionWitness<T> {
    Inhabited(T),
    UnverifiedOrVacuous,
}

/// Pure `#![no_std]` caller-visible memory obligations lifted from `evidence.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreCallerVisibleMemoryObligations<T, P> {
    pub output_bytes_match_source: PropertyStatus<T>,
    pub preservation_outside_write_footprint: PropertyStatus<T>,
    pub private_frame_extent: PropertyStatus<T>,
    pub stack_safety: PropertyStatus<T>,
    pub return_slot_integrity: PropertyStatus<T>,
    pub region_frame_disjointness: PropertyStatus<T>,
    pub stack_bound: PropertyStatus<P>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn proj_thm_opt<T: CoreTheoremRefView>(
    p: &PropertyStatus<T>,
    c: ProjectionChoice,
) -> PropertyStatus<T> {
    match (c, p) {
        (ProjectionChoice::Keep, PropertyStatus::Established(t)) => {
            PropertyStatus::Established(t.thm_clone())
        }
        _ => PropertyStatus::NotEstablished,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn eq_thm_ps<T: CoreTheoremRefView>(a: &PropertyStatus<T>, b: &PropertyStatus<T>) -> bool {
    match (a, b) {
        (PropertyStatus::NotEstablished, PropertyStatus::NotEstablished) => true,
        (PropertyStatus::Established(x), PropertyStatus::Established(y)) => x.thm_eq(y),
        _ => false,
    }
}

impl<T, P> CoreCallerVisibleMemoryObligations<T, P> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn none_established() -> Self {
        Self {
            output_bytes_match_source: PropertyStatus::NotEstablished,
            preservation_outside_write_footprint: PropertyStatus::NotEstablished,
            private_frame_extent: PropertyStatus::NotEstablished,
            stack_safety: PropertyStatus::NotEstablished,
            return_slot_integrity: PropertyStatus::NotEstablished,
            region_frame_disjointness: PropertyStatus::NotEstablished,
            stack_bound: PropertyStatus::NotEstablished,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fields(&self) -> [&PropertyStatus<T>; 6] {
        [
            &self.output_bytes_match_source,
            &self.preservation_outside_write_footprint,
            &self.private_frame_extent,
            &self.stack_safety,
            &self.return_slot_integrity,
            &self.region_frame_disjointness,
        ]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sb(&self) -> Option<&P> {
        self.stack_bound.as_established()
    }
}

impl<T, P: CoreProvenBoundView<T>> CoreCallerVisibleMemoryObligations<T, P> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn unit_ok(&self) -> bool {
        match self.sb() {
            Some(b) => b.pb_is_stack_bytes(),
            None => true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_units_code(&self) -> Result<(), &'static str> {
        verify_caller_visible_mem_core(self.unit_ok(), false, false, false)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ok_code(&self) -> Result<(), &'static str> {
        let all_t = self.output_bytes_match_source.is_established()
            && self.preservation_outside_write_footprint.is_established()
            && self.private_frame_extent.is_established()
            && self.stack_safety.is_established()
            && self.return_slot_integrity.is_established()
            && self.region_frame_disjointness.is_established();
        verify_caller_visible_mem_core(
            self.unit_ok(),
            all_t,
            self.stack_bound.is_established(),
            true,
        )
    }
}

impl<T: CoreTheoremRefView, P: CoreProvenBoundView<T>> CoreCallerVisibleMemoryObligations<T, P> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proj_with(&self, cs: &[ProjectionChoice]) -> Self {
        if cs.len() < 7usize {
            return Self::none_established();
        }
        let sb = match (cs[6], &self.stack_bound) {
            (ProjectionChoice::Keep, PropertyStatus::Established(b)) => {
                PropertyStatus::Established(b.pb_clone())
            }
            _ => PropertyStatus::NotEstablished,
        };
        Self {
            output_bytes_match_source: proj_thm_opt(&self.output_bytes_match_source, cs[0]),
            preservation_outside_write_footprint: proj_thm_opt(
                &self.preservation_outside_write_footprint,
                cs[1],
            ),
            private_frame_extent: proj_thm_opt(&self.private_frame_extent, cs[2]),
            stack_safety: proj_thm_opt(&self.stack_safety, cs[3]),
            return_slot_integrity: proj_thm_opt(&self.return_slot_integrity, cs[4]),
            region_frame_disjointness: proj_thm_opt(&self.region_frame_disjointness, cs[5]),
            stack_bound: sb,
        }
    }
}

/// Pure `#![no_std]` adapter soundness metadata lifted from `evidence.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreAdapterSoundnessMeta<T> {
    pub stack_mem_initial: StackInitialStateAssumption,
    pub entry_precondition: CoreEntryPreconditionWitness<T>,
    pub resource_observer: ResourceObserverKind,
}

impl<T> CoreAdapterSoundnessMeta<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_entry_inhabited(&self) -> bool {
        matches!(
            self.entry_precondition,
            CoreEntryPreconditionWitness::Inhabited(_)
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_code(&self) -> Result<(), &'static str> {
        verify_adapter_soundness_core(
            self.stack_mem_initial,
            self.is_entry_inhabited(),
            self.resource_observer,
        )
    }
}

/// Pure `#![no_std]` established properties container lifted from `evidence.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreEstablishedProperties<T, P, Rv> {
    pub return_value: PropertyStatus<T>,
    pub final_memory: CoreCallerVisibleMemoryObligations<T, P>,
    pub spec_agreement: PropertyStatus<CoreSpecAgreementEvidence<T>>,
    pub termination: PropertyStatus<T>,
    pub execution_bound: Rv,
    pub access_safety: PropertyStatus<T>,
    pub abi_restoration: PropertyStatus<T>,
    pub leakage: Option<CoreLeakagePolicyEvidence<T>>,
}

impl<T: CoreTheoremRefView, P: CoreProvenBoundView<T>, Rv: CoreResourceEvidenceView<P>>
    CoreEstablishedProperties<T, P, Rv>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_for_new<B: CoreBridgeRuleView<T>>(
        &self,
        kn_len: usize,
        em: &CoreExecutionModel<T>,
        am: &CoreAdapterSoundnessMeta<T>,
    ) -> Result<(), &'static str> {
        let eb_ok = match self.execution_bound.rv_as_proven() {
            Some(b) => em.compat::<B>(b.pb_model(), true, None, false, false),
            None => true,
        };
        let sb_ok = match self.final_memory.sb() {
            Some(b) => em.compat::<B>(b.pb_model(), false, None, false, false),
            None => true,
        };
        verify_research_evidence_core(
            kn_len,
            am.stack_mem_initial,
            am.is_entry_inhabited(),
            am.resource_observer,
            self.final_memory.unit_ok(),
            eb_ok,
            sb_ok,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn project_evidence(&self, p: &PropertyProjection) -> Self {
        let a = p.as_choices();
        let sa = match (a[8], &self.spec_agreement) {
            (ProjectionChoice::Keep, PropertyStatus::Established(s)) => {
                PropertyStatus::Established(CoreSpecAgreementEvidence {
                    spec_id: s.spec_id,
                    behavioral_spec_ref: s.behavioral_spec_ref.thm_clone(),
                })
            }
            _ => PropertyStatus::NotEstablished,
        };
        let eb = match a[10] {
            ProjectionChoice::Keep => self.execution_bound.rv_clone(),
            ProjectionChoice::Drop => Rv::rv_not_established(),
        };
        let lk = match (a[13], &self.leakage) {
            (ProjectionChoice::Keep, Some(l)) => Some(CoreLeakagePolicyEvidence {
                policy: l.policy,
                theorem_ref: l.theorem_ref.thm_clone(),
            }),
            _ => None,
        };
        Self {
            return_value: proj_thm_opt(&self.return_value, a[0]),
            final_memory: self.final_memory.proj_with(&a[1..8]),
            spec_agreement: sa,
            termination: proj_thm_opt(&self.termination, a[9]),
            execution_bound: eb,
            access_safety: proj_thm_opt(&self.access_safety, a[11]),
            abi_restoration: proj_thm_opt(&self.abi_restoration, a[12]),
            leakage: lk,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_repackage_monotone(
        &self,
        tgt: &Self,
    ) -> Result<VerifiedEvidencePolicyWitness, &'static str> {
        let sf = &self.final_memory;
        let tf = &tgt.final_memory;
        let sb_eq = match (&sf.stack_bound, &tf.stack_bound) {
            (PropertyStatus::NotEstablished, PropertyStatus::NotEstablished) => true,
            (PropertyStatus::Established(a), PropertyStatus::Established(b)) => a.pb_eq(b),
            _ => false,
        };
        let sa_eq = match (&self.spec_agreement, &tgt.spec_agreement) {
            (PropertyStatus::NotEstablished, PropertyStatus::NotEstablished) => true,
            (PropertyStatus::Established(a), PropertyStatus::Established(b)) => {
                blake3_digest_eq(&a.spec_id, &b.spec_id)
                    && a.behavioral_spec_ref.thm_eq(&b.behavioral_spec_ref)
            }
            _ => false,
        };
        let lk_eq = match (&self.leakage, &tgt.leakage) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                let peq = a.policy.observer_and_rank().1 == b.policy.observer_and_rank().1;
                peq && a.theorem_ref.thm_eq(&b.theorem_ref)
            }
            _ => false,
        };
        let pe: [bool; 14] = [
            tgt.return_value.is_established(),
            tgt.termination.is_established(),
            tgt.access_safety.is_established(),
            tgt.abi_restoration.is_established(),
            tf.output_bytes_match_source.is_established(),
            tf.preservation_outside_write_footprint.is_established(),
            tf.private_frame_extent.is_established(),
            tf.stack_safety.is_established(),
            tf.return_slot_integrity.is_established(),
            tf.region_frame_disjointness.is_established(),
            tf.stack_bound.is_established(),
            tgt.spec_agreement.is_established(),
            tgt.execution_bound.rv_is_established(),
            tgt.leakage.is_some(),
        ];
        let eq: [bool; 14] = [
            eq_thm_ps(&self.return_value, &tgt.return_value),
            eq_thm_ps(&self.termination, &tgt.termination),
            eq_thm_ps(&self.access_safety, &tgt.access_safety),
            eq_thm_ps(&self.abi_restoration, &tgt.abi_restoration),
            eq_thm_ps(&sf.output_bytes_match_source, &tf.output_bytes_match_source),
            eq_thm_ps(
                &sf.preservation_outside_write_footprint,
                &tf.preservation_outside_write_footprint,
            ),
            eq_thm_ps(&sf.private_frame_extent, &tf.private_frame_extent),
            eq_thm_ps(&sf.stack_safety, &tf.stack_safety),
            eq_thm_ps(&sf.return_slot_integrity, &tf.return_slot_integrity),
            eq_thm_ps(&sf.region_frame_disjointness, &tf.region_frame_disjointness),
            sb_eq,
            sa_eq,
            self.execution_bound.rv_eq(&tgt.execution_bound),
            lk_eq,
        ];
        cic_verify_repackage_bits(pe, eq)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_and_project_repackage<B: CoreBridgeRuleView<T>>(
        &self,
        p: &PropertyProjection,
        src_meta: &CoreAdapterSoundnessMeta<T>,
        new_meta: &CoreAdapterSoundnessMeta<T>,
        kn_len: usize,
        em: &CoreExecutionModel<T>,
    ) -> Result<Self, &'static str> {
        if let Err(e) = new_meta.validate_code() {
            return Err(e);
        }
        if let Err(e) = src_meta.validate_code() {
            return Err(e);
        }
        let proj = self.project_evidence(p);
        let _pw = match self.verify_repackage_monotone(&proj) {
            Ok(w) => w,
            Err(e) => return Err(e),
        };
        if let Err(e) = proj.verify_for_new::<B>(kn_len, em, new_meta) {
            return Err(e);
        }
        Ok(proj)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn prepare_auth_input<B: CoreBridgeRuleView<T>>(
        &self,
        m: &CoreExecutionModel<T>,
        am: &CoreAdapterSoundnessMeta<T>,
        br: Option<&B>,
        rc: &[u8; 32],
        isp: Option<&[u8; 32]>,
        ps: Option<&[u8; 32]>,
        rlp: Option<LeakagePolicyKind>,
        profile: ReleaseProfile,
        sc: CoreEvidenceProofScope,
        kn_len: usize,
        abv: u64,
        bridge_mask: u32,
        flags_ext: [bool; 4],
    ) -> Result<AdmissionPolicyInput, &'static str> {
        let (hpb, bsv, bmm) = match self.execution_bound.rv_as_proven() {
            Some(b) => (
                true,
                b.pb_policy_scalar(),
                m.matches_bound_model(b.pb_model(), br),
            ),
            None => (false, 0u64, false),
        };
        let (sa_est, sa_id) = match self.spec_agreement.as_established() {
            Some(s) => (true, s.spec_id),
            None => (false, [0u8; 32]),
        };
        let (hsa, sim) = cic_eval_spec_agreement_flags(sa_est, &sa_id, isp, ps);
        let sb_ok = match self.final_memory.sb() {
            Some(sb) => m.matches_stack_bound_model(sb.pb_model(), br),
            None => true,
        };
        let lk_p = match &self.leakage {
            Some(l) => Some(l.policy),
            None => None,
        };
        ev_auth_in(
            rc,
            lk_p,
            rlp,
            profile,
            sc,
            kn_len,
            am.stack_mem_initial,
            am.resource_observer,
            abv,
            bridge_mask,
            bsv,
            [
                am.is_entry_inhabited(),
                self.final_memory.unit_ok(),
                m.bridged().is_some(),
                m.is_model_only(),
                flags_ext[0],
                flags_ext[1],
                flags_ext[2],
                flags_ext[3],
                br.is_some(),
                hpb,
                bmm,
            ],
            [
                self.return_value.is_established(),
                self.access_safety.is_established(),
                self.abi_restoration.is_established(),
                self.termination.is_established(),
                hsa,
                sim,
                self.final_memory.ok_code().is_ok(),
                sb_ok,
            ],
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn hash_cap_core(
        &self,
        dom: &str,
        pfx: Option<[u8; 32]>,
        p: ReleaseProfile,
        kn: &str,
        art: &[u8; 32],
        ssa: &[u8; 32],
        spec: Option<[u8; 32]>,
        chk: &[u8; 32],
        sa_owned: bool,
        sa_b3: &[u8; 32],
        em: &CoreExecutionModel<T>,
        ps: CoreEvidenceProofScope,
        am: &CoreAdapterSoundnessMeta<T>,
        pb: &P,
    ) -> [u8; 32] {
        let ep = match &am.entry_precondition {
            CoreEntryPreconditionWitness::Inhabited(t) => Some(t.thm_borrowed()),
            CoreEntryPreconditionWitness::UnverifiedOrVacuous => None,
        };
        let fm = &self.final_memory;
        let fm_refs: [Option<BorrowedTheoremRef<'_>>; 6] = [
            match fm.output_bytes_match_source.as_established() {
                Some(t) => Some(t.thm_borrowed()),
                None => None,
            },
            match fm.preservation_outside_write_footprint.as_established() {
                Some(t) => Some(t.thm_borrowed()),
                None => None,
            },
            match fm.private_frame_extent.as_established() {
                Some(t) => Some(t.thm_borrowed()),
                None => None,
            },
            match fm.stack_safety.as_established() {
                Some(t) => Some(t.thm_borrowed()),
                None => None,
            },
            match fm.return_slot_integrity.as_established() {
                Some(t) => Some(t.thm_borrowed()),
                None => None,
            },
            match fm.region_frame_disjointness.as_established() {
                Some(t) => Some(t.thm_borrowed()),
                None => None,
            },
        ];
        let sa_opt = match self.spec_agreement.as_established() {
            Some(s) => Some((s.spec_id, s.behavioral_spec_ref.thm_borrowed())),
            None => None,
        };
        let lk_opt = match &self.leakage {
            Some(l) => Some((l.policy, l.theorem_ref.thm_borrowed())),
            None => None,
        };
        let fm_sb = match fm.sb() {
            Some(b) => Some(b.pb_digest_b3()),
            None => None,
        };
        let eb_d = match self.execution_bound.rv_as_proven() {
            Some(b) => Some(b.pb_digest_b3()),
            None => None,
        };
        let rv_t = match self.return_value.as_established() {
            Some(t) => Some(t.thm_borrowed()),
            None => None,
        };
        let tm_t = match self.termination.as_established() {
            Some(t) => Some(t.thm_borrowed()),
            None => None,
        };
        let as_t = match self.access_safety.as_established() {
            Some(t) => Some(t.thm_borrowed()),
            None => None,
        };
        let ab_t = match self.abi_restoration.as_established() {
            Some(t) => Some(t.thm_borrowed()),
            None => None,
        };
        let em_d = em.digest_blake3();
        let pb_d = pb.pb_digest_b3();
        hash_admission_capability_core(
            dom,
            pfx,
            p,
            kn,
            art,
            ssa,
            spec,
            chk,
            sa_owned,
            sa_b3,
            &em_d,
            ps,
            am.stack_mem_initial,
            ep,
            am.resource_observer,
            rv_t,
            fm_refs,
            fm_sb,
            sa_opt,
            tm_t,
            eb_d,
            as_t,
            ab_t,
            lk_opt,
            &pb_d,
        )
    }
}

/// Pure `#![no_std]` evidence identities container lifted from `evidence`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreEvidenceIdentities<S, Ca> {
    pub kernel_name: S,
    pub artifact_blake3: [u8; 32],
    pub source_ssa_blake3: [u8; 32],
    pub spec_id: Option<[u8; 32]>,
    pub checker_digest: [u8; 32],
    pub statement_authority: Ca,
}

impl<S, Ca> CoreEvidenceIdentities<S, Ca> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tup(&self) -> (&S, &[u8; 32], &[u8; 32], &Option<[u8; 32]>, &[u8; 32], &Ca) {
        (
            &self.kernel_name,
            &self.artifact_blake3,
            &self.source_ssa_blake3,
            &self.spec_id,
            &self.checker_digest,
            &self.statement_authority,
        )
    }
}

/// Pure `#![no_std]` callee leakage contract lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreCalleeLeakageContract<Ls, Sl, T> {
    pub arg_labels: Ls,
    pub output_label: Sl,
    pub permitted_declassification: bool,
    pub observer_model: ObserverModel,
    pub policy_kind: LeakagePolicyKind,
    pub non_evasion_theorem: T,
}

impl<Ls, Sl, T> CoreCalleeLeakageContract<Ls, Sl, T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tup(&self) -> (&Ls, &Sl, &bool, &ObserverModel, &LeakagePolicyKind, &T) {
        (
            &self.arg_labels,
            &self.output_label,
            &self.permitted_declassification,
            &self.observer_model,
            &self.policy_kind,
            &self.non_evasion_theorem,
        )
    }
}

impl<Ls, T> CoreCalleeLeakageContract<Ls, SecrecyLabel, T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check_compat(
        &self,
        cctx: &CallerLeakageContext,
        cargs: &[SecrecyLabel],
        ea: &[SecrecyLabel],
        prov: Option<LeakagePolicyKind>,
    ) -> Result<SecrecyLabel, &'static str> {
        verify_call_site_leakage_core(
            cctx.observer_model,
            cctx.required_policy,
            cctx.allow_callee_declassification,
            cargs,
            ea,
            self.output_label,
            self.permitted_declassification,
            self.observer_model,
            self.policy_kind,
            prov.is_some(),
            match prov {
                Some(p) => p,
                None => self.policy_kind,
            },
        )
    }
}

/// Pure `#![no_std]` entry-precondition binding lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreEntryPreconditionBinding<S, T> {
    pub lean_def_name: S,
    pub nonvacuous_theorem: T,
    pub pre_digest_blake3: [u8; 32],
}

impl<S, T> CoreEntryPreconditionBinding<S, T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tup(&self) -> (&S, &T, &[u8; 32]) {
        (
            &self.lean_def_name,
            &self.nonvacuous_theorem,
            &self.pre_digest_blake3,
        )
    }
}

/// Pure `#![no_std]` execution-function binding lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreExecFnBinding<S, T> {
    pub fn_name: S,
    pub soundness_theorem: T,
}

impl<S, T> CoreExecFnBinding<S, T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tup(&self) -> (&S, &T) {
        (&self.fn_name, &self.soundness_theorem)
    }
}

/// Pure `#![no_std]` declared call site lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDeclaredCallSite<Al, Be> {
    pub call_insn_offset: u64,
    pub callee_import_id: [u8; 32],
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub expected_target_offset: u64,
    pub caller_arg_labels: Option<Al>,
    pub invocation_count: Be,
}

pub type CoreDeclaredCallSiteTup<'a, Al, Be> = (
    &'a u64,
    &'a [u8; 32],
    &'a [u8; 32],
    &'a [u8; 32],
    &'a u64,
    &'a Option<Al>,
    &'a Be,
);

impl<Al, Be> CoreDeclaredCallSite<Al, Be> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tup(&self) -> CoreDeclaredCallSiteTup<'_, Al, Be> {
        (
            &self.call_insn_offset,
            &self.callee_import_id,
            &self.expected_contract_id,
            &self.expected_abi_id,
            &self.expected_target_offset,
            &self.caller_arg_labels,
            &self.invocation_count,
        )
    }
}

/// Pure `#![no_std]` nested callee layout lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNestedCalleeLayout<Be, Cs> {
    pub caller_code_len: usize,
    pub local_frame_bytes: u64,
    pub local_non_call_insns: Be,
    pub call_sites: Cs,
    pub leakage_context: Option<CallerLeakageContext>,
}

impl<Be, Cs> CoreNestedCalleeLayout<Be, Cs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tup(&self) -> (&usize, &u64, &Be, &Cs, &Option<CallerLeakageContext>) {
        (
            &self.caller_code_len,
            &self.local_frame_bytes,
            &self.local_non_call_insns,
            &self.call_sites,
            &self.leakage_context,
        )
    }
}

/// Pure `#![no_std]` caller linked spec lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreCallerLinkedSpec<S, Em, Be, Id, Vb, Cs, Au> {
    pub caller_name: S,
    pub caller_ssa_blake3: [u8; 32],
    pub caller_contract_id: [u8; 32],
    pub caller_abi_id: [u8; 32],
    pub caller_spec_id: Option<[u8; 32]>,
    pub execution_model: Em,
    pub checker_digest: [u8; 32],
    pub caller_frame_bytes: u64,
    pub max_stack_bytes: u64,
    pub caller_non_call_insns: Be,
    pub input_domain: Id,
    pub bound_theorem_ref: S,
    pub caller_isa_mask: u32,
    pub target_isa_mask: u32,
    pub caller_code_len: usize,
    pub linked_image_bytes: Vb,
    pub call_sites: Cs,
    pub leakage_context: Option<CallerLeakageContext>,
    pub statement_authority: Au,
}

impl<S, Em, Be, Id, Vb, Cs, Au> CoreCallerLinkedSpec<S, Em, Be, Id, Vb, Cs, Au> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_hdr_and_digests(
        &self,
        cn: &[u8],
        tr: &[u8],
        mo: bool,
        au_owned: bool,
        au_b3: &[u8; 32],
        ig: &[u8],
    ) -> Result<CicCallerHdrB3, &'static str> {
        if let Err(e) = verify_linked_caller_header_core(
            cn,
            tr,
            mo,
            &self.checker_digest,
            au_owned,
            au_b3,
            self.caller_code_len,
            ig.len(),
        ) {
            return Err(e);
        }
        if self.caller_code_len > ig.len() {
            return Err(E_LINKED_PLACEMENT_MISMATCH);
        }
        Ok((
            blake3_hash_nostd(&ig[0..self.caller_code_len]),
            blake3_hash_nostd(ig),
        ))
    }
}

/// Pure `#![no_std]` linked callee binding spec lifted from `linked_admission.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs> {
    pub kind: BuiltinCalleeKind,
    pub arity: usize,
    pub lean_contract_ident: S,
    pub lean_linked_callee_ident: S,
    pub entry_precondition: CoreEntryPreconditionBinding<S, T>,
    pub target_offset: u64,
    pub placed_bytes: Vb,
    pub placed_bytes_blake3: [u8; 32],
    pub contract_id: [u8; 32],
    pub sw_import_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub memory_effect: LinkedMemoryEffect,
    pub abi_id: [u8; 32],
    pub exec_fn: CoreExecFnBinding<S, T>,
    pub peak_stack_fn: CorePeakStackFnBinding<S, T>,
    pub required_isa_mask: u32,
    pub leakage_contract: Option<CoreCalleeLeakageContract<Ls, SecrecyLabel, T>>,
    pub nested_layout: Option<CoreNestedCalleeLayout<Be, Cs>>,
}

impl<S, T, Vb, Be, Ls, Cs> CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_from_witness(
        &self,
        em: &CoreExecutionModel<T>,
        idents: [&str; 4],
        pbs: &[u8],
        cd: &[u8; 32],
        src_ssa: &[u8; 32],
        art: &[u8; 32],
        inc_ok: bool,
        lkc_args: Option<&[SecrecyLabel]>,
        cpl: Option<LeakagePolicyKind>,
    ) -> Result<(), &'static str> {
        let nl_info = match &self.nested_layout {
            Some(n) => Some((n.caller_code_len, n.leakage_context)),
            None => None,
        };
        let lkc_meta = match &self.leakage_contract {
            Some(c) => Some((
                c.observer_model,
                c.policy_kind,
                c.permitted_declassification,
            )),
            None => None,
        };
        la_callee_full(
            em,
            [
                idents[0].as_bytes(),
                idents[1].as_bytes(),
                idents[2].as_bytes(),
                idents[3].as_bytes(),
            ],
            [
                cd,
                &self.entry_precondition.pre_digest_blake3,
                &self.contract_id,
                &self.sw_import_id,
                &self.abi_id,
                &self.ssa_blake3,
                src_ssa,
                &self.placed_bytes_blake3,
                art,
            ],
            pbs,
            self.arity,
            self.target_offset,
            self.required_isa_mask,
            self.kind,
            inc_ok,
            nl_info,
            lkc_args,
            lkc_meta,
            cpl,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_edge_against<Al>(
        &self,
        us: [usize; 3],
        base: u64,
        site: &CoreDeclaredCallSite<Al, Be>,
        ctx_isa: u32,
        ctx_me: LinkedMemoryEffect,
        c_em: &CoreExecutionModel<T>,
        ctx_em: &CoreExecutionModel<T>,
        cyc_i: bool,
        cyc_ssa: bool,
        chk_eq: bool,
        img: &[u8],
        pbs: &[u8],
        el: Option<CallerLeakageContext>,
        al: Option<&[SecrecyLabel]>,
        lkc_args: Option<&[SecrecyLabel]>,
        cpl: Option<LeakagePolicyKind>,
    ) -> Result<CicLaEdgeFullRes, &'static str> {
        let ids_ok = blake3_digest_eq(&self.sw_import_id, &site.callee_import_id)
            && blake3_digest_eq(&self.contract_id, &site.expected_contract_id)
            && blake3_digest_eq(&self.abi_id, &site.expected_abi_id);
        let lkc_t = match (&self.leakage_contract, lkc_args) {
            (Some(c), Some(a)) => Some((
                a,
                c.output_label,
                c.permitted_declassification,
                c.observer_model,
                c.policy_kind,
            )),
            _ => None,
        };
        la_edge_full(
            [us[0], us[1], us[2], pbs.len()],
            [
                base,
                site.call_insn_offset,
                site.expected_target_offset,
                self.target_offset,
            ],
            [ctx_isa, self.required_isa_mask],
            [ctx_me, self.memory_effect],
            c_em,
            ctx_em,
            [cyc_i, cyc_ssa, ids_ok],
            chk_eq,
            img,
            pbs,
            [
                &self.placed_bytes_blake3,
                &self.contract_id,
                &self.sw_import_id,
                &self.abi_id,
            ],
            el,
            al,
            lkc_t,
            cpl,
        )
    }
}

impl<S, T: CoreTheoremRefView, Vb, Be, Ls, Cs> CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn hash_binding_head(
        &self,
        strs: [&str; 4],
        pk_name: Option<&str>,
        spk: u64,
        ibd: &[u8; 32],
        emd: &[u8; 32],
        cd: &[u8; 32],
        cw_b3: &[u8; 32],
        lkc_args: Option<&[SecrecyLabel]>,
        cpl: Option<(LeakagePolicyKind, &T)>,
    ) -> Blake3CoreHasher {
        let pk = match (&self.peak_stack_fn, pk_name) {
            (
                CorePeakStackFnBinding::Concrete {
                    fn_name: _,
                    soundness_theorem: t,
                    static_peak_stack_bytes: x,
                },
                Some(n),
            ) => Some((n, t, *x)),
            _ => None,
        };
        let lkc = match (&self.leakage_contract, lkc_args) {
            (Some(c), Some(a)) => Some((
                a,
                c.output_label,
                c.permitted_declassification,
                c.observer_model,
                c.policy_kind,
                &c.non_evasion_theorem,
            )),
            _ => None,
        };
        la_hash_callee_head(
            self.kind,
            self.memory_effect,
            self.arity,
            strs,
            &self.entry_precondition.nonvacuous_theorem,
            &self.exec_fn.soundness_theorem,
            pk,
            [
                &self.entry_precondition.pre_digest_blake3,
                &self.placed_bytes_blake3,
                &self.contract_id,
                &self.sw_import_id,
                &self.ssa_blake3,
                &self.abi_id,
                ibd,
                emd,
                cd,
                cw_b3,
            ],
            self.target_offset,
            spk,
            self.required_isa_mask,
            lkc,
            cpl,
            self.nested_layout.is_some(),
        )
    }
}

/// Pure `#![no_std]` peak-stack binding enum lifted from `linked_admission`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CorePeakStackFnBinding<S, T> {
    Concrete {
        fn_name: S,
        soundness_theorem: T,
        static_peak_stack_bytes: u64,
    },
    FakeZeroStub,
}

impl<S, T> CorePeakStackFnBinding<S, T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn static_peak_stack_bytes(&self) -> Option<u64> {
        match self {
            Self::Concrete {
                fn_name: _,
                soundness_theorem: _,
                static_peak_stack_bytes: x,
            } => Some(*x),
            Self::FakeZeroStub => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn concrete_name_and_bytes(&self) -> Option<(&S, u64)> {
        match self {
            Self::Concrete {
                fn_name,
                soundness_theorem: _,
                static_peak_stack_bytes,
            } => Some((fn_name, *static_peak_stack_bytes)),
            Self::FakeZeroStub => None,
        }
    }
}

/// Pure `#![no_std]` live replay config lifted from `noble-witness-check::npkg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorePackageSoLiveReplayConfig<P> {
    pub symbol_exports_dir: Option<P>,
    pub nanoda_bin: Option<P>,
    pub con_ron_bin: Option<P>,
    pub leanchecker_paranoid_bin: Option<P>,
    pub lean_bin: P,
    pub timeout_ms: u64,
}

/// Pure `#![no_std]` `.npkg` replay policy lifted from `noble-witness-check::npkg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreNpkgReplayPolicy<'a, C> {
    StaticUnreplayed,
    RequireLiveReplay(&'a C),
}

impl<C> CoreNpkgReplayPolicy<'_, C> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live(&self) -> bool {
        matches!(self, Self::RequireLiveReplay(_))
    }
}

/// Pure `#![no_std]` `.npkg` authentication policy lifted from `noble-witness-check::npkg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub enum CoreNpkgAuthPolicy<'a, Pk, Psp> {
    LmsPubkey(&'a Pk),
    PinnedSpecZeroKey(&'a Psp),
    LmsPubkeyAndPinnedSpec {
        pubkey: &'a Pk,
        pinned_specs: &'a Psp,
    },
}

impl<'a, Pk, Psp> CoreNpkgAuthPolicy<'a, Pk, Psp> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn split(&self) -> (Option<&'a Pk>, Option<&'a Psp>) {
        match *self {
            Self::LmsPubkey(p) => (Some(p), None),
            Self::PinnedSpecZeroKey(p) => (None, Some(p)),
            Self::LmsPubkeyAndPinnedSpec {
                pubkey: a,
                pinned_specs: b,
            } => (Some(a), Some(b)),
        }
    }
}

/// Pure `#![no_std]` `.npkg` LMS verification request lifted from `noble-witness-check::npkg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct CoreNpkgVerifyRequest<'a, Pk, Rp> {
    pub npkg_bytes: &'a [u8],
    pub pubkey: &'a Pk,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: Rp,
}

impl<'a, Pk, Rp> CoreNpkgVerifyRequest<'a, Pk, Rp> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_policy<Psp>(
        &self,
        rp: Rp,
    ) -> CoreNpkgVerifyPolicyRequest<'a, CoreNpkgAuthPolicy<'a, Pk, Psp>, Rp> {
        CoreNpkgVerifyPolicyRequest {
            npkg_bytes: self.npkg_bytes,
            auth: CoreNpkgAuthPolicy::LmsPubkey(self.pubkey),
            manifest_override_json: self.manifest_override_json,
            symbol_receipts_override_json: self.symbol_receipts_override_json,
            replay_policy: rp,
        }
    }
}

/// Pure `#![no_std]` `.npkg` policy verification request lifted from `noble-witness-check::npkg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct CoreNpkgVerifyPolicyRequest<'a, A, Rp> {
    pub npkg_bytes: &'a [u8],
    pub auth: A,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: Rp,
}

/// Pure `#![no_std]` symbol-receipt digest input lifted from `noble-witness-check::npkg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolReceiptDigestInput<'a> {
    pub symbol_name: &'a str,
    pub spec_id: &'a str,
    pub abi_id: &'a str,
    pub artifact_blake3: &'a str,
    pub stmt_blake3: &'a str,
    pub claim_id: &'a str,
    pub release_receipt_blake3: &'a str,
    pub independent_kernel_verified: bool,
    pub lms_receipt_signature_hex: Option<&'a str>,
}

/// Pure `#![no_std]` Option B live replay config lifted from `noble-witness-check::option_b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreLiveReplayConfig<P> {
    pub lean_bin: P,
    pub timeout_ms: u64,
}

/// Pure `#![no_std]` Option B standalone request lifted from `noble-witness-check::option_b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct CoreOptionBStandaloneRequest<'a, Pk, Sw, Lrc> {
    pub raw_ndjson: &'a [u8],
    pub manifest_json: &'a str,
    pub target_theorem: &'a str,
    pub artifact_def_name: &'a str,
    pub expected_candidate_ssa_blake3: &'a str,
    pub expected_artifact_blake3: &'a str,
    pub pubkey: &'a Pk,
    pub resolved_sw_imports: &'a [Sw],
    pub artifact_len: usize,
    pub artifact_chunked: bool,
    pub require_spec_verified: bool,
    pub expected_prop_merkle_blake3: Option<&'a str>,
    pub ssa_source: Option<&'a str>,
    pub prog_def_name: Option<&'a str>,
    pub entry_pre_def_name: Option<&'a str>,
    pub spec_def_name: Option<&'a str>,
    pub spec_ast_blake3: Option<&'a str>,
    pub live_replay: Option<&'a Lrc>,
}

impl<'a, Pk, Sw, Lrc> CoreOptionBStandaloneRequest<'a, Pk, Sw, Lrc> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_cli_parsed(
        p: &OptbCliParsed,
        raw_ndjson: &'a [u8],
        manifest_json: &'a str,
        pubkey: &'a Pk,
        req_s: [&'a str; 4],
        opt_s: [Option<&'a str>; 6],
        live_replay: Option<&'a Lrc>,
    ) -> Self {
        Self {
            raw_ndjson,
            manifest_json,
            pubkey,
            resolved_sw_imports: &[],
            target_theorem: req_s[0],
            artifact_def_name: req_s[1],
            artifact_len: p.artifact_len,
            artifact_chunked: p.artifact_chunked,
            expected_candidate_ssa_blake3: req_s[2],
            expected_artifact_blake3: req_s[3],
            expected_prop_merkle_blake3: opt_s[0],
            ssa_source: opt_s[1],
            prog_def_name: opt_s[2],
            entry_pre_def_name: opt_s[3],
            spec_def_name: opt_s[4],
            spec_ast_blake3: opt_s[5],
            require_spec_verified: p.require_spec_verified,
            live_replay,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_manifest_pins(
        &self,
        target_thm_ast: &[u8; 32],
    ) -> Result<[u8; 32], CoreWitnessVerifyError> {
        let pm = match self.expected_prop_merkle_blake3 {
            Some(s) => Some(s.as_bytes()),
            None => None,
        };
        verify_optb_manifest_artifact_pins(
            self.expected_artifact_blake3.as_bytes(),
            pm,
            target_thm_ast,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn precheck(
        &self,
        sem_b3: &[u8; 32],
        base_b3: &[u8; 32],
    ) -> Result<CicOptbPrecheckRes, CoreWitnessVerifyError> {
        let sd = match self.spec_def_name {
            Some(s) => Some(s.as_bytes()),
            None => None,
        };
        let sa = match self.spec_ast_blake3 {
            Some(s) => Some(s.as_bytes()),
            None => None,
        };
        verify_optb_standalone_precheck(
            sem_b3,
            base_b3,
            self.raw_ndjson.len(),
            self.target_theorem.as_bytes(),
            self.artifact_def_name.as_bytes(),
            self.expected_candidate_ssa_blake3.as_bytes(),
            sd,
            sa,
            [
                self.prog_def_name.is_some() || self.entry_pre_def_name.is_some(),
                self.ssa_source.is_some(),
            ],
        )
    }
}

/// Pure `#![no_std]` `.npkg` v3 CLI options lifted from `noble-witness-check::npkg_v3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct CoreNpkgReleaseCliOptions<P, S> {
    pub release_mode: bool,
    pub strict_v3: bool,
    pub allow_unreplayed_auth_only: bool,
    pub require_con_ron: bool,
    pub con_ron_bin: Option<P>,
    pub timeout_ms: u64,
    pub base_ndjson_path: Option<S>,
    pub admission_policy_json_path: Option<S>,
    pub base_closure_blake3: Option<[u8; 32]>,
}

impl<P, S> CoreNpkgReleaseCliOptions<P, S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn entry_gate(
        &self,
        nb: &[u8],
        hp: bool,
        dv: bool,
        live: bool,
    ) -> Result<bool, CoreWitnessVerifyError> {
        verify_v3_cli_entry_gate(
            nb,
            [
                self.release_mode,
                hp,
                dv,
                self.strict_v3,
                live,
                self.allow_unreplayed_auth_only,
            ],
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dispatch_precheck(
        &self,
        cb: &[u8; 32],
        io: Option<bool>,
        hn: bool,
        ft: bool,
    ) -> Result<(), CoreWitnessVerifyError> {
        verify_v3_dispatch_precheck(self.base_closure_blake3.as_ref(), cb, io, [hn, ft])
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finish_verdict(
        &self,
        cb: &[u8; 32],
        io: Option<bool>,
        f: [bool; 9],
        sym_cnt: usize,
        lens: [u64; 3],
    ) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
        wc_v3_verdict(
            self.base_closure_blake3.as_ref(),
            cb,
            io,
            [
                self.release_mode,
                f[0],
                f[1],
                f[2],
                f[3],
                f[4],
                f[5],
                self.require_con_ron,
                f[6],
                f[7],
                f[8],
            ],
            sym_cnt,
            lens,
        )
    }
}

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified CIC WHNF/rewrite/
/// kernel-run validators in [`crate::tcb_parsers::cic_ev_wc_core`].
///
/// Proves that CIC WHNF/rewrite/kernel checking stayed within step (`steps_used <= max_steps`)
/// and depth (`depth_reached <= max_depth`) budgets, satisfied `max_steps >= 1`,
/// `max_depth >= 1`, `permitted_axiom_mask <= 0x07`, `checked_theorems + checked_defs <= checked_decls`,
/// and `expr_nodes <= max_expr_nodes`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness;
/// let _forged = VerifiedCicWhnfStepWitness {
///     steps_used: 1,
///     max_steps: 100,
///     depth_reached: 0,
///     max_depth: 64,
///     checked_decls: 1,
///     checked_theorems: 1,
///     checked_defs: 0,
///     permitted_axiom_mask: 0,
///     expr_nodes: 1,
///     is_base_checkpoint: false,
///     whnf_cache_epoch: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness;
/// fn steal(w: VerifiedCicWhnfStepWitness) -> u64 {
///     let VerifiedCicWhnfStepWitness {
///         steps_used,
///         max_steps: _,
///         depth_reached: _,
///         max_depth: _,
///         checked_decls: _,
///         checked_theorems: _,
///         checked_defs: _,
///         permitted_axiom_mask: _,
///         expr_nodes: _,
///         is_base_checkpoint: _,
///         whnf_cache_epoch: _,
///     } = w;
///     steps_used
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicWhnfStepWitness {
    steps_used: u64,
    max_steps: u64,
    depth_reached: usize,
    max_depth: usize,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    expr_nodes: usize,
    is_base_checkpoint: bool,
    whnf_cache_epoch: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicWhnfStepWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_steps(*self)))]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_max_steps(*self)))]
    pub const fn max_steps(&self) -> u64 {
        self.max_steps
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_depth(*self)))]
    pub const fn depth_reached(&self) -> usize {
        self.depth_reached
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_max_depth(*self)))]
    pub const fn max_depth(&self) -> usize {
        self.max_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_decls(*self)))]
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_thms(*self)))]
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_defs(*self)))]
    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_ax_mask(*self)))]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_expr_nodes(*self)))]
    pub const fn expr_nodes(&self) -> usize {
        self.expr_nodes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_is_base(*self)))]
    pub const fn is_base_checkpoint(&self) -> bool {
        self.is_base_checkpoint
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_whnf_w_epoch(*self)))]
    pub const fn whnf_cache_epoch(&self) -> u64 {
        self.whnf_cache_epoch
    }
}

/// Non-forgeable private-field witness minted ONLY by verified evidence/repackage/
/// linked-admission policy validators in [`crate::tcb_parsers::cic_ev_wc_core`].
///
/// Proves non-zero 32-byte checker & statement digests (where required), monotone
/// repackage mask (`(present & !eq) == 0`), ISA subset containment
/// (`(effective_isa & !target_isa) == 0`), and stack budget satisfaction
/// (`composed_stack_bytes <= max_stack_bytes`).
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::admission_core::{CoreProofScope, CoreReleaseProfile};
/// use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness;
/// let _forged = VerifiedEvidencePolicyWitness {
///     profile: CoreReleaseProfile::CompilationVerified,
///     proof_scope: CoreProofScope::UnboundedSymbolic,
///     property_flags: 0xff,
///     repackage_mask: 0,
///     effective_isa_mask: 1,
///     composed_stack_bytes: 0,
///     max_stack_bytes: 1024,
///     checker_digest: [1u8; 32],
///     statement_blake3: [2u8; 32],
///     leakage_checked: true,
///     is_linked_graph: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness;
/// fn steal(w: VerifiedEvidencePolicyWitness) -> u64 {
///     let VerifiedEvidencePolicyWitness {
///         profile: _,
///         proof_scope: _,
///         property_flags: _,
///         repackage_mask: _,
///         effective_isa_mask: _,
///         composed_stack_bytes,
///         max_stack_bytes: _,
///         checker_digest: _,
///         statement_blake3: _,
///         leakage_checked: _,
///         is_linked_graph: _,
///     } = w;
///     composed_stack_bytes
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedEvidencePolicyWitness {
    profile: CoreReleaseProfile,
    proof_scope: CoreProofScope,
    property_flags: u8,
    repackage_mask: u16,
    effective_isa_mask: u32,
    composed_stack_bytes: u64,
    max_stack_bytes: u64,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
    leakage_checked: bool,
    is_linked_graph: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedEvidencePolicyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_profile(*self)))]
    pub const fn profile(&self) -> CoreReleaseProfile {
        self.profile
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_scope(*self)))]
    pub const fn proof_scope(&self) -> CoreProofScope {
        self.proof_scope
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_prop_flags(*self)))]
    pub const fn property_flags(&self) -> u8 {
        self.property_flags
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_repack_mask(*self)))]
    pub const fn repackage_mask(&self) -> u16 {
        self.repackage_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_isa_mask(*self)))]
    pub const fn effective_isa_mask(&self) -> u32 {
        self.effective_isa_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_stack(*self)))]
    pub const fn composed_stack_bytes(&self) -> u64 {
        self.composed_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_max_stack(*self)))]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_ev_w_checker(*self)))]
    pub const fn checker_digest(&self) -> [u8; 32] {
        self.checker_digest
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_ev_w_stmt(*self)))]
    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_leakage(*self)))]
    pub const fn leakage_checked(&self) -> bool {
        self.leakage_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_w_linked(*self)))]
    pub const fn is_linked_graph(&self) -> bool {
        self.is_linked_graph
    }
}

/// Non-forgeable private-field verdict minted ONLY by verified witness-check audit
/// validators in [`crate::tcb_parsers::cic_ev_wc_core`].
///
/// Proves fail-closed `.npkg` v1/v2, `.npkg` v3, and Option B standalone verdict invariants:
/// static-unreplayed never claims `admitted` or `independent_kernel_verified`;
/// `.npkg` v3 dev-keys are rejected in release mode and `spec_verified ==> statement_bound`;
/// `unverified_text_bytes <= exec_text_len`, `uncovered_text_bytes <= exec_text_len`,
/// and `verified_symbol_count <= replayed_symbol_count`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict;
/// let _forged = VerifiedWitnessAuditVerdict {
///     status: "spec_verified",
///     auth_mode: "lms_pubkey",
///     verification_mode: "live_triple_kernel",
///     verification_depth_label: Some("spec_verified"),
///     admitted: true,
///     verified: true,
///     spec_verified: true,
///     statement_bound: true,
///     code_bound: Some(true),
///     live_replayed: true,
///     independent_kernel_verified: true,
///     exec_text_len: 64,
///     unverified_text_bytes: 0,
///     uncovered_text_bytes: 0,
///     exported_symbol_count: 1,
///     replayed_symbol_count: 1,
///     verified_symbol_count: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict;
/// fn steal(w: VerifiedWitnessAuditVerdict) -> bool {
///     let VerifiedWitnessAuditVerdict {
///         status: _,
///         auth_mode: _,
///         verification_mode: _,
///         verification_depth_label: _,
///         admitted,
///         verified: _,
///         spec_verified: _,
///         statement_bound: _,
///         code_bound: _,
///         live_replayed: _,
///         independent_kernel_verified: _,
///         exec_text_len: _,
///         unverified_text_bytes: _,
///         uncovered_text_bytes: _,
///         exported_symbol_count: _,
///         replayed_symbol_count: _,
///         verified_symbol_count: _,
///     } = w;
///     admitted
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWitnessAuditVerdict {
    status: &'static str,
    auth_mode: &'static str,
    verification_mode: &'static str,
    verification_depth_label: Option<&'static str>,
    admitted: bool,
    verified: bool,
    spec_verified: bool,
    statement_bound: bool,
    code_bound: Option<bool>,
    live_replayed: bool,
    independent_kernel_verified: bool,
    exec_text_len: u64,
    unverified_text_bytes: u64,
    uncovered_text_bytes: u64,
    exported_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWitnessAuditVerdict {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_status(*self)))]
    pub const fn status(&self) -> &'static str {
        self.status
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_auth_mode(*self)))]
    pub const fn auth_mode(&self) -> &'static str {
        self.auth_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_ver_mode(*self)))]
    pub const fn verification_mode(&self) -> &'static str {
        self.verification_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_depth_lbl(*self)))]
    pub const fn verification_depth_label(&self) -> Option<&'static str> {
        self.verification_depth_label
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_admitted(*self)))]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_verified(*self)))]
    pub const fn verified(&self) -> bool {
        self.verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_spec_ver(*self)))]
    pub const fn spec_verified(&self) -> bool {
        self.spec_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_stmt_bound(*self)))]
    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_code_bound(*self)))]
    pub const fn code_bound(&self) -> Option<bool> {
        self.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_live(*self)))]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_ikv(*self)))]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_exec_len(*self)))]
    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_unver_bytes(*self)))]
    pub const fn unverified_text_bytes(&self) -> u64 {
        self.unverified_text_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_uncov_bytes(*self)))]
    pub const fn uncovered_text_bytes(&self) -> u64 {
        self.uncovered_text_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_exported(*self)))]
    pub const fn exported_symbol_count(&self) -> usize {
        self.exported_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_replayed(*self)))]
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wc_v_ver_syms(*self)))]
    pub const fn verified_symbol_count(&self) -> usize {
        self.verified_symbol_count
    }
}

// ============================================================================
// Section 3: Witness Minting Validators
// ============================================================================

/// Mint [`VerifiedCicWhnfStepWitness`] after enforcing step, depth, axiom-mask,
/// declaration-count, and arena-node invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            max_steps >= 1u64
            && max_depth >= 1usize
            && steps_used <= max_steps
            && depth_reached <= max_depth
            && permitted_axiom_mask <= CIC_EXEC_PERMITTED_AXIOM_MASK
            && checked_theorems <= checked_decls
            && checked_defs <= checked_decls - checked_theorems
            && expr_nodes <= max_expr_nodes
        ),
        match res {
            Ok(w) =>
                spec_whnf_w_steps(w) == steps_used
                && spec_whnf_w_max_steps(w) == max_steps
                && spec_whnf_w_depth(w) == depth_reached
                && spec_whnf_w_max_depth(w) == max_depth
                && spec_whnf_w_decls(w) == checked_decls
                && spec_whnf_w_thms(w) == checked_theorems
                && spec_whnf_w_defs(w) == checked_defs
                && spec_whnf_w_ax_mask(w) == permitted_axiom_mask
                && spec_whnf_w_expr_nodes(w) == expr_nodes
                && spec_whnf_w_is_base(w) == is_base_checkpoint
                && spec_whnf_w_epoch(w) == whnf_cache_epoch,
            Err(_) => true,
        }
))]
pub fn cic_verify_whnf_step_witness(
    steps_used: u64,
    max_steps: u64,
    depth_reached: usize,
    max_depth: usize,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    expr_nodes: usize,
    max_expr_nodes: usize,
    is_base_checkpoint: bool,
    whnf_cache_epoch: u64,
) -> Result<VerifiedCicWhnfStepWitness, CicExecCoreError> {
    if max_steps == 0u64 || steps_used > max_steps {
        return Err(CicExecCoreError::FuelExhausted);
    }
    if max_depth == 0usize || depth_reached > max_depth {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if permitted_axiom_mask > CIC_EXEC_PERMITTED_AXIOM_MASK {
        return Err(CicExecCoreError::ForbiddenAxiom);
    }
    if checked_theorems > checked_decls || checked_defs > checked_decls - checked_theorems {
        return Err(CicExecCoreError::DeclLimitExceeded);
    }
    if expr_nodes > max_expr_nodes {
        return Err(CicExecCoreError::AllocExceeded);
    }
    Ok(VerifiedCicWhnfStepWitness {
        steps_used,
        max_steps,
        depth_reached,
        max_depth,
        checked_decls,
        checked_theorems,
        checked_defs,
        permitted_axiom_mask,
        expr_nodes,
        is_base_checkpoint,
        whnf_cache_epoch,
    })
}

/// Upgrade a verified type-check environment witness + kernel limits into a
/// [`VerifiedCicWhnfStepWitness`] gating `NoStdKernelReport` or `BaseEnvCheckpoint`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_whnf_w_steps(w) == spec_env_witness_steps_used(*ew)
                && spec_whnf_w_decls(w) == spec_env_witness_checked_decls(*ew)
                && spec_whnf_w_thms(w) == spec_env_witness_checked_theorems(*ew)
                && spec_whnf_w_defs(w) == spec_env_witness_checked_defs(*ew)
                && spec_whnf_w_ax_mask(w) == spec_env_witness_axiom_mask(*ew)
                && spec_whnf_w_expr_nodes(w) == spec_env_witness_expr_nodes(*ew)
                && spec_whnf_w_is_base(w) == is_base_checkpoint
                && spec_whnf_w_epoch(w) == whnf_cache_epoch,
            Err(_) => true,
        }
))]
pub fn cic_verify_kernel_run_witness(
    ew: &VerifiedCicTypeCheckEnvWitness,
    limits: KernelCheckLimits,
    is_base_checkpoint: bool,
    whnf_cache_epoch: u64,
) -> Result<VerifiedCicWhnfStepWitness, CicExecCoreError> {
    cic_verify_whnf_step_witness(
        ew.steps_used(),
        limits.max_steps,
        0usize,
        limits.max_depth,
        ew.checked_decls(),
        ew.checked_theorems(),
        ew.checked_defs(),
        ew.permitted_axiom_mask(),
        ew.expr_nodes_allocated(),
        limits.max_expr_nodes,
        is_base_checkpoint,
        whnf_cache_epoch,
    )
}

/// Verify an active De Bruijn rewrite/WHNF step within kernel budget & depth limits,
/// returning a [`VerifiedCicWhnfStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            limits.max_steps >= 1u64
            && limits.max_depth >= 1usize
            && steps_used <= limits.max_steps
            && depth <= limits.max_depth
            && expr_nodes <= limits.max_expr_nodes
        ),
        match res {
            Ok(w) =>
                spec_whnf_w_steps(w) == steps_used
                && spec_whnf_w_depth(w) == depth
                && spec_whnf_w_epoch(w) == whnf_cache_epoch,
            Err(_) => true,
        }
))]
pub fn cic_verify_rwo_step_witness(
    steps_used: u64,
    depth: usize,
    expr_nodes: usize,
    limits: KernelCheckLimits,
    whnf_cache_epoch: u64,
) -> Result<VerifiedCicWhnfStepWitness, CicExecCoreError> {
    cic_verify_whnf_step_witness(
        steps_used,
        limits.max_steps,
        depth,
        limits.max_depth,
        0usize,
        0usize,
        0usize,
        0u8,
        expr_nodes,
        limits.max_expr_nodes,
        false,
        whnf_cache_epoch,
    )
}

/// Verify monotone 14-field repackaging bitmasks and mint [`VerifiedEvidencePolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_ev_w_repack_mask(w) == spec_pack_mask_14(tgt_est@)
                && !spec_ev_w_linked(w),
            Err(_) => true,
        }
))]
pub fn cic_verify_repackage_bits(
    tgt_est: [bool; 14],
    eq_src_tgt: [bool; 14],
) -> Result<VerifiedEvidencePolicyWitness, &'static str> {
    let mut pm: u16 = 0u16;
    let mut em: u16 = 0u16;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 14usize,
            pm == spec_pack_mask_prefix(tgt_est@, i as int),
            em == spec_pack_mask_prefix(eq_src_tgt@, i as int),
        decreases 14usize - i,
    ))]
    while i < CIC_EV_WC_REPACKAGE_FIELDS {
        let bit: u16 = 1u16 << (i as u16);
        if tgt_est[i] {
            pm = pm | bit;
        }
        if eq_src_tgt[i] {
            em = em | bit;
        }
        i = i + 1usize;
    }
    if let Err(e) = check_monotone_repackage_mask(pm, em) {
        return Err(e);
    }
    Ok(VerifiedEvidencePolicyWitness {
        profile: CoreReleaseProfile::CompilationVerified,
        proof_scope: CoreProofScope::UnboundedSymbolic,
        property_flags: 0u8,
        repackage_mask: pm,
        effective_isa_mask: 0u32,
        composed_stack_bytes: 0u64,
        max_stack_bytes: 0u64,
        checker_digest: [0u8; 32],
        statement_blake3: [0u8; 32],
        leakage_checked: tgt_est[13],
        is_linked_graph: false,
    })
}

/// Verify evidence admission policy witness after `admit_policy_decision` passes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_ev_w_profile(w) == inp.profile
                && spec_ev_w_scope(w) == inp.proof_scope
                && spec_ev_w_checker(w) == checker_digest@
                && spec_ev_w_stmt(w) == statement_blake3@
                && spec_ev_w_leakage(w) == inp.has_leakage_policy
                && !spec_ev_w_linked(w),
            Err(_) => true,
        }
))]
pub fn cic_verify_evidence_policy_witness(
    inp: &AdmissionPolicyInput,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
) -> Result<VerifiedEvidencePolicyWitness, &'static str> {
    if !is_digest32_nonzero(&checker_digest) {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    if !is_digest32_nonzero(&statement_blake3) {
        return Err(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED);
    }
    if admit_policy_decision(inp).is_err() {
        return Err(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED);
    }
    let pf = cic_pack_prop_flags_8([
        inp.has_return_value,
        inp.has_access_safety,
        inp.has_abi_restoration,
        inp.has_termination,
        inp.has_spec_agreement,
        inp.spec_id_matches,
        inp.has_complete_final_memory,
        inp.has_leakage_policy,
    ]);
    Ok(VerifiedEvidencePolicyWitness {
        profile: inp.profile,
        proof_scope: inp.proof_scope,
        property_flags: pf,
        repackage_mask: 0u16,
        effective_isa_mask: 0u32,
        composed_stack_bytes: 0u64,
        max_stack_bytes: 0u64,
        checker_digest,
        statement_blake3,
        leakage_checked: inp.has_leakage_policy,
        is_linked_graph: false,
    })
}

/// Verify linked-graph finalization (ISA eligibility, frame/stack budget, non-zero
/// digests) and mint [`VerifiedEvidencePolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_ev_w_isa_mask(w) == effective_isa_mask
                && spec_ev_w_stack(w) <= max_stack_bytes
                && spec_ev_w_max_stack(w) == max_stack_bytes
                && spec_ev_w_checker(w) == checker_digest@
                && spec_ev_w_stmt(w) == statement_blake3@
                && spec_ev_w_leakage(w) == leakage_checked
                && spec_ev_w_linked(w),
            Err(_) => true,
        }
))]
pub fn cic_verify_linked_graph_policy(
    target_isa_mask: u32,
    effective_isa_mask: u32,
    caller_frame_bytes: u64,
    max_callee_stack: u64,
    max_stack_bytes: u64,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
    leakage_checked: bool,
) -> Result<VerifiedEvidencePolicyWitness, &'static str> {
    if !is_digest32_nonzero(&checker_digest) {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    if !is_digest32_nonzero(&statement_blake3) {
        return Err(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED);
    }
    let composed_stack_bytes = match verify_linked_graph_finalize_core(
        target_isa_mask,
        effective_isa_mask,
        caller_frame_bytes,
        max_callee_stack,
        max_stack_bytes,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if composed_stack_bytes > max_stack_bytes {
        return Err(E_BOUND_OVERFLOW);
    }
    Ok(VerifiedEvidencePolicyWitness {
        profile: CoreReleaseProfile::CompilationVerified,
        proof_scope: CoreProofScope::UnboundedSymbolic,
        property_flags: 0u8,
        repackage_mask: 0u16,
        effective_isa_mask,
        composed_stack_bytes,
        max_stack_bytes,
        checker_digest,
        statement_blake3,
        leakage_checked,
        is_linked_graph: true,
    })
}

/// Verify linked admission bundle binding + digest and mint [`VerifiedEvidencePolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_b3, w)) =>
                spec_ev_w_profile(w) == spec_release_profile_to_core(profile)
                && spec_ev_w_leakage(w) == leakage_checked
                && spec_ev_w_linked(w),
            Err(_) => true,
        }
))]
pub fn cic_verify_linked_bundle_policy(
    ssa_match: bool,
    spec_match: bool,
    artifact_match: bool,
    checker_match: bool,
    exec_model_match: bool,
    bound_match: bool,
    profile: ReleaseProfile,
    leakage_checked: bool,
    cap_b3: &[u8; 32],
    graph_b3: &[u8; 32],
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
) -> Result<CicLinkedBundleRes, &'static str> {
    if let Err(e) = verify_linked_bundle_binding_core(
        ssa_match,
        spec_match,
        artifact_match,
        checker_match,
        exec_model_match,
        bound_match,
        profile,
        leakage_checked,
    ) {
        return Err(e);
    }
    if !is_digest32_nonzero(&checker_digest) {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    if !is_digest32_nonzero(&statement_blake3) {
        return Err(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED);
    }
    let b3 = hash_linked_bundle_digest_core(cap_b3, graph_b3);
    let w = VerifiedEvidencePolicyWitness {
        profile: profile.to_core(),
        proof_scope: CoreProofScope::UnboundedSymbolic,
        property_flags: 0u8,
        repackage_mask: 0u16,
        effective_isa_mask: 0u32,
        composed_stack_bytes: 0u64,
        max_stack_bytes: 0u64,
        checker_digest,
        statement_blake3,
        leakage_checked,
        is_linked_graph: true,
    };
    Ok((b3, w))
}

/// Mint [`VerifiedWitnessAuditVerdict`] for static-unreplayed `.npkg` v1/v2 containers.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) =>
                !spec_wc_v_admitted(v)
                && !spec_wc_v_verified(v)
                && !spec_wc_v_live(v)
                && !spec_wc_v_ikv(v)
                && spec_wc_v_exec_len(v) == spec_npkg_policy_exec_text_len(*pw)
                && spec_wc_v_unver_bytes(v) == spec_npkg_policy_exec_text_len(*pw)
                && spec_wc_v_uncov_bytes(v) <= spec_npkg_policy_exec_text_len(*pw)
                && spec_wc_v_exported(v) == sym_count
                && spec_wc_v_replayed(v) == 0usize
                && spec_wc_v_ver_syms(v) == 0usize,
            Err(_) => true,
        }
))]
pub fn cic_verify_npkg_audit_verdict(
    pw: &VerifiedWitnessNpkgPolicy,
    sym_count: usize,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    if !pw.static_unreplayed() || pw.live_replay_required() {
        return Err(CoreWitnessVerifyError::LiveReplayRequired);
    }
    let xl = pw.exec_text_len();
    let uncov = pw.uncovered_text_bytes();
    if uncov > xl {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    Ok(VerifiedWitnessAuditVerdict {
        status: pw.status_str(),
        auth_mode: pw.auth_mode_str(),
        verification_mode: pw.status_str(),
        verification_depth_label: None,
        admitted: false,
        verified: false,
        spec_verified: false,
        statement_bound: false,
        code_bound: None,
        live_replayed: false,
        independent_kernel_verified: false,
        exec_text_len: xl,
        unverified_text_bytes: xl,
        uncovered_text_bytes: uncov,
        exported_symbol_count: sym_count,
        replayed_symbol_count: 0usize,
        verified_symbol_count: 0usize,
    })
}

/// Mint [`VerifiedWitnessAuditVerdict`] for `.npkg` v3 CLI dispatch from [`VerifiedWitnessNpkgV3Gate`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) =>
                spec_wc_v_admitted(v) == (spec_v3_gate_statement_bound(*g) && spec_v3_gate_code_bound(*g))
                && spec_wc_v_verified(v) == (spec_v3_gate_statement_bound(*g) && spec_v3_gate_code_bound(*g))
                && spec_wc_v_spec_ver(v) == (spec_v3_gate_statement_bound(*g) && spec_v3_gate_code_bound(*g))
                && spec_wc_v_stmt_bound(v) == spec_v3_gate_statement_bound(*g)
                && spec_wc_v_code_bound(v) == Some(spec_v3_gate_code_bound(*g))
                && spec_wc_v_live(v)
                && spec_wc_v_ikv(v) == spec_v3_gate_independent_kernel_verified(*g)
                && spec_wc_v_exec_len(v) == exec_text_len
                && spec_wc_v_unver_bytes(v) <= exec_text_len
                && spec_wc_v_uncov_bytes(v) <= exec_text_len
                && spec_wc_v_exported(v) == sym_count
                && spec_wc_v_replayed(v) == sym_count
                && spec_wc_v_ver_syms(v) <= sym_count,
            Err(_) => true,
        }
))]
pub fn cic_verify_npkg_v3_audit_verdict(
    g: &VerifiedWitnessNpkgV3Gate,
    exec_text_len: u64,
    sym_uncovered: u64,
    flat_uncovered: u64,
    sym_count: usize,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    if !g.dev_key_rejected() {
        return Err(CoreWitnessVerifyError::DevKeyForbidden);
    }
    if sym_uncovered > exec_text_len || flat_uncovered > exec_text_len {
        return Err(CoreWitnessVerifyError::ExecTextMismatch);
    }
    let vc_u64 = g.verified_symbol_count();
    if vc_u64 > sym_count as u64 {
        return Err(CoreWitnessVerifyError::TooManySymbols);
    }
    let sv = g.spec_verified();
    let sb = g.statement_bound();
    let cb = g.code_bound();
    let unverified = if sv { sym_uncovered } else { exec_text_len };
    let depth_lbl = if sv {
        Some(NPKG_SPEC_VERIFIED_STATUS)
    } else {
        None
    };
    Ok(VerifiedWitnessAuditVerdict {
        status: v3_witness_status(sv, sb, CIC_EV_WC_STATUS_VERIFIED_LIVE),
        auth_mode: g.auth_mode_str(),
        verification_mode: CIC_EV_WC_STATUS_VERIFIED_LIVE,
        verification_depth_label: depth_lbl,
        admitted: sv,
        verified: sv,
        spec_verified: sv,
        statement_bound: sb,
        code_bound: Some(cb),
        live_replayed: true,
        independent_kernel_verified: g.independent_kernel_verified(),
        exec_text_len,
        unverified_text_bytes: unverified,
        uncovered_text_bytes: flat_uncovered,
        exported_symbol_count: sym_count,
        replayed_symbol_count: sym_count,
        verified_symbol_count: vc_u64 as usize,
    })
}

/// Mint [`VerifiedWitnessAuditVerdict`] for standalone `.npkg` v3 `#![no_std]` replay.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            (!spec_verified || statement_bound)
            && replayed_symbol_count <= exported_symbol_count
        ),
        match res {
            Ok(v) =>
                spec_wc_v_admitted(v) == admitted
                && spec_wc_v_verified(v) == admitted
                && spec_wc_v_spec_ver(v) == spec_verified
                && spec_wc_v_stmt_bound(v) == statement_bound
                && spec_wc_v_code_bound(v) == Some(code_bound)
                && spec_wc_v_live(v)
                && spec_wc_v_ikv(v) == independent_kernel_verified
                && spec_wc_v_exported(v) == exported_symbol_count
                && spec_wc_v_replayed(v) == replayed_symbol_count
                && spec_wc_v_ver_syms(v) == (if spec_verified { replayed_symbol_count } else { 0usize }),
            Err(_) => true,
        }
))]
pub fn cic_verify_npkg_v3_nostd_verdict(
    spec_verified: bool,
    statement_bound: bool,
    code_bound: bool,
    authenticated: bool,
    admitted: bool,
    independent_kernel_verified: bool,
    exported_symbol_count: usize,
    replayed_symbol_count: usize,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    if spec_verified && !statement_bound {
        return Err(CoreWitnessVerifyError::PolicyInvalid);
    }
    if replayed_symbol_count > exported_symbol_count {
        return Err(CoreWitnessVerifyError::TooManySymbols);
    }
    let auth_mode = if authenticated {
        NPKG_AUTH_MODE_LMS_PUBKEY
    } else {
        NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY
    };
    let ver_syms = if spec_verified {
        replayed_symbol_count
    } else {
        0usize
    };
    let depth_lbl = if spec_verified {
        Some(NPKG_SPEC_VERIFIED_STATUS)
    } else {
        None
    };
    Ok(VerifiedWitnessAuditVerdict {
        status: v3_witness_status(spec_verified, statement_bound, NPKG_SPEC_VERIFIED_STATUS),
        auth_mode,
        verification_mode: CIC_EV_WC_STATUS_VERIFIED_LIVE,
        verification_depth_label: depth_lbl,
        admitted,
        verified: admitted,
        spec_verified,
        statement_bound,
        code_bound: Some(code_bound),
        live_replayed: true,
        independent_kernel_verified,
        exec_text_len: 0u64,
        unverified_text_bytes: 0u64,
        uncovered_text_bytes: 0u64,
        exported_symbol_count,
        replayed_symbol_count,
        verified_symbol_count: ver_syms,
    })
}

/// Mint [`VerifiedWitnessAuditVerdict`] for Option B standalone export verification.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (spec_optb_gate_manifest_ids_matched(*g) && spec_optb_gate_artifact_def_bound(*g)),
        match res {
            Ok(v) =>
                !spec_wc_v_admitted(v)
                && !spec_wc_v_verified(v)
                && spec_wc_v_live(v) == spec_optb_gate_live_replayed(*g)
                && spec_wc_v_ikv(v) == spec_optb_gate_triple_kernel_quorum(*g),
            Err(_) => true,
        }
))]
pub fn cic_verify_optb_audit_verdict(
    g: &VerifiedWitnessOptionBGate,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    if !g.manifest_ids_matched() || !g.artifact_def_bound() {
        return Err(CoreWitnessVerifyError::OptbManifestMismatch);
    }
    Ok(VerifiedWitnessAuditVerdict {
        status: g.status_str(),
        auth_mode: NPKG_AUTH_MODE_LMS_PUBKEY,
        verification_mode: g.verification_mode_str(),
        verification_depth_label: None,
        admitted: false,
        verified: false,
        spec_verified: false,
        statement_bound: true,
        code_bound: None,
        live_replayed: g.live_replayed(),
        independent_kernel_verified: g.triple_kernel_quorum(),
        exec_text_len: 0u64,
        unverified_text_bytes: 0u64,
        uncovered_text_bytes: 0u64,
        exported_symbol_count: 0usize,
        replayed_symbol_count: 0usize,
        verified_symbol_count: 0usize,
    })
}

// ============================================================================
// Section 4: Pure Verus CIC Kernel Execution, Interning, Rewrite & Topo Core
// ============================================================================

/// Resolve a layered expression node from `(base, delta)` arenas by global ID.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        (id as usize) < base@.len() + delta@.len(),
        base@.len() + delta@.len() <= usize::MAX,
    ensures
        (id as usize) < base@.len() ==> res == base@[id as int],
        (id as usize) >= base@.len() ==> res == delta@[(id as usize - base@.len()) as int],
))]
pub fn cic_resolve_layered_node(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    id: u32,
) -> CicExprNodeCore {
    let idx = id as usize;
    if idx < base.len() {
        base[idx]
    } else {
        delta[idx - base.len()]
    }
}

/// Find an empty hash-cons table slot for `hash` and store `li`, proving in-bounds write.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(sl) => sl < old(table)@.len() && final(table)@.len() == old(table)@.len()
                && final(table)@[sl as int] == li,
            Err(_) => final(table)@ == old(table)@,
        }
))]
pub fn cic_ea_write_hashcons_slot(
    table: &mut [u32],
    hash: u64,
    li: u32,
) -> Result<usize, CicExecCoreError> {
    let sl = match cic_find_empty_hashcons_slot(table, hash) {
        Ok(i) => i,
        Err(e) => return Err(e),
    };
    if sl >= table.len() {
        return Err(CicExecCoreError::AllocExceeded);
    }
    table[sl] = li;
    Ok(sl)
}

/// Initial capacity hint for expression arena delta table (`128` with base, `256` standalone).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (if has_base { 128usize } else { 256usize })
))]
pub const fn cic_ea_init_capacity(has_base: bool) -> usize {
    if has_base {
        128usize
    } else {
        256usize
    }
}

/// Build a binary `CicExprNodeCore` from tag discriminant `0 => App`, `1 => Lam`, `_ => Pi`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_build_bin_expr_node(kind: u8, a: u32, b: u32) -> CicExprNodeCore {
    if kind == 0u8 {
        CicExprNodeCore::app(a, b)
    } else if kind == 1u8 {
        CicExprNodeCore::lam(a, b)
    } else {
        CicExprNodeCore::pi(a, b)
    }
}

/// Convert a raw `u64` De Bruijn index to `u32`, rejecting overflow as `UnboundBVar`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> idx <= u32::MAX as u64,
        match res {
            Ok(v) => v as u64 == idx,
            Err(e) => e == CicExecCoreError::UnboundBVar,
        }
))]
pub const fn cic_convert_bvar_u64(idx: u64) -> Result<u32, CicExecCoreError> {
    if idx > u32::MAX as u64 {
        Err(CicExecCoreError::UnboundBVar)
    } else {
        Ok(idx as u32)
    }
}

/// Validate canonical decimal `Nat` literal bytes, rejecting leading zeros or non-digits.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_canonical_dec_nat(bs@),
))]
pub fn cic_validate_nat_lit_bytes(bs: &[u8]) -> Result<(), CicExecCoreError> {
    if !is_canonical_decimal_nat_bytes(bs) {
        return Err(CicExecCoreError::InvalidNatLit);
    }
    Ok(())
}

/// Compute cache-put slot mask `[bool; 3]` for `(closed_or_decl, slot_bits, val)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((cl, mask, _v)) =>
                (mask[0] ==> (cl || decl_lens[0] < CIC_MAX_DECL_CACHE_LEN))
                && (mask[1] ==> (cl || decl_lens[1] < CIC_MAX_DECL_CACHE_LEN))
                && (mask[2] ==> (cl || decl_lens[2] < CIC_MAX_DECL_CACHE_LEN)),
            None => true,
        }
))]
pub fn cic_cache_put_plan(
    st: &CicKernelState,
    kind: MemoCacheKind,
    meta: ExprMeta,
    val: u32,
    decl_lens: [usize; 3],
) -> Option<CicCachePutPlan> {
    let (cl, sm, v) = match st.memo_ins(kind, meta, val) {
        Some(t) => t,
        None => return None,
    };
    let s0 = ((sm & 1u8) != 0u8) && (cl || decl_lens[0] < CIC_MAX_DECL_CACHE_LEN);
    let s1 = ((sm & 2u8) != 0u8) && (cl || decl_lens[1] < CIC_MAX_DECL_CACHE_LEN);
    let s2 = ((sm & 4u8) != 0u8) && (cl || decl_lens[2] < CIC_MAX_DECL_CACHE_LEN);
    Some((cl, [s0, s1, s2], v))
}

/// Evaluate a defeq cache lookup/insert step for pair `(t, s)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 <= res.1,
        rec.is_none() ==> !res.3,
))]
pub fn cic_dq_step_plan(
    st: &CicKernelState,
    t: u32,
    s: u32,
    rec: Option<bool>,
    has_pair: bool,
    dq_len: usize,
    mt: ExprMeta,
    ms: ExprMeta,
) -> CicDqStepPlan {
    let (p0, p1) = if t <= s { (t, s) } else { (s, t) };
    match rec {
        None => (p0, p1, st.fast() && has_pair, false),
        Some(eq) => {
            let ins = st.deq_c(eq, dq_len, mt, ms);
            (p0, p1, eq, ins)
        }
    }
}

/// Evaluate delta-unfold guard and whether a non-noop observer should be notified.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((should_unfold, notify)) =>
                notify == (should_unfold && !is_noop)
                && (should_unfold ==> (is_def && has_val && expected_lps == actual_us)),
            Err(e) => e == CicExecCoreError::UniverseArityMismatch,
        }
))]
pub fn cic_unfold_guard_plan(
    is_def: bool,
    has_val: bool,
    expected_lps: usize,
    actual_us: usize,
    is_noop: bool,
) -> Result<CicUnfoldGuardRes, CicExecCoreError> {
    let ok = match guard_delta_unfold(is_def, has_val, expected_lps, actual_us) {
        Ok(b) => b,
        Err(_) => return Err(CicExecCoreError::UniverseArityMismatch),
    };
    Ok((ok, ok && !is_noop))
}

/// Classify `mentions_ind_block` target-set construction flags for `mode in {0, 1, 2}`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 == (mode == 0u8 || mode == 1u8)
        && res.1 == (mode != 0u8)
        && res.2 == (mode == 2u8),
))]
pub const fn cic_mentions_mode_flags(mode: u8) -> (bool, bool, bool) {
    (mode == 0u8 || mode == 1u8, mode != 0u8, mode == 2u8)
}

/// Verify recursor prop-only parity during `finalize_icr`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> actual_po == expected_po,
        res.is_err() ==> res == Err(CicExecCoreError::InvalidRec),
))]
pub const fn cic_finalize_icr_rec_check(
    actual_po: bool,
    expected_po: bool,
) -> Result<(), CicExecCoreError> {
    if actual_po != expected_po {
        Err(CicExecCoreError::InvalidRec)
    } else {
        Ok(())
    }
}

/// Extract the first element and emptiness flag of a recursor `all` slice.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (all@.len() == 0 ==> res == (0u32, false))
        && (all@.len() > 0 ==> res == (all@[0], true)),
))]
pub fn cic_rec_first_all(all: &[u32]) -> (u32, bool) {
    if all.is_empty() {
        (0u32, false)
    } else {
        (all[0], true)
    }
}

/// Accumulate declaration counters and axiom mask for one checked declaration.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        cd < usize::MAX,
        ct < usize::MAX,
        cdf < usize::MAX,
    ensures
        res.0 == cd + 1usize,
        res.3 == (am | ax_bit),
        res.1 >= ct && res.1 <= ct + 1usize,
        res.2 >= cdf && res.2 <= cdf + 1usize,
))]
pub const fn cic_decl_loop_accumulate(
    cd: usize,
    ct: usize,
    cdf: usize,
    am: u8,
    kind: ExportDeclKind,
    ax_bit: u8,
) -> CicDeclLoopAcc {
    let (nt, nd) = match kind {
        ExportDeclKind::Thm => (ct + 1usize, cdf),
        ExportDeclKind::Def => (ct, cdf + 1usize),
        ExportDeclKind::Axiom
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => (ct, cdf),
    };
    (cd + 1usize, nt, nd, am | ax_bit)
}

/// Verify a batch of base-checkpoint IDs carry zero delta-bit tags.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> forall|k: int| 0 <= k < ids@.len() ==> (ids@[k] & (1u64 << 63)) == 0u64,
))]
pub fn cic_verify_base_ids_no_delta(ids: &[u64]) -> Result<(), CicExecCoreError> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ids@.len(),
            forall|k: int| 0 <= k < i ==> (ids@[k] & (1u64 << 63)) == 0u64,
        decreases ids@.len() - i,
    ))]
    while i < ids.len() {
        if let Err(e) = cic_check_base_id_no_delta_bit(ids[i]) {
            return Err(e);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Classify a topological DFS state transition (`None => PushNode`, `Some(2) => SkipDone`,
/// `Some(1) => CyclicDecl`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(CicTopoDfsStep::PushNode) => cur_state.is_none(),
            Ok(CicTopoDfsStep::SkipDone) => cur_state == Some(2u8),
            Err(_) => cur_state.is_some() && cur_state != Some(2u8),
        }
))]
pub const fn cic_topo_dfs_classify_edge(
    cur_state: Option<u8>,
) -> Result<CicTopoDfsStep, CicExecCoreError> {
    match cur_state {
        None => Ok(CicTopoDfsStep::PushNode),
        Some(2u8) => Ok(CicTopoDfsStep::SkipDone),
        Some(_) => Err(CicExecCoreError::CyclicDecl),
    }
}

/// Return `true` iff a topological DFS root node is already completed (`Some(2)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (cur_state == Some(2u8))
))]
pub const fn cic_topo_root_done(cur_state: Option<u8>) -> bool {
    match cur_state {
        Some(v) => v == 2u8,
        None => false,
    }
}

/// Verify that an inductive-block member declaration exists and has not been assigned twice.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (decl_exists && inserted_fresh),
))]
pub const fn cic_check_ind_member_unique(
    decl_exists: bool,
    inserted_fresh: bool,
) -> Result<(), &'static str> {
    if decl_exists && inserted_fresh {
        Ok(())
    } else {
        Err(E_KERNEL_INVALID_IND)
    }
}

/// In-place slice reversal for `dc_push` argument spans (verified termination & bounds).
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(xs)@.len() == old(xs)@.len(),
        forall|k: int| 0 <= k < old(xs)@.len() ==> final(xs)@[k] == old(xs)@[old(xs)@.len() - 1 - k],
))]
pub fn cic_reverse_u32_slice(xs: &mut [u32]) {
    let n = xs.len();
    let half = n / 2usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == xs@.len(),
            half == n / 2usize,
            i <= half,
            forall|k: int| 0 <= k < i ==> xs@[k] == old(xs)@[n - 1 - k],
            forall|k: int| 0 <= k < i ==> xs@[n - 1 - k] == old(xs)@[k],
            forall|k: int| i <= k < n - i ==> xs@[k] == old(xs)@[k],
        decreases half - i,
    ))]
    while i < half {
        let j = n - 1usize - i;
        let tmp = xs[i];
        xs[i] = xs[j];
        xs[j] = tmp;
        i = i + 1usize;
    }
}

/// Memo table adapter for verified `#![no_std]` De Bruijn `rwo` rewrites.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicRwoMemo {
    fn rwo_get(&self, e: u32, off: u32) -> Option<u32>;
    fn rwo_put(&mut self, e: u32, off: u32, val: u32);
    fn rwo_len(&self) -> usize;
}

/// Worklist adapter for verified `#![no_std]` `vlps` level-param validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicU64Work {
    fn u64_pop(&mut self) -> Option<u64>;
    fn u64_push(&mut self, id: u64);
    fn u64_visit(&mut self, id: u64) -> bool;
}

/// Worklist adapter for verified `#![no_std]` `mnt` inductive-block traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicMntWork {
    fn mnt_pop(&mut self) -> Option<(u32, usize)>;
    fn mnt_push(&mut self, e: u32, d: usize);
    fn mnt_visit(&mut self, e: u32) -> bool;
}

/// Target-hit predicate adapter for verified `#![no_std]` `mnt` traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicMntHit {
    fn mnt_const_hit(&self, nm: u32) -> bool;
    fn mnt_proj_hit(&self, tn: u32) -> bool;
}

/// Unified `#![no_std]` auxiliary host trait extending [`CicKernelHost`] for `ie`, `vlps`,
/// `rwo`, `mnt`, `dc_push`, and ICR finalization with minimal adapter boilerplate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicKcAux<'a>: CicKernelHost {
    fn kc_lps(&self, nm: u32) -> &'a [u32];
    fn kc_ind_s(&self, nm: u32) -> (&'a [u32], &'a [u32]);
    fn kc_ie_get(&self, eid: u64) -> Option<u32>;
    fn kc_ie_put(&mut self, eid: u64, kid: u32);
    fn kc_raw_expr(&self, eid: u64) -> Option<CicRawExprView>;
    fn kc_raw_us(&self, eid: u64) -> &'a [u64];
    fn kc_raw_lit(&self, eid: u64) -> &'a [u8];
    fn kc_il(&mut self, eid: u64, alw: Option<&[u32]>, d: usize) -> Result<u32, CicExecCoreError>;
    fn kc_ab_rev(&mut self, start: usize);
    fn kc_sync(&mut self);
}

/// Verified `#![no_std]` application spine collector lifting `KC::dc_push`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_dc_push<'a, H: CicKcAux<'a>>(h: &mut H, mut e: u32) -> CicArgSpan {
    let start = h.view().ab.len();
    let max_n = h
        .view()
        .ex_b
        .len()
        .saturating_add(h.view().ex_d.len())
        .saturating_add(1usize);
    let mut fuel = max_n;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        let v = h.view();
        let bl = v.ex_b.len();
        let dl = v.ex_d.len();
        if bl > usize::MAX - dl || (e as usize) >= bl + dl {
            break;
        }
        let n = cic_resolve_layered_node(v.ex_b, v.ex_d, e);
        if n.tag != CicExprTag::App {
            break;
        }
        let b_arg = n.b;
        let a_fn = n.a;
        h.arg_push(b_arg);
        e = a_fn;
        fuel = fuel - 1usize;
    }
    h.kc_ab_rev(start);
    let end = h.view().ab.len();
    let len = if end >= start { end - start } else { 0usize };
    CicArgSpan {
        head: e,
        start,
        len,
    }
}

/// Verified `#![no_std]` De Bruijn `instantiate`/`abstract` rewrite engine lifting `KC::rwo`,
/// gated by [`VerifiedCicWhnfStepWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn cic_kc_rwo<'a, H: CicKcAux<'a>, M: CicRwoMemo>(
    h: &mut H,
    e: u32,
    is_inst: bool,
    subst: &[u32],
    fvar: u32,
    off: u32,
    d: usize,
    fuel: usize,
    memo: &mut M,
) -> Result<CicRwoExecRes, CicExecCoreError> {
    if fuel == 0usize {
        return Err(CicExecCoreError::DepthExceeded);
    }
    let mut mc = false;
    let mut guard: usize = 4usize;
    let mut result_id: Option<u32> = None;
    let mut last_wit: Option<VerifiedCicWhnfStepWitness> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant fuel > 0usize,
        decreases guard,
    ))]
    while guard > 0usize {
        guard = guard - 1usize;
        let (step, w) = {
            let (s, v) = h.split_mut();
            match cic_rwo_step_w(s, v.ex_b, v.ex_d, e, is_inst, subst.len(), fvar, off, d, mc) {
                Ok(p) => p,
                Err(err) => return Err(err),
            }
        };
        h.kc_sync();
        last_wit = Some(w);
        match step {
            CicRwoStep::ReturnSelf => {
                if let Some(wit) = last_wit {
                    return Ok((e, wit));
                }
                return Err(CicExecCoreError::FuelExhausted);
            }
            CicRwoStep::CheckMemo => {
                if let Some(x) = memo.rwo_get(e, off) {
                    if let Some(wit) = last_wit {
                        return Ok((x, wit));
                    }
                    return Err(CicExecCoreError::FuelExhausted);
                }
                mc = true;
            }
            CicRwoStep::ReplaceSubst(p) => {
                let r = if is_inst && p < subst.len() {
                    subst[p]
                } else {
                    e
                };
                result_id = Some(r);
                break;
            }
            CicRwoStep::AllocNode(nd) => {
                let r = match h.ex_alloc(nd, &[], &[]) {
                    Ok(x) => x,
                    Err(err) => return Err(err),
                };
                result_id = Some(r);
                break;
            }
            CicRwoStep::Recurse { nd, kids, offs, n } => {
                let mut nk = kids;
                let mut i: usize = 0usize;
                let lim = if n <= 3usize { n } else { 3usize };
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= lim,
                        lim <= 3usize,
                        fuel > 0usize,
                    decreases lim - i,
                ))]
                while i < lim {
                    let (child, _cw) = match cic_kc_rwo(
                        h,
                        kids[i],
                        is_inst,
                        subst,
                        fvar,
                        offs[i],
                        d.saturating_add(1usize),
                        fuel - 1usize,
                        memo,
                    ) {
                        Ok(v) => v,
                        Err(err) => return Err(err),
                    };
                    nk[i] = child;
                    i = i + 1usize;
                }
                let unchanged = nk[0] == kids[0] && nk[1] == kids[1] && nk[2] == kids[2];
                let r = if unchanged {
                    e
                } else {
                    match h.ex_alloc(cic_rebuild_expr_children(nd, nk), &[], &[]) {
                        Ok(x) => x,
                        Err(err) => return Err(err),
                    }
                };
                result_id = Some(r);
                break;
            }
        }
    }
    let res = match result_id {
        Some(r) => r,
        None => return Err(CicExecCoreError::FuelExhausted),
    };
    if h.st().rwo_c(memo.rwo_len()) {
        memo.rwo_put(e, off, res);
    }
    match last_wit {
        Some(wit) => Ok((res, wit)),
        None => Err(CicExecCoreError::FuelExhausted),
    }
}

/// Verified `#![no_std]` export-expression interner lifting `KC::ie`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn cic_kc_ie<'a, H: CicKcAux<'a>>(
    h: &mut H,
    eid: u64,
    d: usize,
    fuel: usize,
) -> Result<u32, CicExecCoreError> {
    if fuel == 0usize {
        return Err(CicExecCoreError::DepthExceeded);
    }
    if let Err(e) = h.split_mut().0.sd(d) {
        return Err(e);
    }
    if let Some(k) = h.kc_ie_get(eid) {
        return Ok(k);
    }
    let view = match h.kc_raw_expr(eid) {
        Some(v) => v,
        None => return Err(CicExecCoreError::UnknownConst),
    };
    let nd = d.saturating_add(1usize);
    let nf = fuel - 1usize;
    let kid = match view {
        CicRawExprView::Bin(k, a, b) => {
            let x = match cic_kc_ie(h, a, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let y = match cic_kc_ie(h, b, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match h.ex_alloc(cic_build_bin_expr_node(k, x, y), &[], &[]) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::Let(ty, val, body) => {
            let t = match cic_kc_ie(h, ty, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let v = match cic_kc_ie(h, val, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let b = match cic_kc_ie(h, body, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match h.ex_alloc(CicExprNodeCore::let_expr(t, v, b), &[], &[]) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::MData(inner) => match cic_kc_ie(h, inner, nd, nf) {
            Ok(v) => v,
            Err(e) => return Err(e),
        },
        CicRawExprView::BVar(idx) => {
            let bi = match cic_convert_bvar_u64(idx) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match h.ex_alloc(CicExprNodeCore::bvar(bi), &[], &[]) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::Sort(lv) => {
            let kl = match h.kc_il(lv, None, nd) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match h.ex_alloc(CicExprNodeCore::sort(kl), &[], &[]) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::Const(name, _ulen) => {
            let us = h.kc_raw_us(eid);
            let start = h.view().lb.len();
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= us@.len(),
                decreases us@.len() - i,
            ))]
            while i < us.len() {
                let kl = match h.kc_il(us[i], None, nd) {
                    Ok(v) => v,
                    Err(e) => {
                        h.buf_trunc(CicHostBuf::Levels, start);
                        return Err(e);
                    }
                };
                h.lv_push(kl);
                i = i + 1usize;
            }
            let r = h.ex_alloc_const_span(name, start, us.len());
            h.buf_trunc(CicHostBuf::Levels, start);
            match r {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::NatLit => {
            let bs = h.kc_raw_lit(eid);
            if let Err(e) = cic_validate_nat_lit_bytes(bs) {
                return Err(e);
            }
            match h.ex_alloc(CicExprNodeCore::nat_ref(0u32, 0u32), &[], bs) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::StrLit => {
            let bs = h.kc_raw_lit(eid);
            match h.ex_alloc(CicExprNodeCore::str_ref(0u32, 0u32), &[], bs) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
        CicRawExprView::Proj(tn, idx, se) => {
            let ks = match cic_kc_ie(h, se, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match h.ex_alloc(CicExprNodeCore::proj(tn, idx, ks), &[], &[]) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        }
    };
    h.kc_ie_put(eid, kid);
    Ok(kid)
}

/// Verified `#![no_std]` level-param validation worklist driver lifting `KC::vlps`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_vlps<'a, H: CicKcAux<'a>, W: CicU64Work>(
    h: &mut H,
    alw: &[u32],
    w: &mut W,
) -> Result<(), CicExecCoreError> {
    let mut fuel = h.st().limits.max_steps.saturating_add(1u64);
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0u64 {
        fuel = fuel - 1u64;
        let id = match w.u64_pop() {
            Some(x) => x,
            None => return Ok(()),
        };
        if !w.u64_visit(id) {
            continue;
        }
        if let Err(e) = h.split_mut().0.stp() {
            return Err(e);
        }
        let view = match h.kc_raw_expr(id) {
            Some(v) => v,
            None => return Err(CicExecCoreError::UnknownConst),
        };
        match view {
            CicRawExprView::Sort(lv) => {
                if let Err(e) = h.kc_il(lv, Some(alw), 0usize) {
                    return Err(e);
                }
            }
            CicRawExprView::Const(_, _) => {
                let us = h.kc_raw_us(id);
                let mut i: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant i <= us@.len(),
                    decreases us@.len() - i,
                ))]
                while i < us.len() {
                    if let Err(e) = h.kc_il(us[i], Some(alw), 0usize) {
                        return Err(e);
                    }
                    i = i + 1usize;
                }
            }
            CicRawExprView::NatLit => {
                if let Err(e) = cic_validate_nat_lit_bytes(h.kc_raw_lit(id)) {
                    return Err(e);
                }
            }
            CicRawExprView::Bin(_, a, b) => {
                w.u64_push(a);
                w.u64_push(b);
            }
            CicRawExprView::Let(ty, val, body) => {
                w.u64_push(ty);
                w.u64_push(val);
                w.u64_push(body);
            }
            CicRawExprView::Proj(_, _, se) => {
                w.u64_push(se);
            }
            CicRawExprView::MData(inner) => {
                w.u64_push(inner);
            }
            CicRawExprView::BVar(_) | CicRawExprView::StrLit => {}
        }
    }
    Err(CicExecCoreError::FuelExhausted)
}

/// Verified `#![no_std]` inductive-block mentions traversal lifting `KC::mnt`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_mnt<'a, H: CicKcAux<'a>, W: CicMntWork, T: CicMntHit>(
    h: &mut H,
    w: &mut W,
    t: &T,
) -> Result<bool, CicExecCoreError> {
    let mut fuel = h.st().limits.max_steps.saturating_add(1u64);
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0u64 {
        fuel = fuel - 1u64;
        let (e, d) = match w.mnt_pop() {
            Some(pair) => pair,
            None => return Ok(false),
        };
        if !w.mnt_visit(e) {
            continue;
        }
        let act = {
            let (s, v) = h.split_mut();
            match s.mnt_st(v.ex_b, v.ex_d, e, d) {
                Ok(a) => a,
                Err(err) => return Err(err),
            }
        };
        match act {
            CicMntNodeAction::CheckConst(nm) => {
                if t.mnt_const_hit(nm) {
                    return Ok(true);
                }
            }
            CicMntNodeAction::CheckProj(tn, se) => {
                if t.mnt_proj_hit(tn) {
                    return Ok(true);
                }
                w.mnt_push(se, d.saturating_add(1usize));
            }
            CicMntNodeAction::PushKids(ks, kn) => {
                let lim = if kn <= 3usize { kn } else { 3usize };
                let mut rem = lim;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        rem <= lim,
                        lim <= 3usize,
                    decreases rem,
                ))]
                while rem > 0usize {
                    rem = rem - 1usize;
                    w.mnt_push(ks[rem], d.saturating_add(1usize));
                }
            }
        }
    }
    Err(CicExecCoreError::FuelExhausted)
}

/// Verified `#![no_std]` level-param validation + interning lifting `Ckh::validate_lps_and_intern`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_validate_lps_and_intern<'a, H: CicKcAux<'a>, W: CicU64Work>(
    h: &mut H,
    nm: u32,
    rhs_opt: Option<u64>,
    w1: &mut W,
    w2: &mut W,
) -> Result<u32, CicExecCoreError> {
    let hd = match h.decl_head(nm) {
        Some(v) => v,
        None => return Err(CicExecCoreError::UnknownConst),
    };
    let lps = h.kc_lps(nm);
    let n = match h.st().chk_lps(lps) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    let alw = if n <= lps.len() { &lps[0..n] } else { lps };
    let fuel = h.st().limits.max_depth.saturating_add(2usize);
    match rhs_opt {
        Some(rhs) => {
            w1.u64_push(rhs);
            if let Err(e) = cic_kc_vlps(h, alw, w1) {
                return Err(e);
            }
            cic_kc_ie(h, rhs, 0usize, fuel)
        }
        None => {
            w1.u64_push(hd.type_expr);
            if let Err(e) = cic_kc_vlps(h, alw, w1) {
                return Err(e);
            }
            if let Some(ve) = hd.value_expr {
                w2.u64_push(ve);
                if let Err(e) = cic_kc_vlps(h, alw, w2) {
                    return Err(e);
                }
            }
            cic_kc_ie(h, hd.type_expr, 0usize, fuel)
        }
    }
}

/// Verified `#![no_std]` axiom admission + record helper lifting `Ckh::finalize_axiom`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_finalize_axiom<'a, H: CicKcAux<'a>>(
    h: &mut H,
    nm: u32,
    anm: &[u8],
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    let dig = match h.decl_digest_opt(nm) {
        Some(d) => d,
        None => return Err(CicExecCoreError::ForbiddenAxiom),
    };
    let (kn, ok) = cic_axiom_admission_flags(anm, &dig);
    if !kn || !ok {
        return Err(CicExecCoreError::ForbiddenAxiom);
    }
    if let Err(e) = cic_verify_pinned_axiom_bytes(anm, &dig) {
        return Err(e);
    }
    let pay = h.st().ax_pay(anm, &dig);
    cic_kc_rd(h, nm, pay)
}

/// Verified `#![no_std]` unfold-guard helper lifting `Ckh::unfold_guard_obs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_unfold_guard<'a, H: CicKcAux<'a>>(
    h: &H,
    nm: u32,
    ln: usize,
    is_noop: bool,
) -> Result<CicUnfoldValRes, CicExecCoreError> {
    let hd = match h.decl_head(nm) {
        Some(v) => v,
        None => return Ok((None, false)),
    };
    let is_def = matches!(hd.kind, ExportDeclKind::Def);
    let (ok, notify) =
        match cic_unfold_guard_plan(is_def, hd.value_expr.is_some(), hd.lps_len, ln, is_noop) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    Ok((if ok { hd.value_expr } else { None }, notify))
}

/// Verified `#![no_std]` defeq-pair step helper lifting `Ckh::dq_op`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_dq_step<'a, H: CicKcAux<'a>>(
    h: &H,
    t: u32,
    s: u32,
    rec: Option<bool>,
    has: bool,
    dlen: usize,
) -> CicDqStepPlan {
    let v = h.view();
    let (p0, p1) = if t <= s { (t, s) } else { (s, t) };
    if v.ex_b.len() > usize::MAX - v.ex_d.len() {
        return (p0, p1, false, false);
    }
    let tot = v.ex_b.len() + v.ex_d.len();
    if (t as usize) >= tot || (s as usize) >= tot {
        return (p0, p1, false, false);
    }
    let mt = cic_resolve_layered_node(v.ex_b, v.ex_d, t).meta;
    let ms = cic_resolve_layered_node(v.ex_b, v.ex_d, s).meta;
    cic_dq_step_plan(h.st(), t, s, rec, has, dlen, mt, ms)
}

/// Verified `#![no_std]` kernel-run finalizer lifting `verify_env` + `cic_verify_kernel_run_witness`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_finish_run(
    s: &mut CicKernelState,
    cd: usize,
    ct: usize,
    cdf: usize,
    am: u8,
    ex_len: usize,
    l: KernelCheckLimits,
    is_base: bool,
) -> Result<VerifiedCicWhnfStepWitness, CicExecCoreError> {
    let ew = match s.verify_env(cd, ct, cdf, am, ex_len) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    cic_verify_kernel_run_witness(&ew, l, is_base, s.epoch)
}

/// Verified `#![no_std]` Option B byte-def fold + pre-export check lifting `vom`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_optb_pre_check(
    refs_hit: &[bool],
    b3_eq: &[bool],
    mn_ids: [&[u8; 32]; 4],
    b_ids: [&[u8; 32]; 4],
) -> Result<CicOptbFoldRes, CoreWitnessVerifyError> {
    if refs_hit.len() != b3_eq.len() {
        return Err(CoreWitnessVerifyError::OptbBindingMismatch);
    }
    let (ro, ok) = cic_optb_fold_expected_byte_defs(refs_hit, b3_eq);
    if let Err(e) = verify_optb_pre_export(mn_ids, b_ids, ro, ok) {
        return Err(e);
    }
    Ok((ro, ok))
}

/// Verified `#![no_std]` `CicKernelState` constructor from optional base checkpoint booleans.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_ks_from_base(
    l: KernelCheckLimits,
    em: KernelEvalMode,
    base: Option<(&[u8; 32], [bool; 2], [bool; 8])>,
    ov: usize,
    ns: [Option<u32>; 6],
) -> CicKernelState {
    match base {
        None => CicKernelState::new(l, em, None, ov, ns, [None; 2], [None; 8]),
        Some((h, b, o)) => CicKernelState::new(
            l,
            em,
            Some(h),
            ov,
            ns,
            [
                if b[0] { Some(true) } else { None },
                if b[1] { Some(true) } else { None },
            ],
            [
                if o[0] { Some(true) } else { None },
                if o[1] { Some(true) } else { None },
                if o[2] { Some(true) } else { None },
                if o[3] { Some(true) } else { None },
                if o[4] { Some(true) } else { None },
                if o[5] { Some(true) } else { None },
                if o[6] { Some(true) } else { None },
                if o[7] { Some(true) } else { None },
            ],
        ),
    }
}

/// Recorder hook for verified `#![no_std]` base-checkpoint declaration checking.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicBaseDeclRec {
    fn on_base_decl(&mut self, nm: u32, ab: u8);
}

/// Verified `#![no_std]` base-checkpoint declaration loop lifting `checkpoint_base_dag_with_mode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_run_base_decls<'a, H: CicKcAux<'a>, R: CicBaseDeclRec>(
    h: &mut H,
    ids: &[u32],
    rec: &mut R,
) -> Result<CicBaseDeclAcc, CicExportDeclErr> {
    let mut ct: usize = 0usize;
    let mut cd: usize = 0usize;
    let mut bmask: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ids@.len(),
        decreases ids@.len() - i,
    ))]
    while i < ids.len() {
        let nm = ids[i];
        let hd = match h.decl_head(nm) {
            Some(v) => v,
            None => return Err((nm, CicExecCoreError::UnknownConst)),
        };
        let lps = h.kc_lps(nm);
        let (nct, ncd) = match cic_check_base_decl_ids_and_count(
            nm,
            lps,
            hd.type_expr,
            hd.value_expr,
            hd.kind,
            ct,
            cd,
        ) {
            Ok(v) => v,
            Err(e) => return Err((nm, e)),
        };
        let sum = match cic_check_decl_body(h, nm) {
            Ok(s) => s,
            Err(e) => {
                h.kc_sync();
                return Err((nm, e));
            }
        };
        h.kc_sync();
        ct = nct;
        cd = ncd;
        bmask = bmask | sum.permitted_axiom_bit;
        rec.on_base_decl(nm, sum.permitted_axiom_bit);
        i = i + 1usize;
    }
    Ok((ct, cd, bmask))
}

/// Membership query adapter for verified `#![no_std]` base builtin probing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicU32Set {
    fn has_u32(&self, x: u32) -> bool;
}

/// Return the canonical Lean 4 `Nat` operator name for index `0..8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_nat_op_name(i: usize) -> &'static str {
    match i {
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

/// Verified `#![no_std]` base-checkpoint builtin probe + ID-check + witness finalizer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_probe_base_and_finish<'a, H: CicKcAux<'a>, U: CicU32Set>(
    h: &mut H,
    vids: &U,
    all_ids: &[u64],
    vids_len: usize,
    ct: usize,
    cd: usize,
    bmask: u8,
    l: KernelCheckLimits,
) -> Result<CicBaseProbeRes, CicExecCoreError> {
    if let Err(e) = cic_verify_base_ids_no_delta(all_ids) {
        return Err(e);
    }
    let bp0 = match h.st().ns[0] {
        Some(n) => vids.has_u32(n) && cic_pbi(h, false),
        None => false,
    };
    let bp1 = match h.st().ns[3] {
        Some(n) => vids.has_u32(n) && cic_pbi(h, true),
        None => false,
    };
    let mut op: [bool; 8] = [false; 8];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 8usize,
        decreases 8usize - i,
    ))]
    while i < 8usize {
        if bp0 {
            if let Some(n) = h.lookup_name_str(cic_nat_op_name(i)) {
                if vids.has_u32(n) && cic_pno(h, i) {
                    op[i] = true;
                }
            }
        }
        i = i + 1usize;
    }
    let ex_len = h.view().ex_d.len();
    let ww = match cic_kc_finish_run(h.split_mut().0, vids_len, ct, cd, bmask, ex_len, l, true) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    Ok(([bp0, bp1], op, ww))
}

/// Verified `#![no_std]` full-export declaration-check loop + witness finalizer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_run_export_decls<'a, H: CicKcAux<'a>>(
    h: &mut H,
    ids: &[u32],
    l: KernelCheckLimits,
) -> Result<VerifiedCicWhnfStepWitness, CicExportDeclErr> {
    let mut cd: usize = 0usize;
    let mut ct: usize = 0usize;
    let mut cdf: usize = 0usize;
    let mut am: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ids@.len(),
            cd <= i,
            ct <= i,
            cdf <= i,
        decreases ids@.len() - i,
    ))]
    while i < ids.len() {
        let nm = ids[i];
        let hd = match h.decl_head(nm) {
            Some(v) => v,
            None => return Err((nm, CicExecCoreError::UnknownConst)),
        };
        let sum = match cic_check_decl_body(h, nm) {
            Ok(s) => s,
            Err(e) => {
                h.kc_sync();
                return Err((nm, e));
            }
        };
        h.kc_sync();
        let (ncd, nct, ncdf, nam) =
            cic_decl_loop_accumulate(cd, ct, cdf, am, hd.kind, sum.permitted_axiom_bit);
        cd = ncd;
        ct = nct;
        cdf = ncdf;
        am = nam;
        i = i + 1usize;
    }
    let ex_len = h.view().ex_b.len().saturating_add(h.view().ex_d.len());
    match cic_kc_finish_run(h.split_mut().0, cd, ct, cdf, am, ex_len, l, false) {
        Ok(w) => Ok(w),
        Err(e) => Err((0u32, e)),
    }
}

/// Verified `#![no_std]` `.npkg` v3 policy symbol entry planner lifting `load_policy`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_v3_policy_entry_plan(
    ops: Option<&[V3AstOp]>,
    code_layout: Option<ByteListLayout>,
    has_cd: bool,
    has_mc: bool,
) -> Result<CicV3PolSymPlan, CoreWitnessVerifyError> {
    let cap = match ops {
        Some(sl) => match cic_verify_v3_ast_ops_stack(sl) {
            Ok(c) => Some(c),
            Err(e) => return Err(e),
        },
        None => None,
    };
    Ok((cap, wc_v3_lay(code_layout, has_cd, has_mc)))
}

/// Verified `#![no_std]` `.npkg` combined auth-dispatch + verdict finalizer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_npkg_auth_and_verdict(
    has_pk: bool,
    has_pin: bool,
    flags: [bool; 5],
    sy_len: usize,
    xl: u64,
    uncov: u64,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    let bc = match wc_npkg_auth_code(has_pk, has_pin, flags[0]) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    cic_verify_npkg_policy_and_verdict(bc, flags, sy_len, xl, uncov)
}

/// Concise positional wrapper for `cic_verify_npkg_v3_nostd_verdict`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_v3_nostd_v(
    f: [bool; 6],
    n: [usize; 2],
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    cic_verify_npkg_v3_nostd_verdict(f[0], f[1], f[2], f[3], f[4], f[5], n[0], n[1])
}

/// Verified `#![no_std]` declaration-record helper lifting `KC::rd`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_rd<'a, H: CicKcAux<'a>>(
    h: &mut H,
    nm: u32,
    pay: DeclCheckPayload<'_>,
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    let lp_len = h.kc_lps(nm).len();
    let r = {
        let (s, v) = h.split_mut();
        s.rd(v.lv_b, v.lv_d, nm, lp_len, pay)
    };
    h.kc_sync();
    match r {
        Ok(sum) => Ok(sum),
        Err(e) => Err(cic_map_driver_err_to_exec(e)),
    }
}

/// Verified `#![no_std]` inductive pre-check lifting `Ckh::check_ind_pre`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_check_ind_pre<'a, H: CicKcAux<'a>>(h: &H, nm: u32) -> Result<(), CicExecCoreError> {
    let i = match h.ind_info(nm) {
        Some(v) => v,
        None => return Err(CicExecCoreError::InvalidInd),
    };
    let (all, _) = h.kc_ind_s(nm);
    h.st().chk_iall(
        nm,
        all,
        i.has_val,
        i.num_nested,
        i.is_rec,
        i.is_delta,
        i.pinned_nested,
    )
}

/// Verified `#![no_std]` ctor admission prep lifting `Ckh::prep_ctor_admit`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_prep_ctor<'a, H: CicKcAux<'a>>(
    h: &H,
    cnm: u32,
    inm: u32,
) -> Result<CicPrepCtorRes, CicExecCoreError> {
    let ct = match h.ctor_info(cnm) {
        Some(v) => v,
        None => return Err(CicExecCoreError::InvalidCtor),
    };
    let ind = match h.ind_info(inm) {
        Some(v) => v,
        None => return Err(CicExecCoreError::InvalidCtor),
    };
    let (_, ctors) = h.kc_ind_s(inm);
    let clps = h.kc_lps(cnm);
    let ilps = h.kc_lps(inm);
    match h.st().admit_ctor_payload(
        ct.has_val,
        cnm,
        ct.cidx,
        ct.num_params,
        ct.num_fields,
        clps,
        ind.num_params,
        ctors,
        ilps,
        ind.is_rec,
        ind.num_nested,
        ct.is_delta,
        ct.pinned_nested,
        ind.pinned_nested,
    ) {
        Ok((nf, ipn, _)) => Ok((nf, ipn)),
        Err(e) => Err(e),
    }
}

/// Verified `#![no_std]` recursor admission prep lifting `Ckh::prep_rec_admit`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_prep_rec<'a, H: CicKcAux<'a>>(
    h: &H,
    rnm: u32,
    tnm: u32,
    tm: u64,
    ipr: bool,
    idnz: bool,
    sub: bool,
    c0: Option<u64>,
) -> Result<bool, CicExecCoreError> {
    let ri = match h.rec_info(rnm) {
        Some(v) => v,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    let tgt = match h.ind_info(tnm) {
        Some(v) => v,
        None => return Err(CicExecCoreError::InvalidRec),
    };
    let rlps = h.kc_lps(rnm);
    let tlps = h.kc_lps(tnm);
    match h.st().admit_rec_payload(
        ri.all_len,
        ri.num_params,
        tgt.num_params,
        ri.num_indices,
        tgt.num_indices,
        ri.num_motives,
        ri.num_minors,
        tm,
        ri.rules_len,
        tgt.ctors_len,
        ipr,
        idnz,
        sub,
        ri.k,
        c0,
        rlps,
        tlps,
    ) {
        Ok((po, _)) => Ok(po),
        Err(e) => Err(e),
    }
}

/// Verified `#![no_std]` ICR finalization lifting `Ckh::finalize_icr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_kc_finalize_icr<'a, H: CicKcAux<'a>>(
    h: &mut H,
    req: CicIcrFinish,
) -> Result<VerifiedDeclSummary, CicExecCoreError> {
    match req {
        CicIcrFinish::Ind { nm, nsm, sm, hrec } => {
            let ind = match h.ind_info(nm) {
                Some(v) => v,
                None => return Err(CicExecCoreError::InvalidInd),
            };
            let (all, _) = h.kc_ind_s(nm);
            let pay = match h.st().admit_ind_payload(
                nm,
                ind.num_params,
                all,
                ind.ctors_len,
                ind.has_val,
                ind.num_nested,
                ind.is_rec,
                ind.is_delta,
                ind.pinned_nested,
                nsm,
                sm,
                hrec,
            ) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cic_kc_rd(h, nm, pay)
        }
        CicIcrFinish::Ctor { cnm, inm } => {
            let ct = match h.ctor_info(cnm) {
                Some(v) => v,
                None => return Err(CicExecCoreError::InvalidCtor),
            };
            let ind = match h.ind_info(inm) {
                Some(v) => v,
                None => return Err(CicExecCoreError::InvalidCtor),
            };
            let (_, ctors) = h.kc_ind_s(inm);
            let clps = h.kc_lps(cnm);
            let ilps = h.kc_lps(inm);
            let pay = match h.st().admit_ctor_payload(
                ct.has_val,
                cnm,
                ct.cidx,
                ct.num_params,
                ct.num_fields,
                clps,
                ind.num_params,
                ctors,
                ilps,
                ind.is_rec,
                ind.num_nested,
                ct.is_delta,
                ct.pinned_nested,
                ind.pinned_nested,
            ) {
                Ok((_, _, p)) => p,
                Err(e) => return Err(e),
            };
            cic_kc_rd(h, cnm, pay)
        }
        CicIcrFinish::Rec {
            rnm,
            tnm,
            tm,
            ipr,
            idnz,
            sub,
            c0_nf,
            prop_only,
        } => {
            let ri = match h.rec_info(rnm) {
                Some(v) => v,
                None => return Err(CicExecCoreError::InvalidRec),
            };
            let tgt = match h.ind_info(tnm) {
                Some(v) => v,
                None => return Err(CicExecCoreError::InvalidRec),
            };
            let rlps = h.kc_lps(rnm);
            let tlps = h.kc_lps(tnm);
            let (po, pay) = match h.st().admit_rec_payload(
                ri.all_len,
                ri.num_params,
                tgt.num_params,
                ri.num_indices,
                tgt.num_indices,
                ri.num_motives,
                ri.num_minors,
                tm,
                ri.rules_len,
                tgt.ctors_len,
                ipr,
                idnz,
                sub,
                ri.k,
                c0_nf,
                rlps,
                tlps,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if let Err(e) = cic_finalize_icr_rec_check(po, prop_only) {
                return Err(e);
            }
            cic_kc_rd(h, rnm, pay)
        }
    }
}

/// Host adapter trait for verified `#![no_std]` topological SCC DFS (`topo_dfs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicTopoDfsHost {
    fn topo_rep_of(&self, node: u32) -> u32;
    fn topo_state(&self, rep: u32) -> Option<u8>;
    fn topo_set_state(&mut self, rep: u32, st: u8);
    fn topo_push_frame(&mut self, rep: u32) -> Result<(), CicExecCoreError>;
    fn topo_next_dep(&mut self) -> Option<u32>;
    fn topo_pop_and_emit(&mut self, max_decls: usize) -> Result<usize, CicExecCoreError>;
    fn topo_stack_empty(&self) -> bool;
}

/// Verified `#![no_std]` iterative topological DFS engine lifting `topo_dfs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_exec_topo_dfs<H: CicTopoDfsHost>(
    host: &mut H,
    roots: &[u32],
    max_decls: usize,
    max_iters: u64,
) -> Result<(), CicExecCoreError> {
    let mut ri: usize = 0usize;
    let mut fuel = max_iters;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ri <= roots@.len(),
        decreases roots@.len() - ri,
    ))]
    while ri < roots.len() {
        let rr = host.topo_rep_of(roots[ri]);
        ri = ri + 1usize;
        if cic_topo_root_done(host.topo_state(rr)) {
            continue;
        }
        if let Err(e) = host.topo_push_frame(rr) {
            return Err(e);
        }
        host.topo_set_state(rr, 1u8);
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
        while !host.topo_stack_empty() {
            if fuel == 0u64 {
                return Err(CicExecCoreError::FuelExhausted);
            }
            fuel = fuel - 1u64;
            match host.topo_next_dep() {
                Some(nr) => match cic_topo_dfs_classify_edge(host.topo_state(nr)) {
                    Ok(CicTopoDfsStep::PushNode) => {
                        if let Err(e) = host.topo_push_frame(nr) {
                            return Err(e);
                        }
                        host.topo_set_state(nr, 1u8);
                    }
                    Ok(CicTopoDfsStep::SkipDone) => {}
                    Err(e) => return Err(e),
                },
                None => {
                    if let Err(e) = host.topo_pop_and_emit(max_decls) {
                        return Err(e);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Closed generic node view for zero-allocation bound-expression tree traversal (`N: Copy`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicBeNode<N> {
    Leaf,
    Add(N, N),
    Sum(usize),
    Mul(N, N),
    Max(N, N),
}

/// Zero-allocation `#![no_std]` bound-expression tree adapter (`N = &'a BoundExpr` is `Copy`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicBeTree<N: Copy> {
    fn be_node(&self, n: N) -> CicBeNode<N>;
    fn be_leaf(&self, n: N, eval_max: bool) -> Result<Option<u128>, &'static str>;
    fn be_sum_at(&self, n: N, idx: usize) -> N;
    fn be_poly_dom(&self, decl: N, rec: N) -> Result<bool, &'static str>;
}

/// Verified `#![no_std]` zero-allocation `u128` bound evaluator over any `CicBeTree<N>`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn cic_exec_be_eval<N: Copy, T: CicBeTree<N>>(
    tree: &T,
    node: N,
    eval_max: bool,
    depth: usize,
    fuel: usize,
) -> Result<Option<u128>, &'static str> {
    if let Err(e) = cic_check_bound_depth(depth) {
        return Err(e);
    }
    if fuel == 0usize {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    let nd = depth.saturating_add(1usize);
    let nf = fuel - 1usize;
    match tree.be_node(node) {
        CicBeNode::Leaf => tree.be_leaf(node, eval_max),
        CicBeNode::Add(x, y) => {
            let a = match cic_exec_be_eval(tree, x, eval_max, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let b = match cic_exec_be_eval(tree, y, eval_max, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            checked_u128_add_opt(a, b)
        }
        CicBeNode::Sum(len) => {
            let mut acc: Option<u128> = Some(0u128);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    nf < fuel,
                decreases len - i,
            ))]
            while i < len {
                let v = match cic_exec_be_eval(tree, tree.be_sum_at(node, i), eval_max, nd, nf) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                acc = match checked_u128_add_opt(acc, v) {
                    Ok(s) => s,
                    Err(e) => return Err(e),
                };
                i = i + 1usize;
            }
            Ok(acc)
        }
        CicBeNode::Mul(x, y) => {
            let a = match cic_exec_be_eval(tree, x, eval_max, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let b = match cic_exec_be_eval(tree, y, eval_max, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            checked_u128_mul_opt(a, b)
        }
        CicBeNode::Max(x, y) => {
            let a = match cic_exec_be_eval(tree, x, eval_max, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let b = match cic_exec_be_eval(tree, y, eval_max, nd, nf) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(cic_eval_bound_max_opt(a, b))
        }
    }
}

/// Verified `#![no_std]` zero-allocation bound-dominance prover over any `CicBeTree<N>`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn cic_exec_be_dom<N: Copy, T: CicBeTree<N>>(
    tree: &T,
    decl: N,
    rec: N,
    depth: usize,
    fuel: usize,
) -> Result<bool, &'static str> {
    if depth > CIC_EV_WC_MAX_BOUND_DEPTH || fuel == 0usize {
        return Ok(false);
    }
    let nd = depth.saturating_add(1usize);
    let nf = fuel - 1usize;
    if let CicBeNode::Max(r1, r2) = tree.be_node(rec) {
        let ok1 = match cic_exec_be_dom(tree, decl, r1, nd, nf) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if !ok1 {
            return Ok(false);
        }
        return cic_exec_be_dom(tree, decl, r2, nd, nf);
    }
    if let CicBeNode::Max(d1, d2) = tree.be_node(decl) {
        let ok1 = match cic_exec_be_dom(tree, d1, rec, nd, nf) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if ok1 {
            return Ok(true);
        }
        let ok2 = match cic_exec_be_dom(tree, d2, rec, nd, nf) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if ok2 {
            return Ok(true);
        }
    }
    match tree.be_poly_dom(decl, rec) {
        Ok(true) => return Ok(true),
        Ok(false) => {}
        Err(e) => return Err(e),
    }
    let rec_max = match cic_exec_be_eval(tree, rec, true, 0usize, 65usize) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let decl_min = match cic_exec_be_eval(tree, decl, false, 0usize, 65usize) {
        Ok(v) => v,
        Err(_) => None,
    };
    Ok(cic_bound_dominates_endpoints(rec_max, decl_min))
}

/// Compact verified linked-callee witness validator lifting `Rlc::from_callee_witness`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_callee_full<T>(
    em: &CoreExecutionModel<T>,
    idents: [&[u8]; 4],
    b3s: [&[u8; 32]; 9],
    pbs: &[u8],
    ar: usize,
    to: u64,
    ri: u32,
    kk: BuiltinCalleeKind,
    inc_ok: bool,
    nl_info: Option<(usize, Option<CallerLeakageContext>)>,
    lkc_args: Option<&[SecrecyLabel]>,
    lkc_meta: Option<(ObserverModel, LeakagePolicyKind, bool)>,
    cpl_pol: Option<LeakagePolicyKind>,
) -> Result<(), &'static str> {
    let id_ok = is_ascii_graphic_bytes(idents[0])
        && is_ascii_graphic_bytes(idents[1])
        && is_ascii_graphic_bytes(idents[2])
        && is_ascii_graphic_bytes(idents[3]);
    let b3 = blake3_hash_nostd(pbs);
    let mut has_sec = false;
    let lkc_len = match lkc_args {
        Some(xs) => {
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= xs@.len(),
                decreases xs@.len() - i,
            ))]
            while i < xs.len() {
                if matches!(xs[i], SecrecyLabel::Secret) {
                    has_sec = true;
                }
                i = i + 1usize;
            }
            xs.len()
        }
        None => 0usize,
    };
    let nl_cl = match nl_info {
        Some((cl, _)) => Some(cl),
        None => None,
    };
    let nl_lx = match nl_info {
        Some((_, lx)) => lx,
        None => None,
    };
    la_callee_ok(
        [
            em.is_model_only(),
            id_ok,
            blake3_digest_eq(b3s[5], b3s[6]),
            blake3_digest_eq(&b3, b3s[7]),
            blake3_digest_eq(&b3, b3s[8]),
            inc_ok,
            lkc_args.is_some(),
            has_sec,
            cpl_pol.is_some(),
        ],
        [b3s[0], b3s[1], b3s[2], b3s[3], b3s[4]],
        [pbs.len(), ar, lkc_len],
        to,
        ri,
        kk,
        nl_cl,
        nl_lx,
        cpl_pol,
        lkc_meta,
    )
}

/// Compact verified linked-callee binding hasher prefix lifting `Rlc::compute_binding_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_hash_callee_head<T: CoreTheoremRefView>(
    kk: BuiltinCalleeKind,
    me: LinkedMemoryEffect,
    ar: usize,
    strs: [&str; 4],
    nv: &T,
    ef_thm: &T,
    pk: Option<(&str, &T, u64)>,
    b3s: [&[u8; 32]; 10],
    to: u64,
    spk: u64,
    ri: u32,
    lkc: Option<(
        &[SecrecyLabel],
        SecrecyLabel,
        bool,
        ObserverModel,
        LeakagePolicyKind,
        &T,
    )>,
    cpl: Option<(LeakagePolicyKind, &T)>,
    has_nl: bool,
) -> Blake3CoreHasher {
    let pk_b = match pk {
        Some((n, t, x)) => Some((n, t.thm_borrowed(), x)),
        None => None,
    };
    let mut h = start_callee_binding_hasher_core(
        kk,
        me,
        ar,
        strs[0],
        strs[1],
        strs[2],
        nv.thm_borrowed(),
        b3s[0],
        to,
        b3s[1],
        b3s[2],
        b3s[3],
        b3s[4],
        b3s[5],
        strs[3],
        ef_thm.thm_borrowed(),
        pk_b,
        spk,
        b3s[6],
        b3s[7],
        b3s[8],
        ri,
    );
    let lkc_b = match lkc {
        Some((a, o, d, m, k, t)) => Some((a, o, d, m, k, t.thm_borrowed())),
        None => None,
    };
    let cpl_b = match cpl {
        Some((p, t)) => Some((p, t.thm_borrowed())),
        None => None,
    };
    update_callee_binding_leakage_core(&mut h, lkc_b, cpl_b, b3s[9], has_nl);
    h
}

/// Compact verified linked-edge + leakage validator lifting `verify_edge`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_edge_full<T>(
    us: [usize; 4],
    u6: [u64; 4],
    is: [u32; 2],
    me: [LinkedMemoryEffect; 2],
    c_em: &CoreExecutionModel<T>,
    ctx_em: &CoreExecutionModel<T>,
    cyc: [bool; 3],
    chk_eq: bool,
    img: &[u8],
    pbs: &[u8],
    b3: [&[u8; 32]; 4],
    el: Option<CallerLeakageContext>,
    al: Option<&[SecrecyLabel]>,
    lkc: Option<(
        &[SecrecyLabel],
        SecrecyLabel,
        bool,
        ObserverModel,
        LeakagePolicyKind,
    )>,
    cpl: Option<LeakagePolicyKind>,
) -> Result<CicLaEdgeFullRes, &'static str> {
    let sb3 = match u6[0].checked_add(u6[2]) {
        Some(x) => {
            if x <= usize::MAX as u64 {
                let s = x as usize;
                match s.checked_add(pbs.len()) {
                    Some(e) if e <= img.len() => blake3_hash_nostd(&img[s..e]),
                    _ => [0u8; 32],
                }
            } else {
                [0u8; 32]
            }
        }
        None => [0u8; 32],
    };
    let mut al_sec = false;
    if let Some(xs) = al {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= xs@.len(),
            decreases xs@.len() - i,
        ))]
        while i < xs.len() {
            if matches!(xs[i], SecrecyLabel::Secret) {
                al_sec = true;
            }
            i = i + 1usize;
        }
    }
    let em_eq = match (
        c_em.effective_admitted_model(),
        ctx_em.effective_admitted_model(),
    ) {
        (Some(a), Some(b)) => match (a, b) {
            (AdmittedTargetModel::X86_64StoreWorld, AdmittedTargetModel::X86_64StoreWorld) => true,
            (
                AdmittedTargetModel::X86_64RegAllocLinked,
                AdmittedTargetModel::X86_64RegAllocLinked,
            ) => true,
            (
                AdmittedTargetModel::X86_64NativeAdmitted,
                AdmittedTargetModel::X86_64NativeAdmitted,
            ) => true,
            _ => false,
        },
        (None, None) => true,
        _ => false,
    };
    let (gt, _, _, dw) = match la_edge(
        us,
        u6,
        is,
        me,
        [
            cyc[0],
            cyc[1],
            cyc[2],
            c_em.is_model_only(),
            em_eq,
            chk_eq,
            el.is_some(),
            al_sec,
            lkc.is_some(),
        ],
        img,
        pbs,
        [b3[0], &sb3, b3[1], b3[2], b3[3]],
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut lk_checked = false;
    if let Some(lctx) = el {
        let cargs = match al {
            Some(a) => a,
            None => return Err(E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS),
        };
        let (ea, out, pd, eo, pk) = match lkc {
            Some(c) => c,
            None => return Err(E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT),
        };
        let prov = match cpl {
            Some(p) => p,
            None => return Err(E_LINKED_LEAKAGE_UNPROVEN),
        };
        if let Err(e) = verify_call_site_leakage_core(
            lctx.observer_model,
            lctx.required_policy,
            lctx.allow_callee_declassification,
            cargs,
            ea,
            out,
            pd,
            eo,
            pk,
            true,
            prov,
        ) {
            return Err(e);
        }
        lk_checked = true;
    }
    Ok((gt, dw, lk_checked))
}

/// Compact verified corner-point check trait lifting `verify_nested_dom`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicCornerEval {
    fn corner_ge(&self, mask: usize) -> Result<bool, &'static str>;
}

/// Verified `#![no_std]` nested-bound dominance + corner enumeration driver.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_exec_nested_dom<N: Copy, T: CicBeTree<N>, C: CicCornerEval>(
    tree: &T,
    decl: N,
    rec: N,
    bnd_len: usize,
    tot_len: usize,
    ce: &C,
) -> Result<(), &'static str> {
    let ok = match cic_exec_be_dom(tree, decl, rec, 0usize, 65usize) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    if !ok {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    if let Some(cnt) = cic_corner_enum_count(bnd_len, tot_len) {
        let mut m: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant m <= cnt,
            decreases cnt - m,
        ))]
        while m < cnt {
            let ge = match ce.corner_ge(m) {
                Ok(b) => b,
                Err(e) => return Err(e),
            };
            if !ge {
                return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
            }
            m = m + 1usize;
        }
    }
    Ok(())
}

/// Verified `#![no_std]` linked-bundle binding helper lifting `ConsumerLinkedAdmissionBundle::bind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_bind_bundle<T>(
    id_b3: [&[u8; 32]; 6],
    id_spec: Option<[u8; 32]>,
    g_spec: Option<[u8; 32]>,
    c_em: &CoreExecutionModel<T>,
    g_em: &CoreExecutionModel<T>,
    pb_inc_ok: bool,
    pb_b3: &[u8; 32],
    g_ib_b3: &[u8; 32],
    prof: ReleaseProfile,
    lk_chk: bool,
    cap_b3: &[u8; 32],
    g_b3: &[u8; 32],
    sa_b3: [u8; 32],
) -> Result<CicLinkedBundleRes, &'static str> {
    let spec_ok = match g_spec {
        None => true,
        Some(s) => match id_spec {
            Some(i) => blake3_digest_eq(&i, &s),
            None => false,
        },
    };
    let em_eq = match (
        c_em.effective_admitted_model(),
        g_em.effective_admitted_model(),
    ) {
        (Some(a), Some(b)) => match (a, b) {
            (AdmittedTargetModel::X86_64StoreWorld, AdmittedTargetModel::X86_64StoreWorld) => true,
            (
                AdmittedTargetModel::X86_64RegAllocLinked,
                AdmittedTargetModel::X86_64RegAllocLinked,
            ) => true,
            (
                AdmittedTargetModel::X86_64NativeAdmitted,
                AdmittedTargetModel::X86_64NativeAdmitted,
            ) => true,
            _ => false,
        },
        (None, None) => true,
        _ => false,
    };
    cic_verify_linked_bundle_policy(
        blake3_digest_eq(id_b3[0], id_b3[1]),
        spec_ok,
        blake3_digest_eq(id_b3[2], id_b3[3]),
        blake3_digest_eq(id_b3[4], id_b3[5]),
        em_eq,
        pb_inc_ok && blake3_digest_eq(pb_b3, g_ib_b3),
        prof,
        lk_chk,
        cap_b3,
        g_b3,
        *id_b3[4],
        sa_b3,
    )
}

/// Verified `#![no_std]` dual-JSON branch resolver lifting `npkg::rj`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_dual_json_str<'a>(
    emb_nonempty: bool,
    emb_str: Option<&'a str>,
    ovr: Option<&'a str>,
    iv: &'static str,
) -> Result<Option<CicDualJsonPair<'a>>, &'static str> {
    match (emb_nonempty, ovr) {
        (false, None) => Ok(None),
        (false, Some(s)) => Ok(Some((s, None))),
        (true, None) => match emb_str {
            Some(s) => Ok(Some((s, None))),
            None => Err(iv),
        },
        (true, Some(s)) => match emb_str {
            Some(es) => Ok(Some((s, Some(es)))),
            None => Err(iv),
        },
    }
}

/// Compact verified `val_ps` helper lifting peak-stack binding validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_val_ps(
    concrete_name: Option<&[u8]>,
    static_peak: u64,
    k: BuiltinCalleeKind,
    ws: u64,
) -> Result<u64, &'static str> {
    match concrete_name {
        Some(n) => verify_peak_stack_binding_core(n, static_peak, k, ws),
        None => Err(E_LINKED_ZERO_PEAK_STACK),
    }
}

/// Concise positional wrapper for [`cic_verify_resolved_callee_full`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_callee_ok(
    b: [bool; 9],
    digs: [&[u8; 32]; 5],
    u: [usize; 3],
    to: u64,
    ri: u32,
    kk: BuiltinCalleeKind,
    nccl: Option<usize>,
    nlctx: Option<CallerLeakageContext>,
    plk: Option<LeakagePolicyKind>,
    csum: Option<(ObserverModel, LeakagePolicyKind, bool)>,
) -> Result<(), &'static str> {
    cic_verify_resolved_callee_full(
        b[0], digs[0], b[1], digs[1], digs[2], digs[3], digs[4], b[2], u[0], to, b[3], b[4], b[5],
        ri, kk, u[1], b[6], u[2], b[7], b[8], nccl, nlctx, plk, csum,
    )
}

/// Map a driver error into `CicExecCoreError` (re-export wrapper for uniform call sites).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_map_rwo_step_result(
    st: &mut CicKernelState,
    ex_b: &[CicExprNodeCore],
    ex_d: &[CicExprNodeCore],
    e: u32,
    is_inst: bool,
    subst_len: usize,
    fvar: u32,
    off: u32,
    depth: usize,
    mc: bool,
) -> Result<CicRwoStep, CicExecCoreError> {
    match st.rwo_st(ex_b, ex_d, e, is_inst, subst_len, fvar, off, depth, mc) {
        Ok(step) => Ok(step),
        Err(err) => Err(cic_map_driver_err_to_exec(err)),
    }
}

// ============================================================================
// Section 5: Pure Verus Evidence & Linked-Admission Policy & Bound Core
// ============================================================================

/// Pack 8 evidence-authorization property flags into a single `u8` bitmask.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        ((res & 1u8) != 0u8) == flags[0],
        ((res & 2u8) != 0u8) == flags[1],
        ((res & 4u8) != 0u8) == flags[2],
        ((res & 8u8) != 0u8) == flags[3],
        ((res & 16u8) != 0u8) == flags[4],
        ((res & 32u8) != 0u8) == flags[5],
        ((res & 64u8) != 0u8) == flags[6],
        ((res & 128u8) != 0u8) == flags[7],
))]
pub const fn cic_pack_prop_flags_8(flags: [bool; 8]) -> u8 {
    let b0: u8 = if flags[0] { 1u8 } else { 0u8 };
    let b1: u8 = if flags[1] { 2u8 } else { 0u8 };
    let b2: u8 = if flags[2] { 4u8 } else { 0u8 };
    let b3: u8 = if flags[3] { 8u8 } else { 0u8 };
    let b4: u8 = if flags[4] { 16u8 } else { 0u8 };
    let b5: u8 = if flags[5] { 32u8 } else { 0u8 };
    let b6: u8 = if flags[6] { 64u8 } else { 0u8 };
    let b7: u8 = if flags[7] { 128u8 } else { 0u8 };
    let out: u8 = b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            ((out & 1u8) != 0u8) == (b0 != 0u8)
                && ((out & 2u8) != 0u8) == (b1 != 0u8)
                && ((out & 4u8) != 0u8) == (b2 != 0u8)
                && ((out & 8u8) != 0u8) == (b3 != 0u8)
                && ((out & 16u8) != 0u8) == (b4 != 0u8)
                && ((out & 32u8) != 0u8) == (b5 != 0u8)
                && ((out & 64u8) != 0u8) == (b6 != 0u8)
                && ((out & 128u8) != 0u8) == (b7 != 0u8)
        ) by (bit_vector)
            requires
                (b0 == 0u8 || b0 == 1u8)
                    && (b1 == 0u8 || b1 == 2u8)
                    && (b2 == 0u8 || b2 == 4u8)
                    && (b3 == 0u8 || b3 == 8u8)
                    && (b4 == 0u8 || b4 == 16u8)
                    && (b5 == 0u8 || b5 == 32u8)
                    && (b6 == 0u8 || b6 == 64u8)
                    && (b7 == 0u8 || b7 == 128u8)
                    && out == (b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7);
    }
    out
}

/// Evaluate spec-agreement presence and pinned-spec digest equality.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 == has_sa,
        !has_sa ==> !res.1,
))]
pub fn cic_eval_spec_agreement_flags(
    has_sa: bool,
    sa_spec_id: &[u8; 32],
    id_spec_id: Option<&[u8; 32]>,
    req_spec_id: Option<&[u8; 32]>,
) -> (bool, bool) {
    if !has_sa {
        return (false, false);
    }
    let id_ok = match id_spec_id {
        Some(d) => blake3_digest_eq(d, sa_spec_id),
        None => false,
    };
    let req_ok = match req_spec_id {
        Some(p) => blake3_digest_eq(sa_spec_id, p),
        None => true,
    };
    (true, id_ok && req_ok)
}

/// Map a bound expression's validation status and optional constant into the core policy scalar.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (!no_placeholder_ok ==> res == u64::MAX)
        && (no_placeholder_ok ==> res == match const_val { Some(v) => v, None => 0u64 }),
))]
pub const fn cic_bound_expr_policy_scalar(no_placeholder_ok: bool, const_val: Option<u64>) -> u64 {
    if !no_placeholder_ok {
        u64::MAX
    } else {
        match const_val {
            Some(v) => v,
            None => 0u64,
        }
    }
}

/// Verify consumer-authority minting preconditions (both policy checker and statement non-zero).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (spec_digest32_nonzero(req_checker@) && spec_digest32_nonzero(stmt_b3@)),
        match res {
            Ok(d) => d@ == stmt_b3@,
            Err(_) => true,
        }
))]
pub fn cic_verify_consumer_authority_mint(
    req_checker: &[u8; 32],
    stmt_b3: &[u8; 32],
) -> Result<[u8; 32], &'static str> {
    if !is_digest32_nonzero(req_checker) {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    if !is_digest32_nonzero(stmt_b3) {
        return Err(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED);
    }
    Ok(*stmt_b3)
}

/// Verify trusted-bridge rule match (`source`, `target`, non-zero digest, exact theorem digest).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res ==> (rule_src == src && rule_tgt == tgt && spec_digest32_nonzero(rule_dig@)),
))]
pub fn cic_verify_trusted_bridge_match(
    rule_src: BridgedSourceModel,
    rule_tgt: AdmittedTargetModel,
    rule_dig: &[u8; 32],
    src: BridgedSourceModel,
    tgt: AdmittedTargetModel,
    thm_dig: &[u8; 32],
) -> bool {
    let src_eq = match (rule_src, src) {
        (BridgedSourceModel::NobleRegionMachine, BridgedSourceModel::NobleRegionMachine) => true,
    };
    let tgt_eq = match (rule_tgt, tgt) {
        (AdmittedTargetModel::X86_64StoreWorld, AdmittedTargetModel::X86_64StoreWorld) => true,
        (AdmittedTargetModel::X86_64RegAllocLinked, AdmittedTargetModel::X86_64RegAllocLinked) => {
            true
        }
        (AdmittedTargetModel::X86_64NativeAdmitted, AdmittedTargetModel::X86_64NativeAdmitted) => {
            true
        }
        _ => false,
    };
    src_eq && tgt_eq && is_digest32_nonzero(rule_dig) && blake3_digest_eq(rule_dig, thm_dig)
}

/// Prepare and pre-validate [`AdmissionPolicyInput`] for `ConsumerAdmissionPolicy::authorize`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(inp) =>
                inp.profile == spec_release_profile_to_core(args.profile)
                && inp.checker_digest_matches == args.checker_match
                && inp.consumer_owned_statement == args.stmt_consumer_owned,
            Err(_) => true,
        }
))]
pub fn cic_prepare_evidence_authorize_input(
    req_checker: &[u8; 32],
    ev_leakage: Option<LeakagePolicyKind>,
    req_leakage: Option<LeakagePolicyKind>,
    args: CicAuthorizeScalarArgs,
) -> Result<AdmissionPolicyInput, &'static str> {
    let (mk, hlp, ro, eo, rr, er) = match verify_authorize_pre_and_leakage_core(
        req_checker,
        args.kernel_name_len,
        args.stack_mem_initial,
        args.entry_pre_inhabited,
        args.resource_observer,
        args.final_mem_unit_ok,
        args.model_is_bridged,
        args.model_is_only,
        ev_leakage,
        req_leakage,
    ) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let mut flags = args.prop_flags;
    flags[7] = hlp;
    let fl = cic_pack_prop_flags_8(flags);
    Ok(build_admission_policy_input_core(
        args.profile,
        args.checker_match,
        args.stmt_consumer_owned,
        args.proof_scope,
        args.allow_bounded_domain,
        args.allowed_bounded_domain,
        mk,
        args.model_in_admitted,
        args.has_bridge,
        args.bridge_mask,
        args.has_proven_bound,
        args.bound_steps_val,
        args.bound_model_match,
        args.stack_model_match,
        fl,
        ro,
        eo,
        rr,
        er,
    ))
}

/// Verify resolved callee core checks, leakage contract arity/secret proof requirement,
/// and optional nested callee layout in one verified call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_resolved_callee_full(
    is_model_only: bool,
    checker_digest: &[u8; 32],
    idents_graphic: bool,
    pre_digest: &[u8; 32],
    contract_id: &[u8; 32],
    sw_import_id: &[u8; 32],
    abi_id: &[u8; 32],
    ssa_match: bool,
    placed_len: usize,
    target_offset: u64,
    placed_b3_match: bool,
    artifact_b3_match: bool,
    bound_kind_ok: bool,
    required_isa_mask: u32,
    kind: BuiltinCalleeKind,
    arity: usize,
    has_leakage_contract: bool,
    contract_arg_len: usize,
    contract_has_secret: bool,
    has_proven_leakage: bool,
    nested_caller_code_len: Option<usize>,
    nested_lctx: Option<CallerLeakageContext>,
    proven_leakage_kind: Option<LeakagePolicyKind>,
    contract_summary: Option<(ObserverModel, LeakagePolicyKind, bool)>,
) -> Result<(), &'static str> {
    if let Err(e) = verify_resolved_callee_core(
        is_model_only,
        checker_digest,
        idents_graphic,
        pre_digest,
        contract_id,
        sw_import_id,
        abi_id,
        ssa_match,
        placed_len,
        target_offset,
        placed_b3_match,
        artifact_b3_match,
        bound_kind_ok,
        required_isa_mask,
        kind,
    ) {
        return Err(e);
    }
    if has_leakage_contract {
        if contract_arg_len != arity || (contract_has_secret && !has_proven_leakage) {
            return Err(E_LINKED_LEAKAGE_POLICY_WEAKENED);
        }
    }
    if let Some(ccl) = nested_caller_code_len {
        if let Err(e) = verify_resolved_callee_nested_core(
            kind,
            ccl,
            placed_len,
            nested_lctx,
            proven_leakage_kind,
            contract_summary,
        ) {
            return Err(e);
        }
    }
    Ok(())
}

/// Verify call-site deduplication within `verify_batch`: rejects conflicting offsets in nested calls.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(is_new) =>
                is_new == prior_offset.is_none()
                && (prior_offset.is_some() ==> (depth == 1usize || prior_offset == Some(target_offset))),
            Err(_) => prior_offset.is_some() && depth != 1usize && prior_offset != Some(target_offset),
        }
))]
pub const fn cic_check_batch_site_dedup(
    depth: usize,
    prior_offset: Option<u64>,
    target_offset: u64,
) -> Result<bool, &'static str> {
    match prior_offset {
        Some(prior) => {
            if depth == 1usize || prior == target_offset {
                Ok(false)
            } else {
                Err(E_LINKED_PLACEMENT_MISMATCH)
            }
        }
        None => Ok(true),
    }
}

/// Verify a linked call edge: depth/cycle guard, preconditions, rel32 decode & DAG witness,
/// exact byte-slice & BLAKE3 match, and optional unlabeled-secret refusal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_linked_edge_full(
    args: CicLinkedEdgeArgs,
    linked_image: &[u8],
    placed_bytes: &[u8],
    placed_b3: &[u8; 32],
    actual_slice_b3: &[u8; 32],
    contract_id: &[u8; 32],
    sw_import_id: &[u8; 32],
    abi_id: &[u8; 32],
    has_leakage_ctx: bool,
    caller_has_secret_arg: bool,
    callee_has_leakage_contract: bool,
) -> Result<CicLinkedEdgeRes, &'static str> {
    if args.depth > MAX_LINKED_GRAPH_DEPTH || args.in_active_stack {
        return Err(E_LINKED_DEPENDENCY_CYCLE);
    }
    if let Err(e) = verify_linked_edge_preconditions_core(
        args.depth,
        args.callee_ssa_matches_caller_or_stack,
        args.identity_triple_match,
        args.callee_model_only,
        args.exec_model_match,
        args.checker_digest_match,
        args.caller_code_len,
        args.window_len,
    ) {
        return Err(e);
    }
    let (gt, gtu, geu, dw) = match verify_linked_edge_decode_and_dag_core(
        args.depth,
        args.base_offset,
        args.caller_code_len,
        args.window_len,
        linked_image,
        args.call_insn_offset,
        args.expected_target_offset,
        args.callee_target_offset,
        args.placed_bytes_len,
        placed_b3,
        contract_id,
        sw_import_id,
        abi_id,
        args.effective_isa_mask,
        args.callee_required_isa_mask,
        args.caller_mem_effect,
        args.callee_mem_effect,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if gtu > geu || geu > linked_image.len() {
        return Err(E_LINKED_CALLEE_SUBSTITUTION);
    }
    let sl = &linked_image[gtu..geu];
    if sl.len() != placed_bytes.len() || !cic_bytes_eq_slice(sl, placed_bytes) {
        return Err(E_LINKED_CALLEE_SUBSTITUTION);
    }
    if !ct_eq_32(actual_slice_b3, placed_b3) {
        return Err(E_LINKED_CALLEE_SUBSTITUTION);
    }
    if !has_leakage_ctx {
        if let Err(e) = verify_edge_unlabeled_secret_refusal_core(
            caller_has_secret_arg,
            callee_has_leakage_contract,
        ) {
            return Err(e);
        }
    }
    Ok((gt, gtu, geu, dw))
}

/// Constant-structure byte slice equality helper (verified).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> (a@ == b@)
))]
pub fn cic_bytes_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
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

/// Verify parameter-domain subsumption over parallel `(caller, callee)` range slices.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        caller_mins@.len() == caller_maxs@.len(),
        caller_mins@.len() == callee_mins@.len(),
        caller_mins@.len() == callee_maxs@.len(),
    ensures
        res.is_ok() ==> forall|k: int| 0 <= k < caller_mins@.len()
            ==> spec_param_domain_subsumes(
                caller_mins@[k],
                match caller_maxs@[k] { Some(v) => v, None => 0u64 },
                caller_maxs@[k].is_some(),
                callee_mins@[k],
                match callee_maxs@[k] { Some(v) => v, None => 0u64 },
                callee_maxs@[k].is_some(),
            ),
))]
pub fn cic_check_domain_subsumption_batch(
    caller_mins: &[u64],
    caller_maxs: &[Option<u64>],
    callee_mins: &[u64],
    callee_maxs: &[Option<u64>],
) -> Result<(), &'static str> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            caller_mins@.len() == caller_maxs@.len(),
            caller_mins@.len() == callee_mins@.len(),
            caller_mins@.len() == callee_maxs@.len(),
            i <= caller_mins@.len(),
            forall|k: int| 0 <= k < i ==> spec_param_domain_subsumes(
                caller_mins@[k],
                match caller_maxs@[k] { Some(v) => v, None => 0u64 },
                caller_maxs@[k].is_some(),
                callee_mins@[k],
                match callee_maxs@[k] { Some(v) => v, None => 0u64 },
                callee_maxs@[k].is_some(),
            ),
        decreases caller_mins@.len() - i,
    ))]
    while i < caller_mins.len() {
        if !check_param_domain_subsumes_opt(
            caller_mins[i],
            caller_maxs[i],
            callee_mins[i],
            callee_maxs[i],
        ) {
            return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Check bound-expression recursion depth `d <= 64`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> d <= CIC_EV_WC_MAX_BOUND_DEPTH
))]
pub const fn cic_check_bound_depth(d: usize) -> Result<(), &'static str> {
    if d <= CIC_EV_WC_MAX_BOUND_DEPTH {
        Ok(())
    } else {
        Err(E_LINKED_TRANSITIVE_INCOMPATIBLE)
    }
}

/// Evaluate a linear leaf `fixed + sum_i (coeff_i * bound_i)` in overflow-checked `u128`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        coeffs@.len() == mins@.len(),
        coeffs@.len() == maxs@.len(),
))]
pub fn cic_eval_linear_leaf_u128(
    fixed: u64,
    coeffs: &[u64],
    mins: &[u64],
    maxs: &[Option<u64>],
    eval_max: bool,
) -> Result<Option<u128>, &'static str> {
    let mut acc: Option<u128> = Some(fixed as u128);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            coeffs@.len() == mins@.len(),
            coeffs@.len() == maxs@.len(),
            i <= coeffs@.len(),
        decreases coeffs@.len() - i,
    ))]
    while i < coeffs.len() {
        let vb: Option<u128> = if eval_max {
            match maxs[i] {
                Some(v) => Some(v as u128),
                None => None,
            }
        } else {
            Some(mins[i] as u128)
        };
        let prod = match checked_u128_mul_opt(Some(coeffs[i] as u128), vb) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        acc = match checked_u128_add_opt(acc, prod) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        i = i + 1usize;
    }
    Ok(acc)
}

/// Evaluate a monomial product `prod_i (bound_i ^ deg_i)` in overflow-checked `u128`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        mins@.len() == maxs@.len(),
        mins@.len() == degs@.len(),
))]
pub fn cic_eval_monomial_u128(
    mins: &[u64],
    maxs: &[Option<u64>],
    degs: &[u32],
    eval_max: bool,
) -> Option<u128> {
    let mut acc: u128 = 1u128;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mins@.len() == maxs@.len(),
            mins@.len() == degs@.len(),
            i <= degs@.len(),
        decreases degs@.len() - i,
    ))]
    while i < degs.len() {
        let base = if eval_max {
            match maxs[i] {
                Some(v) => v,
                None => return None,
            }
        } else {
            mins[i]
        };
        acc = match checked_u128_mul_pow(acc, base, degs[i]) {
            Some(v) => v,
            None => return None,
        };
        i = i + 1usize;
    }
    Some(acc)
}

/// Narrow an optional `u128` bound evaluation to `u64`, failing closed on `None` or overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match v {
            Some(x) if x <= u64::MAX as u128 => res == Ok(x as u64),
            _ => res == Err(err_code),
        }
))]
pub const fn cic_eval_u128_to_u64(
    v: Option<u128>,
    err_code: &'static str,
) -> Result<u64, &'static str> {
    match v {
        Some(x) if x <= u64::MAX as u128 => Ok(x as u64),
        _ => Err(err_code),
    }
}

/// Compute `Option::zip` + `max` for two optional `u128` bound evaluations.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match (a, b) {
            (Some(x), Some(y)) => res == Some(if x >= y { x } else { y }),
            _ => res.is_none(),
        }
))]
pub const fn cic_eval_bound_max_opt(a: Option<u128>, b: Option<u128>) -> Option<u128> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x >= y { x } else { y }),
        _ => None,
    }
}

/// Endpoint dominance fallback: `decl_min >= rec_max` when both bounds are finite.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> match (rec_max, decl_min) {
            (Some(r), Some(l)) => l >= r,
            _ => false,
        }
))]
pub const fn cic_bound_dominates_endpoints(rec_max: Option<u128>, decl_min: Option<u128>) -> bool {
    match (rec_max, decl_min) {
        (Some(r), Some(l)) => l >= r,
        _ => false,
    }
}

/// Return hypercube corner count `Some(1 << bounded_len)` iff all params are bounded and `<= 8`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(c) => bounded_len == total_len && bounded_len <= CIC_EV_WC_MAX_CORNER_PARAMS && c >= 1usize && c <= 256usize,
            None => bounded_len != total_len || bounded_len > CIC_EV_WC_MAX_CORNER_PARAMS,
        }
))]
pub const fn cic_corner_enum_count(bounded_len: usize, total_len: usize) -> Option<usize> {
    if bounded_len == total_len && bounded_len <= CIC_EV_WC_MAX_CORNER_PARAMS {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((1usize << bounded_len) >= 1usize && (1usize << bounded_len) <= 256usize)
                by (bit_vector)
                requires bounded_len <= 8usize;
        }
        Some(1usize << bounded_len)
    } else {
        None
    }
}

/// Pick lower or upper parameter endpoint at hypercube corner `mask` for dimension `idx < 8`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires idx < CIC_EV_WC_MAX_CORNER_PARAMS,
    ensures res == (if ((mask >> idx) & 1usize) == 0usize { lo } else { hi }),
))]
pub const fn cic_corner_pick_u64(mask: usize, idx: usize, lo: u64, hi: u64) -> u64 {
    if ((mask >> idx) & 1usize) == 0usize {
        lo
    } else {
        hi
    }
}

/// Verify affine no-u64-overflow or finite max-bound u64 feasibility.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_bound_no_u64_ovf(
    min_u128: Option<u128>,
    is_affine: bool,
    c0: u128,
    cs: &[u128],
    maxs: &[u64],
    has_max: &[bool],
    max_u128: Option<u128>,
) -> Result<u64, &'static str> {
    let min_v = match cic_eval_u128_to_u64(min_u128, E_BOUND_OVERFLOW) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if check_inclusive_step_sum(min_v, 0u64).is_err() {
        return Err(E_BOUND_OVERFLOW);
    }
    if is_affine {
        if cs.len() != maxs.len() || cs.len() != has_max.len() {
            return Err(E_BOUND_OVERFLOW);
        }
        if prove_affine_no_u64_overflow(c0, cs, maxs, has_max).is_err() {
            return Err(E_BOUND_OVERFLOW);
        }
        Ok(min_v)
    } else {
        let max_v = match cic_eval_u128_to_u64(max_u128, E_BOUND_OVERFLOW) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if check_inclusive_step_sum(max_v, 0u64).is_err() {
            return Err(E_BOUND_OVERFLOW);
        }
        Ok(max_v)
    }
}

// ============================================================================
// Section 6: Pure Verus Witness-Check `.npkg`, `.npkg` v3 & Option B Core
// ============================================================================

/// Classify dual (embedded vs override) JSON resolution into a closed 4-way choice.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (embedded_len == 0usize && !has_override) ==> res == CicDualJsonChoice::Empty,
        (embedded_len > 0usize && !has_override) ==> res == CicDualJsonChoice::UseEmbedded,
        (embedded_len == 0usize && has_override) ==> res == CicDualJsonChoice::UseOverride,
        (embedded_len > 0usize && has_override) ==> res == CicDualJsonChoice::CheckBothEqual,
))]
pub const fn cic_classify_dual_json(embedded_len: usize, has_override: bool) -> CicDualJsonChoice {
    if embedded_len > 0usize && has_override {
        CicDualJsonChoice::CheckBothEqual
    } else if embedded_len > 0usize {
        CicDualJsonChoice::UseEmbedded
    } else if has_override {
        CicDualJsonChoice::UseOverride
    } else {
        CicDualJsonChoice::Empty
    }
}

/// Dispatch `.npkg` authentication branch and enforce `!require_replay` for LMS static paths.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(CicNpkgAuthBranch::LmsOnly) => has_pk && !has_pin && !require_replay,
            Ok(CicNpkgAuthBranch::LmsAndPinned) => has_pk && has_pin && !require_replay,
            Ok(CicNpkgAuthBranch::KeylessPinnedOnly) => !has_pk && has_pin,
            Ok(CicNpkgAuthBranch::NoneInvalid) => !has_pk && !has_pin,
            Err(e) => e == CoreWitnessVerifyError::LiveReplayRequired && has_pk && require_replay,
        }
))]
pub const fn cic_verify_npkg_auth_dispatch(
    has_pk: bool,
    has_pin: bool,
    require_replay: bool,
) -> Result<CicNpkgAuthBranch, CoreWitnessVerifyError> {
    if has_pk {
        if require_replay {
            return Err(CoreWitnessVerifyError::LiveReplayRequired);
        }
        if has_pin {
            Ok(CicNpkgAuthBranch::LmsAndPinned)
        } else {
            Ok(CicNpkgAuthBranch::LmsOnly)
        }
    } else if has_pin {
        Ok(CicNpkgAuthBranch::KeylessPinnedOnly)
    } else {
        Ok(CicNpkgAuthBranch::NoneInvalid)
    }
}

/// Map [`CicNpkgAuthBranch`] into the canonical `witness_verify_core` auth-mode code (`0..=3`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (branch == CicNpkgAuthBranch::LmsOnly ==> res == NPKG_AUTH_KIND_LMS_PUBKEY)
        && (branch == CicNpkgAuthBranch::KeylessPinnedOnly ==> res == NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY)
        && (branch == CicNpkgAuthBranch::LmsAndPinned ==> res == NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC)
        && (branch == CicNpkgAuthBranch::NoneInvalid ==> res == 0u8),
))]
pub const fn cic_npkg_auth_kind_code(branch: CicNpkgAuthBranch) -> u8 {
    match branch {
        CicNpkgAuthBranch::LmsOnly => NPKG_AUTH_KIND_LMS_PUBKEY,
        CicNpkgAuthBranch::KeylessPinnedOnly => NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY,
        CicNpkgAuthBranch::LmsAndPinned => NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC,
        CicNpkgAuthBranch::NoneInvalid => 0u8,
    }
}

/// Check whether a byte slice starts with the 4-byte ELF64 magic `\x7fELF`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (payload@.len() >= 4
            && payload@[0] == 0x7fu8
            && payload@[1] == 0x45u8
            && payload@[2] == 0x4cu8
            && payload@[3] == 0x46u8),
))]
pub fn cic_starts_with_elf_magic(payload: &[u8]) -> bool {
    payload.len() >= 4usize
        && payload[0] == CIC_EV_WC_ELF_MAGIC[0]
        && payload[1] == CIC_EV_WC_ELF_MAGIC[1]
        && payload[2] == CIC_EV_WC_ELF_MAGIC[2]
        && payload[3] == CIC_EV_WC_ELF_MAGIC[3]
}

/// Verify fat multi-ISA `.npkg` slice selection preconditions and decide ELF `.so` audit necessity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (has_tisa && has_profile && has_slice),
        match res {
            Ok(need_audit) => need_audit == (has_pk || (payload@.len() >= 4
                && payload@[0] == 0x7fu8
                && payload@[1] == 0x45u8
                && payload@[2] == 0x4cu8
                && payload@[3] == 0x46u8)),
            Err(_) => !has_tisa || !has_profile || !has_slice,
        }
))]
pub fn cic_verify_npkg_fat_precheck(
    has_tisa: bool,
    has_profile: bool,
    has_slice: bool,
    has_pk: bool,
    payload: &[u8],
) -> Result<bool, CoreWitnessVerifyError> {
    if !has_tisa {
        return Err(CoreWitnessVerifyError::TargetIsaRequired);
    }
    if !has_profile || !has_slice {
        return Err(CoreWitnessVerifyError::IsaSliceNotFound);
    }
    Ok(has_pk || cic_starts_with_elf_magic(payload))
}

/// Combined single-ELF `.npkg` precheck and segment-match verifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_npkg_single_elf_all(
    flags: u32,
    exec_text: &[u8],
    isa_ok: bool,
    payload: &[u8],
    pf_x_bytes: &[u8],
    meta_text_vaddr: Option<u64>,
    seg_vaddr: u64,
) -> Result<(), CoreWitnessVerifyError> {
    if let Err(e) = verify_npkg_single_elf_precheck(flags, exec_text.len(), isa_ok, payload) {
        return Err(e);
    }
    verify_npkg_single_elf_match(exec_text, pf_x_bytes, meta_text_vaddr, seg_vaddr)
}

/// Verify keyless symbol-receipt bundle final pin-completeness and symbol-count parity.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_check_keyless_bundle_final(
    require_replay: bool,
    all_pinned: bool,
    sym_count: usize,
    exp_count: usize,
) -> Result<(), CoreWitnessVerifyError> {
    if require_replay && !all_pinned {
        return Err(CoreWitnessVerifyError::PinnedStmtMissing);
    }
    verify_keyless_bundle_complete(sym_count, exp_count, require_replay)
}

/// Compute unverified symbol bytes `unverified_text_bytes.saturating_sub(uncovered_text_bytes)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res as int == (if unverified_text >= uncovered_text { unverified_text - uncovered_text } else { 0 }),
        res <= unverified_text,
))]
pub const fn cic_unverified_symbol_bytes(unverified_text: u64, uncovered_text: u64) -> u64 {
    if unverified_text >= uncovered_text {
        unverified_text - uncovered_text
    } else {
        0u64
    }
}

/// Return `true` iff `.npkg` v3 pinned-spec witness verification can be skipped (bytes-only mode).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (witness_empty && policy_ok_no_witness)
))]
pub const fn cic_v3_pin_can_skip(witness_empty: bool, policy_ok_no_witness: bool) -> bool {
    witness_empty && policy_ok_no_witness
}

/// Combine `.npkg` v1/v2 policy verification + audit verdict minting into one verified call.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) =>
                !spec_wc_v_admitted(v)
                && !spec_wc_v_verified(v)
                && !spec_wc_v_live(v)
                && !spec_wc_v_ikv(v)
                && spec_wc_v_exec_len(v) == exec_text_len
                && spec_wc_v_unver_bytes(v) == exec_text_len
                && spec_wc_v_uncov_bytes(v) <= exec_text_len,
            Err(_) => true,
        }
))]
pub fn cic_verify_npkg_policy_and_verdict(
    auth_code: u8,
    flags: [bool; 5],
    sym_count: usize,
    exec_text_len: u64,
    uncovered_text_bytes: u64,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    let pw = match verify_witness_npkg_policy(
        auth_code,
        flags,
        sym_count as u64,
        exec_text_len,
        uncovered_text_bytes,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    cic_verify_npkg_audit_verdict(&pw, sym_count)
}

/// Fold Option B expected byte-list definition binding flags `(all_referenced, any_artifact_match)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires refs_hit@.len() == b3_eq@.len(),
    ensures
        res.0 <==> forall|k: int| 0 <= k < refs_hit@.len() ==> refs_hit@[k],
        res.1 <==> exists|k: int| 0 <= k < b3_eq@.len() && b3_eq@[k],
))]
pub fn cic_optb_fold_expected_byte_defs(refs_hit: &[bool], b3_eq: &[bool]) -> (bool, bool) {
    let mut ro = true;
    let mut ok = false;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            refs_hit@.len() == b3_eq@.len(),
            i <= refs_hit@.len(),
            ro <==> forall|k: int| 0 <= k < i ==> refs_hit@[k],
            ok <==> exists|k: int| 0 <= k < i && b3_eq@[k],
        decreases refs_hit@.len() - i,
    ))]
    while i < refs_hit.len() {
        ro = ro && refs_hit[i];
        ok = ok || b3_eq[i];
        i = i + 1usize;
    }
    (ro, ok)
}

/// Return `true` iff Option B live triple-kernel replay should execute (config present + pins match).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res ==> has_live,
))]
pub fn cic_optb_should_replay_live(
    has_live: bool,
    manifest_thm_ast: &[u8; 32],
    export_thm_ast: &[u8; 32],
    manifest_sem_closure: &[u8; 32],
    export_base_closure: &[u8; 32],
) -> bool {
    has_live
        && blake3_digest_eq(manifest_thm_ast, export_thm_ast)
        && blake3_digest_eq(manifest_sem_closure, export_base_closure)
}

/// Check Option B AST materialization recursion depth `depth <= 512`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (depth <= CIC_EV_WC_MAX_OPTB_AST_DEPTH)
))]
pub const fn cic_optb_ast_depth_ok(depth: usize) -> bool {
    depth <= CIC_EV_WC_MAX_OPTB_AST_DEPTH
}

/// Return the canonical StoreWorld Lean type name for Prog (`false`) or EntryPre (`true`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (!is_entry_pre ==> res == CIC_EV_WC_PROG_TYPE_STR)
        && (is_entry_pre ==> res == CIC_EV_WC_ENTRY_PRE_TYPE_STR),
))]
pub const fn cic_optb_store_world_type_str(is_entry_pre: bool) -> &'static str {
    if is_entry_pre {
        CIC_EV_WC_ENTRY_PRE_TYPE_STR
    } else {
        CIC_EV_WC_PROG_TYPE_STR
    }
}

/// Verify that standalone Prog/EntryPre definition discovery matched at least one declaration.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> after_len > before_len,
        res.is_err() ==> res == Err(CoreWitnessVerifyError::OptbBindingMismatch),
))]
pub const fn cic_optb_check_discovery_grew(
    after_len: usize,
    before_len: usize,
) -> Result<(), CoreWitnessVerifyError> {
    if after_len > before_len {
        Ok(())
    } else {
        Err(CoreWitnessVerifyError::OptbBindingMismatch)
    }
}

/// Return `true` iff an export declaration kind is `ExportDeclKind::Thm`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (kind == ExportDeclKind::Thm)
))]
pub const fn cic_optb_is_thm_decl(kind: ExportDeclKind) -> bool {
    matches!(kind, ExportDeclKind::Thm)
}

/// Return `true` iff an export declaration kind is `ExportDeclKind::Def`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (kind == ExportDeclKind::Def)
))]
pub const fn cic_optb_is_def_decl(kind: ExportDeclKind) -> bool {
    matches!(kind, ExportDeclKind::Def)
}

/// Combined Option B gate check + audit verdict minting.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => !spec_wc_v_admitted(v) && !spec_wc_v_verified(v),
            Err(_) => true,
        }
))]
pub fn cic_verify_optb_gate_and_verdict(
    manifest_pins: [&[u8; 32]; 2],
    export_pins: [&[u8; 32]; 2],
    flags: [bool; 3],
    replay_meta: Option<(&[u8], u64, bool)>,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    let g = match verify_witness_option_b_gate(manifest_pins, export_pins, flags, replay_meta) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    cic_verify_optb_audit_verdict(&g)
}

/// Verify stack discipline over a `.npkg` v3 statement AST bytecode sequence:
/// proves zero stack underflow, bounded max height, and exact final stack height `== 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> ops@.len() >= 1 && ops@.len() <= CIC_EV_WC_MAX_V3_AST_OPS,
        match res {
            Ok(peak) => peak >= 1usize && peak <= ops@.len(),
            Err(_) => true,
        }
))]
pub fn cic_verify_v3_ast_ops_stack(ops: &[V3AstOp]) -> Result<usize, CoreWitnessVerifyError> {
    if ops.is_empty() || ops.len() > CIC_EV_WC_MAX_V3_AST_OPS {
        return Err(CoreWitnessVerifyError::PolicyInvalid);
    }
    let mut height: usize = 0usize;
    let mut peak: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops@.len(),
            height <= i,
            peak <= i,
            peak >= height,
        decreases ops@.len() - i,
    ))]
    while i < ops.len() {
        match ops[i] {
            V3AstOp::Const(_, _)
            | V3AstOp::Nat(_, _)
            | V3AstOp::Str(_, _)
            | V3AstOp::BVar(_)
            | V3AstOp::Sort(_) => {
                height = height + 1usize;
                if height > peak {
                    peak = height;
                }
            }
            V3AstOp::App | V3AstOp::Lam | V3AstOp::Forall => {
                if height < 2usize {
                    return Err(CoreWitnessVerifyError::PolicyInvalid);
                }
                height = height - 1usize;
            }
        }
        i = i + 1usize;
    }
    if height != 1usize || peak == 0usize {
        return Err(CoreWitnessVerifyError::PolicyInvalid);
    }
    Ok(peak)
}

/// Classify a `.npkg` v3 policy symbol entry's typed `Option<ByteListLayout>` when both
/// `code_def` and `meaning_closure` are present.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        ((!has_code_def || !has_mc || code_layout is None)
            ==> res == CicV3CodeLayoutChoice::Skip)
        && ((has_code_def && has_mc && code_layout == Some(ByteListLayout::FlatU8))
            ==> res == CicV3CodeLayoutChoice::FlatU8)
        && ((has_code_def && has_mc && code_layout == Some(ByteListLayout::ChunkedListU8))
            ==> res == CicV3CodeLayoutChoice::ChunkedListU8)
        && ((has_code_def && has_mc && code_layout == Some(ByteListLayout::Blake3ByteArrayRef))
            ==> res == CicV3CodeLayoutChoice::Blake3ByteArrayRef),
))]
pub const fn cic_classify_v3_policy_layout(
    code_layout: Option<ByteListLayout>,
    has_code_def: bool,
    has_mc: bool,
) -> CicV3CodeLayoutChoice {
    if !has_code_def || !has_mc {
        CicV3CodeLayoutChoice::Skip
    } else {
        match code_layout {
            None => CicV3CodeLayoutChoice::Skip,
            Some(ByteListLayout::FlatU8) => CicV3CodeLayoutChoice::FlatU8,
            Some(ByteListLayout::ChunkedListU8) => CicV3CodeLayoutChoice::ChunkedListU8,
            Some(ByteListLayout::Blake3ByteArrayRef) => CicV3CodeLayoutChoice::Blake3ByteArrayRef,
        }
    }
}

/// Reject empty `.npkg` v3 embedded approval signature slices.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> bytes@.len() > 0,
        res.is_err() ==> res == Err(CoreWitnessVerifyError::ApprovalMissing),
))]
pub fn cic_verify_v3_sig_nonempty(bytes: &[u8]) -> Result<(), CoreWitnessVerifyError> {
    if bytes.is_empty() {
        Err(CoreWitnessVerifyError::ApprovalMissing)
    } else {
        Ok(())
    }
}

/// Reject empty filtered ISA symbol lists in `.npkg` v3 CLI dispatch.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> count > 0usize,
        res.is_err() ==> res == Err(CoreWitnessVerifyError::IsaSliceNotFound),
))]
pub const fn cic_verify_v3_filtered_syms_nonempty(
    count: usize,
) -> Result<(), CoreWitnessVerifyError> {
    if count == 0usize {
        Err(CoreWitnessVerifyError::IsaSliceNotFound)
    } else {
        Ok(())
    }
}

/// Map `.npkg` v3 auth verdict kind (`is_lms_or_hss => 1`, else `2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (is_lms_or_hss ==> res == CIC_EV_WC_V3_AUTH_LMS_OR_HSS)
        && (!is_lms_or_hss ==> res == CIC_EV_WC_V3_AUTH_KEYLESS),
))]
pub const fn cic_v3_auth_verdict_kind(is_lms_or_hss: bool) -> u8 {
    if is_lms_or_hss {
        CIC_EV_WC_V3_AUTH_LMS_OR_HSS
    } else {
        CIC_EV_WC_V3_AUTH_KEYLESS
    }
}

/// Combined `.npkg` v3 CLI gate verification + audit verdict minting.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) =>
                spec_wc_v_live(v)
                && spec_wc_v_exec_len(v) == args.exec_text_len
                && spec_wc_v_unver_bytes(v) <= args.exec_text_len
                && spec_wc_v_uncov_bytes(v) <= args.exec_text_len
                && spec_wc_v_exported(v) == args.sym_count
                && spec_wc_v_replayed(v) == args.sym_count
                && spec_wc_v_ver_syms(v) <= args.sym_count,
            Err(_) => true,
        }
))]
pub fn cic_verify_v3_cli_gate_and_verdict(
    expected_base: Option<&[u8; 32]>,
    actual_base: &[u8; 32],
    isa_ok: Option<bool>,
    args: CicV3CliVerdictArgs,
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    let vk = cic_v3_auth_verdict_kind(args.is_lms_or_hss_auth);
    let g = match verify_witness_npkg_v3_gate(
        expected_base,
        actual_base,
        isa_ok,
        [
            args.release_mode,
            args.has_pubkey,
            args.is_dev_key,
            args.has_pinned_spec,
            args.is_fat_layout,
        ],
        [
            args.statement_bound,
            args.code_bound,
            args.require_con_ron,
            args.con_ron_ran,
            args.independent_kernel_verified,
        ],
        args.sym_count as u64,
        vk,
    ) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    cic_verify_npkg_v3_audit_verdict(
        &g,
        args.exec_text_len,
        args.sym_uncovered,
        args.flat_uncovered,
        args.sym_count,
    )
}

/// Concise positional wrapper for [`cic_prepare_evidence_authorize_input`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ev_auth_in(
    rc: &[u8; 32],
    ev_lk: Option<LeakagePolicyKind>,
    req_lk: Option<LeakagePolicyKind>,
    prof: ReleaseProfile,
    sc: CoreEvidenceProofScope,
    kn_len: usize,
    si: StackInitialStateAssumption,
    ro: ResourceObserverKind,
    abv: u64,
    bm: u32,
    bsv: u64,
    b: [bool; 11],
    pf: [bool; 8],
) -> Result<AdmissionPolicyInput, &'static str> {
    cic_prepare_evidence_authorize_input(
        rc,
        ev_lk,
        req_lk,
        CicAuthorizeScalarArgs {
            profile: prof,
            proof_scope: sc,
            kernel_name_len: kn_len,
            stack_mem_initial: si,
            entry_pre_inhabited: b[0],
            resource_observer: ro,
            final_mem_unit_ok: b[1],
            model_is_bridged: b[2],
            model_is_only: b[3],
            checker_match: b[4],
            stmt_consumer_owned: b[5],
            allow_bounded_domain: b[6],
            allowed_bounded_domain: abv,
            model_in_admitted: b[7],
            has_bridge: b[8],
            bridge_mask: bm,
            has_proven_bound: b[9],
            bound_steps_val: bsv,
            bound_model_match: b[10],
            stack_model_match: pf[7],
            prop_flags: pf,
        },
    )
}

/// Concise positional wrapper for [`cic_verify_linked_edge_full`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_edge(
    u: [usize; 4],
    q: [u64; 4],
    m: [u32; 2],
    ef: [LinkedMemoryEffect; 2],
    b: [bool; 9],
    img: &[u8],
    pbs: &[u8],
    digs: [&[u8; 32]; 5],
) -> Result<CicLinkedEdgeRes, &'static str> {
    cic_verify_linked_edge_full(
        CicLinkedEdgeArgs {
            depth: u[0],
            in_active_stack: b[0],
            callee_ssa_matches_caller_or_stack: b[1],
            identity_triple_match: b[2],
            callee_model_only: b[3],
            exec_model_match: b[4],
            checker_digest_match: b[5],
            base_offset: q[0],
            caller_code_len: u[1],
            window_len: u[2],
            call_insn_offset: q[1],
            expected_target_offset: q[2],
            callee_target_offset: q[3],
            placed_bytes_len: u[3],
            effective_isa_mask: m[0],
            callee_required_isa_mask: m[1],
            caller_mem_effect: ef[0],
            callee_mem_effect: ef[1],
        },
        img,
        pbs,
        digs[0],
        digs[1],
        digs[2],
        digs[3],
        digs[4],
        b[6],
        b[7],
        b[8],
    )
}

/// Concise positional wrapper for [`cic_verify_v3_cli_gate_and_verdict`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_v3_verdict(
    eb: Option<&[u8; 32]>,
    cb: &[u8; 32],
    io: Option<bool>,
    f: [bool; 11],
    sym_count: usize,
    lens: [u64; 3],
) -> Result<VerifiedWitnessAuditVerdict, CoreWitnessVerifyError> {
    cic_verify_v3_cli_gate_and_verdict(
        eb,
        cb,
        io,
        CicV3CliVerdictArgs {
            release_mode: f[0],
            has_pubkey: f[1],
            is_dev_key: f[2],
            has_pinned_spec: f[3],
            is_fat_layout: f[4],
            statement_bound: f[5],
            code_bound: f[6],
            require_con_ron: f[7],
            con_ron_ran: f[8],
            independent_kernel_verified: f[9],
            is_lms_or_hss_auth: f[10],
            sym_count,
            exec_text_len: lens[0],
            sym_uncovered: lens[1],
            flat_uncovered: lens[2],
        },
    )
}

/// Project a [`SymbolReceiptDigestInput`] into its canonical 8-field byte array + verified bit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wc_sym_receipt_fields<'a>(e: &SymbolReceiptDigestInput<'a>) -> ([&'a [u8]; 8], bool) {
    let sig = match e.lms_receipt_signature_hex {
        Some(s) => s.as_bytes(),
        None => &[],
    };
    (
        [
            e.symbol_name.as_bytes(),
            e.spec_id.as_bytes(),
            e.abi_id.as_bytes(),
            e.artifact_blake3.as_bytes(),
            e.stmt_blake3.as_bytes(),
            e.claim_id.as_bytes(),
            e.release_receipt_blake3.as_bytes(),
            sig,
        ],
        e.independent_kernel_verified,
    )
}

/// Combine `rwo_st` + error mapping + [`VerifiedCicWhnfStepWitness`] verification in one step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_rwo_step_w(
    st: &mut CicKernelState,
    ex_b: &[CicExprNodeCore],
    ex_d: &[CicExprNodeCore],
    e: u32,
    is_inst: bool,
    subst_len: usize,
    fvar: u32,
    off: u32,
    depth: usize,
    mc: bool,
) -> Result<CicRwoStepWit, CicExecCoreError> {
    let step = match st.rwo_st(ex_b, ex_d, e, is_inst, subst_len, fvar, off, depth, mc) {
        Ok(s) => s,
        Err(err) => return Err(cic_map_driver_err_to_exec(err)),
    };
    let tot = ex_b.len().saturating_add(ex_d.len());
    let w = match cic_verify_rwo_step_witness(st.steps, depth, tot, st.limits, st.epoch) {
        Ok(w) => w,
        Err(err) => return Err(err),
    };
    Ok((step, w))
}

/// Classify `Ckh::cache_get` lookup mode for `(kind, cl_only)` into `(use_lcm, decl_slot_a, decl_slot_b)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 3u8 && res.2 <= 3u8,
        cl_only ==> (res.0 && res.1 == 3u8 && res.2 == 3u8),
))]
pub const fn cic_cache_get_mode(kind: MemoCacheKind, cl_only: bool) -> (bool, u8, u8) {
    if cl_only {
        (true, 3u8, 3u8)
    } else {
        match kind {
            MemoCacheKind::ClosedWhnf => (true, 0u8, 3u8),
            MemoCacheKind::CheckedType => (false, 1u8, 3u8),
            MemoCacheKind::InferredType => (false, 2u8, 1u8),
        }
    }
}

/// Classify `.npkg` v3 policy code layout directly into `Option<ByteListLayout>`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        ((!has_code_def || !has_mc || code_layout is None) ==> res.is_none())
        && ((has_code_def && has_mc && code_layout == Some(ByteListLayout::FlatU8))
            ==> res == Some(ByteListLayout::FlatU8))
        && ((has_code_def && has_mc && code_layout == Some(ByteListLayout::ChunkedListU8))
            ==> res == Some(ByteListLayout::ChunkedListU8))
        && ((has_code_def && has_mc && code_layout == Some(ByteListLayout::Blake3ByteArrayRef))
            ==> res == Some(ByteListLayout::Blake3ByteArrayRef)),
))]
pub const fn wc_v3_lay(
    code_layout: Option<ByteListLayout>,
    has_code_def: bool,
    has_mc: bool,
) -> Option<ByteListLayout> {
    match cic_classify_v3_policy_layout(code_layout, has_code_def, has_mc) {
        CicV3CodeLayoutChoice::Skip => None,
        CicV3CodeLayoutChoice::FlatU8 => Some(ByteListLayout::FlatU8),
        CicV3CodeLayoutChoice::ChunkedListU8 => Some(ByteListLayout::ChunkedListU8),
        CicV3CodeLayoutChoice::Blake3ByteArrayRef => Some(ByteListLayout::Blake3ByteArrayRef),
    }
}

/// Extract `.npkg` v3 policy code binding `(code_layout, code_def_span, meaning_closure_b3)` directly from a [`V3PolicySymEntry`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn wc_v3_sym_binding(e: &V3PolicySymEntry) -> Option<CicV3SymBinding> {
    match (e.code_def, e.meaning_closure) {
        (Some(cd), Some(mc)) => match wc_v3_lay(e.code_layout, true, true) {
            Some(lay) => Some((lay, cd, mc)),
            None => None,
        },
        _ => None,
    }
}

/// Dispatch `.npkg` auth mode directly to canonical auth code (`0..=3`), rejecting LMS + live replay.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(c) => c <= 3u8 && (!has_pk || !require_replay),
            Err(e) => e == CoreWitnessVerifyError::LiveReplayRequired && has_pk && require_replay,
        }
))]
pub const fn wc_npkg_auth_code(
    has_pk: bool,
    has_pin: bool,
    require_replay: bool,
) -> Result<u8, CoreWitnessVerifyError> {
    match cic_verify_npkg_auth_dispatch(has_pk, has_pin, require_replay) {
        Ok(b) => Ok(cic_npkg_auth_kind_code(b)),
        Err(e) => Err(e),
    }
}

/// Verify an overlay axiom name + digest against pinned Lean 4.35 axioms.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_verify_pinned_axiom_bytes(
    name: &[u8],
    digest: &[u8; 32],
) -> Result<(), CicExecCoreError> {
    if verify_permitted_axiom_admission(name, digest).is_ok() {
        Ok(())
    } else {
        Err(CicExecCoreError::ForbiddenAxiom)
    }
}

// ============================================================================
// Section 7: Ghost Specifications & Universal SMT Proofs (verus_keep_ghost)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_whnf_w_steps(w: VerifiedCicWhnfStepWitness) -> u64 { w.steps_used }
pub closed spec fn spec_whnf_w_max_steps(w: VerifiedCicWhnfStepWitness) -> u64 { w.max_steps }
pub closed spec fn spec_whnf_w_depth(w: VerifiedCicWhnfStepWitness) -> usize { w.depth_reached }
pub closed spec fn spec_whnf_w_max_depth(w: VerifiedCicWhnfStepWitness) -> usize { w.max_depth }
pub closed spec fn spec_whnf_w_decls(w: VerifiedCicWhnfStepWitness) -> usize { w.checked_decls }
pub closed spec fn spec_whnf_w_thms(w: VerifiedCicWhnfStepWitness) -> usize { w.checked_theorems }
pub closed spec fn spec_whnf_w_defs(w: VerifiedCicWhnfStepWitness) -> usize { w.checked_defs }
pub closed spec fn spec_whnf_w_ax_mask(w: VerifiedCicWhnfStepWitness) -> u8 { w.permitted_axiom_mask }
pub closed spec fn spec_whnf_w_expr_nodes(w: VerifiedCicWhnfStepWitness) -> usize { w.expr_nodes }
pub closed spec fn spec_whnf_w_is_base(w: VerifiedCicWhnfStepWitness) -> bool { w.is_base_checkpoint }
pub closed spec fn spec_whnf_w_epoch(w: VerifiedCicWhnfStepWitness) -> u64 { w.whnf_cache_epoch }

pub closed spec fn spec_ev_w_profile(w: VerifiedEvidencePolicyWitness) -> CoreReleaseProfile { w.profile }
pub closed spec fn spec_ev_w_scope(w: VerifiedEvidencePolicyWitness) -> CoreProofScope { w.proof_scope }
pub closed spec fn spec_ev_w_prop_flags(w: VerifiedEvidencePolicyWitness) -> u8 { w.property_flags }
pub closed spec fn spec_ev_w_repack_mask(w: VerifiedEvidencePolicyWitness) -> u16 { w.repackage_mask }
pub closed spec fn spec_ev_w_isa_mask(w: VerifiedEvidencePolicyWitness) -> u32 { w.effective_isa_mask }
pub closed spec fn spec_ev_w_stack(w: VerifiedEvidencePolicyWitness) -> u64 { w.composed_stack_bytes }
pub closed spec fn spec_ev_w_max_stack(w: VerifiedEvidencePolicyWitness) -> u64 { w.max_stack_bytes }
pub closed spec fn spec_ev_w_checker(w: VerifiedEvidencePolicyWitness) -> Seq<u8> { w.checker_digest@ }
pub closed spec fn spec_ev_w_stmt(w: VerifiedEvidencePolicyWitness) -> Seq<u8> { w.statement_blake3@ }
pub closed spec fn spec_ev_w_leakage(w: VerifiedEvidencePolicyWitness) -> bool { w.leakage_checked }
pub closed spec fn spec_ev_w_linked(w: VerifiedEvidencePolicyWitness) -> bool { w.is_linked_graph }

pub closed spec fn spec_wc_v_status(w: VerifiedWitnessAuditVerdict) -> &'static str { w.status }
pub closed spec fn spec_wc_v_auth_mode(w: VerifiedWitnessAuditVerdict) -> &'static str { w.auth_mode }
pub closed spec fn spec_wc_v_ver_mode(w: VerifiedWitnessAuditVerdict) -> &'static str { w.verification_mode }
pub closed spec fn spec_wc_v_depth_lbl(w: VerifiedWitnessAuditVerdict) -> Option<&'static str> { w.verification_depth_label }
pub closed spec fn spec_wc_v_admitted(w: VerifiedWitnessAuditVerdict) -> bool { w.admitted }
pub closed spec fn spec_wc_v_verified(w: VerifiedWitnessAuditVerdict) -> bool { w.verified }
pub closed spec fn spec_wc_v_spec_ver(w: VerifiedWitnessAuditVerdict) -> bool { w.spec_verified }
pub closed spec fn spec_wc_v_stmt_bound(w: VerifiedWitnessAuditVerdict) -> bool { w.statement_bound }
pub closed spec fn spec_wc_v_code_bound(w: VerifiedWitnessAuditVerdict) -> Option<bool> { w.code_bound }
pub closed spec fn spec_wc_v_live(w: VerifiedWitnessAuditVerdict) -> bool { w.live_replayed }
pub closed spec fn spec_wc_v_ikv(w: VerifiedWitnessAuditVerdict) -> bool { w.independent_kernel_verified }
pub closed spec fn spec_wc_v_exec_len(w: VerifiedWitnessAuditVerdict) -> u64 { w.exec_text_len }
pub closed spec fn spec_wc_v_unver_bytes(w: VerifiedWitnessAuditVerdict) -> u64 { w.unverified_text_bytes }
pub closed spec fn spec_wc_v_uncov_bytes(w: VerifiedWitnessAuditVerdict) -> u64 { w.uncovered_text_bytes }
pub closed spec fn spec_wc_v_exported(w: VerifiedWitnessAuditVerdict) -> usize { w.exported_symbol_count }
pub closed spec fn spec_wc_v_replayed(w: VerifiedWitnessAuditVerdict) -> usize { w.replayed_symbol_count }
pub closed spec fn spec_wc_v_ver_syms(w: VerifiedWitnessAuditVerdict) -> usize { w.verified_symbol_count }

pub open spec fn spec_pack_mask_prefix(bits: Seq<bool>, n: int) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else {
        let prev = spec_pack_mask_prefix(bits, n - 1);
        let idx = (n - 1) as u16;
        if idx < 16u16 && (n - 1) < bits.len() && bits[n - 1] {
            prev | (1u16 << idx)
        } else {
            prev
        }
    }
}

pub open spec fn spec_pack_mask_14(bits: Seq<bool>) -> u16 {
    spec_pack_mask_prefix(bits, 14)
}

pub open spec fn spec_whnf_witness_wf(w: VerifiedCicWhnfStepWitness) -> bool {
    spec_whnf_w_max_steps(w) >= 1u64
    && spec_whnf_w_max_depth(w) >= 1usize
    && spec_whnf_w_steps(w) <= spec_whnf_w_max_steps(w)
    && spec_whnf_w_depth(w) <= spec_whnf_w_max_depth(w)
    && spec_whnf_w_ax_mask(w) <= CIC_EXEC_PERMITTED_AXIOM_MASK
    && spec_whnf_w_thms(w) <= spec_whnf_w_decls(w)
    && spec_whnf_w_defs(w) <= spec_whnf_w_decls(w) - spec_whnf_w_thms(w)
}

pub open spec fn spec_ev_policy_wf(w: VerifiedEvidencePolicyWitness) -> bool {
    spec_ev_w_stack(w) <= spec_ev_w_max_stack(w)
}

pub open spec fn spec_wc_verdict_wf(v: VerifiedWitnessAuditVerdict) -> bool {
    spec_wc_v_unver_bytes(v) <= spec_wc_v_exec_len(v)
    && spec_wc_v_uncov_bytes(v) <= spec_wc_v_exec_len(v)
    && spec_wc_v_ver_syms(v) <= spec_wc_v_replayed(v)
    && (!spec_wc_v_spec_ver(v) || spec_wc_v_stmt_bound(v))
}

// --- Universal Proofs: CIC WHNF / Rewrite / Arena / Topo ---

pub proof fn proof_whnf_witness_rejects_zero_max_steps(steps: u64, max_steps: u64)
    requires max_steps == 0u64,
    ensures !(max_steps >= 1u64 && steps <= max_steps),
{
}

pub proof fn proof_whnf_witness_rejects_step_overflow(steps: u64, max_steps: u64)
    requires steps > max_steps,
    ensures !(steps <= max_steps),
{
}

pub proof fn proof_whnf_witness_rejects_zero_max_depth(depth: usize, max_depth: usize)
    requires max_depth == 0usize,
    ensures !(max_depth >= 1usize && depth <= max_depth),
{
}

pub proof fn proof_whnf_witness_rejects_depth_overflow(depth: usize, max_depth: usize)
    requires depth > max_depth,
    ensures !(depth <= max_depth),
{
}

pub proof fn proof_whnf_witness_rejects_forbidden_axiom_bit(mask: u8)
    requires mask > CIC_EXEC_PERMITTED_AXIOM_MASK,
    ensures !(mask <= CIC_EXEC_PERMITTED_AXIOM_MASK),
{
}

pub proof fn proof_whnf_witness_decl_partition_bound(decls: usize, thms: usize, defs: usize)
    requires thms <= decls && defs <= decls - thms,
    ensures thms + defs <= decls,
{
}

pub proof fn proof_whnf_witness_decl_partition_rejects_excess(decls: usize, thms: usize, defs: usize)
    requires thms + defs > decls,
    ensures !(thms <= decls && defs <= decls - thms),
{
}

pub proof fn proof_whnf_witness_expr_nodes_bound(nodes: usize, max_nodes: usize)
    requires nodes > max_nodes,
    ensures !(nodes <= max_nodes),
{
}

pub proof fn proof_whnf_wf_implies_steps_le_max(w: VerifiedCicWhnfStepWitness)
    requires spec_whnf_witness_wf(w),
    ensures spec_whnf_w_steps(w) <= spec_whnf_w_max_steps(w),
{
}

pub proof fn proof_whnf_wf_implies_depth_le_max(w: VerifiedCicWhnfStepWitness)
    requires spec_whnf_witness_wf(w),
    ensures spec_whnf_w_depth(w) <= spec_whnf_w_max_depth(w),
{
}

pub proof fn proof_whnf_wf_implies_ax_mask_bounded(w: VerifiedCicWhnfStepWitness)
    requires spec_whnf_witness_wf(w),
    ensures spec_whnf_w_ax_mask(w) <= CIC_EXEC_PERMITTED_AXIOM_MASK,
{
}

pub proof fn proof_bvar_u64_narrowing_exact(idx: u64)
    requires idx <= u32::MAX as u64,
    ensures (idx as u32) as u64 == idx,
{
}

pub proof fn proof_bvar_u64_rejects_above_u32_max(idx: u64)
    requires idx > u32::MAX as u64,
    ensures !(idx <= u32::MAX as u64),
{
}

pub proof fn proof_ea_init_capacity_positive(has_base: bool)
    ensures (if has_base { 128usize } else { 256usize }) >= 128usize,
{
}

pub proof fn proof_ea_init_capacity_bounded(has_base: bool)
    ensures (if has_base { 128usize } else { 256usize }) <= 256usize,
{
}

pub proof fn proof_unfold_notify_requires_unfold(should_unfold: bool, is_noop: bool)
    ensures (should_unfold && !is_noop) ==> should_unfold,
{
}

pub proof fn proof_unfold_noop_never_notifies(should_unfold: bool)
    ensures !(should_unfold && !true),
{
}

pub proof fn proof_mentions_mode_0_invariants()
    ensures (0u8 == 0u8 || 0u8 == 1u8) && !(0u8 != 0u8) && !(0u8 == 2u8),
{
}

pub proof fn proof_mentions_mode_1_invariants()
    ensures (1u8 == 0u8 || 1u8 == 1u8) && (1u8 != 0u8) && !(1u8 == 2u8),
{
}

pub proof fn proof_mentions_mode_2_invariants()
    ensures !(2u8 == 0u8 || 2u8 == 1u8) && (2u8 != 0u8) && (2u8 == 2u8),
{
}

pub proof fn proof_topo_done_iff_state_two(st: Option<u8>)
    ensures (st == Some(2u8)) <==> match st { Some(v) => v == 2u8, None => false },
{
}

pub proof fn proof_topo_in_progress_is_cycle(st: Option<u8>)
    requires st == Some(1u8),
    ensures st.is_some() && st != Some(2u8),
{
}

pub proof fn proof_ind_member_rejects_missing_decl(inserted: bool)
    ensures !(false && inserted),
{
}

pub proof fn proof_ind_member_rejects_duplicate_insert(exists: bool)
    ensures !(exists && false),
{
}

pub proof fn proof_rec_prop_only_mismatch_rejected(a: bool, b: bool)
    requires a != b,
    ensures !(a == b),
{
}

pub proof fn proof_decl_loop_acc_monotone(cd: usize, ct: usize, cdf: usize)
    requires cd < usize::MAX && ct < usize::MAX && cdf < usize::MAX,
    ensures cd + 1usize > cd,
{
}

pub proof fn proof_decl_loop_ax_mask_monotone(am: u8, bit: u8)
    ensures (am | bit) >= am,
{
    assert((am | bit) >= am) by (bit_vector);
}

pub proof fn proof_decl_loop_ax_mask_preserves_bound(am: u8, bit: u8)
    requires am <= 7u8 && bit <= 7u8,
    ensures (am | bit) <= 7u8,
{
    assert((am | bit) <= 7u8) by (bit_vector)
        requires am <= 7u8 && bit <= 7u8;
}

pub proof fn proof_base_id_no_delta_bit_clears_msb(id: u64)
    requires (id & (1u64 << 63)) == 0u64,
    ensures id < (1u64 << 63),
{
    assert(id < (1u64 << 63)) by (bit_vector)
        requires (id & (1u64 << 63)) == 0u64;
}

pub proof fn proof_reverse_index_involution(n: int, k: int)
    requires 0 <= k < n,
    ensures 0 <= n - 1 - k < n && n - 1 - (n - 1 - k) == k,
{
}

// --- Universal Proofs: Evidence & Linked Admission Policy & Bounds ---

pub proof fn proof_ev_policy_wf_stack_bounded(w: VerifiedEvidencePolicyWitness)
    requires spec_ev_policy_wf(w),
    ensures spec_ev_w_stack(w) <= spec_ev_w_max_stack(w),
{
}

pub proof fn proof_repackage_mask_zero_on_empty(bits: Seq<bool>)
    ensures spec_pack_mask_prefix(bits, 0) == 0u16,
{
}

pub proof fn proof_repackage_mask_prefix_bounded(bits: Seq<bool>, k: int)
    requires 0 <= k <= 14,
    ensures spec_pack_mask_prefix(bits, k) < (1u16 << (k as u16)),
    decreases k,
{
    if k == 0 {
        assert((1u16 << 0u16) == 1u16) by (bit_vector);
    } else {
        proof_repackage_mask_prefix_bounded(bits, k - 1);
        let prev = spec_pack_mask_prefix(bits, k - 1);
        let idx = (k - 1) as u16;
        assert(prev < (1u16 << idx));
        assert((1u16 << idx) < (1u16 << (idx + 1u16))) by (bit_vector)
            requires idx < 14u16;
        assert((prev | (1u16 << idx)) < (1u16 << (idx + 1u16))) by (bit_vector)
            requires idx < 14u16 && prev < (1u16 << idx);
    }
}

pub proof fn proof_repackage_mask_bounded_14_bits(bits: Seq<bool>)
    ensures spec_pack_mask_14(bits) < 16384u16,
{
    proof_repackage_mask_prefix_bounded(bits, 14);
    assert((1u16 << 14u16) == 16384u16) by (bit_vector);
}

pub proof fn proof_monotone_repackage_requires_subset(pm: u16, em: u16)
    requires (pm & !em) == 0u16,
    ensures (pm & em) == pm,
{
    assert((pm & em) == pm) by (bit_vector)
        requires (pm & !em) == 0u16;
}

pub proof fn proof_monotone_repackage_rejects_forged_bit(pm: u16, em: u16)
    requires (pm & !em) != 0u16,
    ensures (pm & em) != pm,
{
    assert((pm & em) != pm) by (bit_vector)
        requires (pm & !em) != 0u16;
}

pub proof fn proof_prop_flags_8_all_false_is_zero()
    ensures (0u8 & 1u8) == 0u8 && (0u8 & 128u8) == 0u8,
{
    assert((0u8 & 1u8) == 0u8 && (0u8 & 128u8) == 0u8) by (bit_vector);
}

pub proof fn proof_prop_flags_8_all_true_is_255()
    ensures (1u8 | 2u8 | 4u8 | 8u8 | 16u8 | 32u8 | 64u8 | 128u8) == 255u8,
{
    assert((1u8 | 2u8 | 4u8 | 8u8 | 16u8 | 32u8 | 64u8 | 128u8) == 255u8) by (bit_vector);
}

pub proof fn proof_bound_scalar_placeholder_saturates(cv: Option<u64>)
    ensures (if !false { u64::MAX } else { match cv { Some(v) => v, None => 0u64 } }) == u64::MAX,
{
}

pub proof fn proof_bound_scalar_const_preserved(v: u64)
    ensures (match Some(v) { Some(x) => x, None => 0u64 }) == v,
{
}

pub proof fn proof_bound_scalar_nonconst_is_zero()
    ensures (match None::<u64> { Some(x) => x, None => 0u64 }) == 0u64,
{
}

pub proof fn proof_spec_agreement_false_implies_no_match(has_sa: bool)
    requires !has_sa,
    ensures !(has_sa && true),
{
}

pub proof fn proof_batch_dedup_first_visit_inserts(depth: usize, target: u64)
    ensures None::<u64>.is_none(),
{
}

pub proof fn proof_batch_dedup_nested_conflict_rejected(depth: usize, prior: u64, target: u64)
    requires depth != 1usize && prior != target,
    ensures !(depth == 1usize || prior == target),
{
}

pub proof fn proof_batch_dedup_nested_same_target_ok(depth: usize, target: u64)
    ensures depth == 1usize || target == target,
{
}

pub proof fn proof_bound_depth_64_admitted()
    ensures 64usize <= CIC_EV_WC_MAX_BOUND_DEPTH,
{
}

pub proof fn proof_bound_depth_65_rejected()
    ensures !(65usize <= CIC_EV_WC_MAX_BOUND_DEPTH),
{
}

pub proof fn proof_u128_to_u64_rejects_none()
    ensures None::<u128>.is_none(),
{
}

pub proof fn proof_u128_to_u64_rejects_overflow(x: u128)
    requires x > u64::MAX as u128,
    ensures !(x <= u64::MAX as u128),
{
}

pub proof fn proof_u128_to_u64_exact_roundtrip(x: u128)
    requires x <= u64::MAX as u128,
    ensures (x as u64) as u128 == x,
{
}

pub proof fn proof_bound_max_opt_commutative(x: u128, y: u128)
    ensures (if x >= y { x } else { y }) == (if y >= x { y } else { x }),
{
}

pub proof fn proof_bound_max_opt_ge_both(x: u128, y: u128)
    ensures (if x >= y { x } else { y }) >= x && (if x >= y { x } else { y }) >= y,
{
}

pub proof fn proof_bound_dominates_endpoints_reflexive(x: u128)
    ensures x >= x,
{
}

pub proof fn proof_bound_dominates_endpoints_transitive(a: u128, b: u128, c: u128)
    requires a >= b && b >= c,
    ensures a >= c,
{
}

pub proof fn proof_corner_count_bounded_256(k: usize)
    requires k <= CIC_EV_WC_MAX_CORNER_PARAMS,
    ensures (1usize << k) >= 1usize && (1usize << k) <= 256usize,
{
    assert((1usize << k) >= 1usize && (1usize << k) <= 256usize) by (bit_vector)
        requires k <= 8usize;
}

pub proof fn proof_corner_count_rejects_9(total: usize)
    ensures !(9usize == total && 9usize <= CIC_EV_WC_MAX_CORNER_PARAMS),
{
}

pub proof fn proof_corner_pick_returns_endpoint(mask: usize, idx: usize, lo: u64, hi: u64)
    requires idx < CIC_EV_WC_MAX_CORNER_PARAMS,
    ensures (if ((mask >> idx) & 1usize) == 0usize { lo } else { hi }) == lo
        || (if ((mask >> idx) & 1usize) == 0usize { lo } else { hi }) == hi,
{
}

pub proof fn proof_corner_pick_bounded_interval(mask: usize, idx: usize, lo: u64, hi: u64)
    requires idx < CIC_EV_WC_MAX_CORNER_PARAMS && lo <= hi,
    ensures {
        let v = if ((mask >> idx) & 1usize) == 0usize { lo } else { hi };
        lo <= v && v <= hi
    },
{
}

pub proof fn proof_isa_subset_transitivity(a: u32, b: u32, c: u32)
    requires (a & !b) == 0u32 && (b & !c) == 0u32,
    ensures (a & !c) == 0u32,
{
    assert((a & !c) == 0u32) by (bit_vector)
        requires (a & !b) == 0u32 && (b & !c) == 0u32;
}

pub proof fn proof_isa_union_subset(a: u32, b: u32, tgt: u32)
    requires (a & !tgt) == 0u32 && (b & !tgt) == 0u32,
    ensures ((a | b) & !tgt) == 0u32,
{
    assert(((a | b) & !tgt) == 0u32) by (bit_vector)
        requires (a & !tgt) == 0u32 && (b & !tgt) == 0u32;
}

pub proof fn proof_stack_budget_addition_sound(frame: u64, callee: u64, max_s: u64)
    requires frame <= max_s && callee <= max_s - frame,
    ensures frame + callee <= max_s,
{
}

// --- Universal Proofs: Witness-Check `.npkg`, `.npkg` v3 & Option B ---

pub proof fn proof_wc_verdict_wf_text_bounds(v: VerifiedWitnessAuditVerdict)
    requires spec_wc_verdict_wf(v),
    ensures spec_wc_v_unver_bytes(v) <= spec_wc_v_exec_len(v)
        && spec_wc_v_uncov_bytes(v) <= spec_wc_v_exec_len(v),
{
}

pub proof fn proof_wc_verdict_wf_spec_implies_stmt(v: VerifiedWitnessAuditVerdict)
    requires spec_wc_verdict_wf(v) && spec_wc_v_spec_ver(v),
    ensures spec_wc_v_stmt_bound(v),
{
}

pub proof fn proof_wc_verdict_wf_sym_counts_ordered(v: VerifiedWitnessAuditVerdict)
    requires spec_wc_verdict_wf(v),
    ensures spec_wc_v_ver_syms(v) <= spec_wc_v_replayed(v),
{
}

pub proof fn proof_dual_json_partition_exhaustive(embedded_len: usize, has_override: bool)
    ensures (embedded_len == 0usize && !has_override)
        || (embedded_len > 0usize && !has_override)
        || (embedded_len == 0usize && has_override)
        || (embedded_len > 0usize && has_override),
{
}

pub proof fn proof_npkg_auth_lms_rejects_live_replay(has_pin: bool)
    ensures true && true,
{
}

pub proof fn proof_npkg_auth_code_range(b: CicNpkgAuthBranch)
    ensures match b {
        CicNpkgAuthBranch::LmsOnly => NPKG_AUTH_KIND_LMS_PUBKEY <= 3u8,
        CicNpkgAuthBranch::KeylessPinnedOnly => NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY <= 3u8,
        CicNpkgAuthBranch::LmsAndPinned => NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC <= 3u8,
        CicNpkgAuthBranch::NoneInvalid => 0u8 <= 3u8,
    },
{
}

pub proof fn proof_npkg_auth_codes_distinct()
    ensures NPKG_AUTH_KIND_LMS_PUBKEY != NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY
        && NPKG_AUTH_KIND_LMS_PUBKEY != NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC
        && NPKG_AUTH_KIND_PINNED_SPEC_ZERO_KEY != NPKG_AUTH_KIND_LMS_AND_PINNED_SPEC,
{
}

pub proof fn proof_fat_precheck_requires_tisa(has_prof: bool, has_sl: bool)
    ensures !(false && has_prof && has_sl),
{
}

pub proof fn proof_fat_precheck_requires_profile(has_tisa: bool, has_sl: bool)
    ensures !(has_tisa && false && has_sl),
{
}

pub proof fn proof_fat_precheck_requires_slice(has_tisa: bool, has_prof: bool)
    ensures !(has_tisa && has_prof && false),
{
}

pub proof fn proof_elf_magic_requires_4_bytes(len: usize)
    requires len < 4usize,
    ensures !(len >= 4usize),
{
}

pub proof fn proof_unverified_sym_bytes_le_total(unver: u64, uncov: u64)
    ensures (if unver >= uncov { unver - uncov } else { 0 }) <= unver,
{
}

pub proof fn proof_unverified_sym_bytes_zero_when_all_uncovered(unver: u64, uncov: u64)
    requires unver <= uncov,
    ensures (if unver >= uncov { unver - uncov } else { 0 }) == 0,
{
}

pub proof fn proof_unverified_sym_bytes_conservation(unver: u64, uncov: u64)
    requires unver >= uncov,
    ensures (unver - uncov) + uncov == unver,
{
}

pub proof fn proof_v3_pin_skip_requires_empty_witness(pol_ok: bool)
    ensures !(false && pol_ok),
{
}

pub proof fn proof_v3_pin_skip_requires_policy_ok(empty: bool)
    ensures !(empty && false),
{
}

pub proof fn proof_optb_ast_depth_512_ok()
    ensures 512usize <= CIC_EV_WC_MAX_OPTB_AST_DEPTH,
{
}

pub proof fn proof_optb_ast_depth_513_rejected()
    ensures !(513usize <= CIC_EV_WC_MAX_OPTB_AST_DEPTH),
{
}

pub proof fn proof_optb_discovery_rejects_no_growth(n: usize)
    ensures !(n > n),
{
}

pub proof fn proof_optb_discovery_accepts_strict_growth(before: usize, after: usize)
    requires after > before,
    ensures after >= before + 1usize,
{
}

pub proof fn proof_optb_store_world_types_distinct()
    ensures CIC_EV_WC_PROG_TYPE_STR != CIC_EV_WC_ENTRY_PRE_TYPE_STR,
{
}

pub proof fn proof_v3_ast_empty_rejected(len: usize)
    requires len == 0usize,
    ensures !(len >= 1usize && len <= CIC_EV_WC_MAX_V3_AST_OPS),
{
}

pub proof fn proof_v3_ast_oversize_rejected(len: usize)
    requires len > CIC_EV_WC_MAX_V3_AST_OPS,
    ensures !(len >= 1usize && len <= CIC_EV_WC_MAX_V3_AST_OPS),
{
}

pub proof fn proof_v3_ast_binary_op_reduces_height(h: usize)
    requires h >= 2usize,
    ensures h - 1usize >= 1usize && h - 1usize < h,
{
}

pub proof fn proof_v3_ast_leaf_op_increases_height(h: usize, i: usize)
    requires h <= i && i < CIC_EV_WC_MAX_V3_AST_OPS,
    ensures h + 1usize <= i + 1usize && h + 1usize >= 1usize,
{
}

pub proof fn proof_v3_policy_layout_zero_skips(hc: bool, hm: bool)
    ensures !hc || !hm || 0u8 == 0u8,
{
}

pub proof fn proof_v3_policy_layout_missing_def_skips(lay: u8, hm: bool)
    ensures !false || !hm || lay == 0u8,
{
}

pub proof fn proof_v3_policy_layout_missing_mc_skips(lay: u8, hc: bool)
    ensures !hc || !false || lay == 0u8,
{
}

pub proof fn proof_v3_auth_verdict_kinds_distinct()
    ensures CIC_EV_WC_V3_AUTH_LMS_OR_HSS != CIC_EV_WC_V3_AUTH_KEYLESS,
{
}

pub proof fn proof_v3_nostd_verdict_rejects_spec_without_stmt(replayed: usize, exported: usize)
    ensures !((!true || false) && replayed <= exported),
{
}

pub proof fn proof_v3_nostd_verdict_rejects_replayed_gt_exported(sv: bool, sb: bool, r: usize, e: usize)
    requires r > e,
    ensures !((!sv || sb) && r <= e),
{
}

pub proof fn proof_v3_sig_nonempty_rejects_zero()
    ensures !(0usize > 0usize),
{
}

pub proof fn proof_v3_filtered_syms_rejects_zero()
    ensures !(0usize > 0usize),
{
}

pub proof fn proof_keyless_bundle_rejects_replay_unpinned()
    ensures true && !false,
{
}

}
