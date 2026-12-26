//! Verus-verified Pure `#![no_std]` Zero-Dependency Option B DAG Builder/Merkle/AST,
//! CIC Environment/Cache/SCC/Topo/Checkpoint, and Witness-Envelope Codec Core
//! (`dag_cic_env_core`).
//!
//! Shifts remaining pure TCB invariants and engines from:
//! - `crates/noble-verify-core/src/option_b_dag.rs`
//! - `crates/noble-verify-core/src/lean_kernel_nostd.rs`
//! - `crates/noble-verify-core/src/witness_envelope.rs`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedDagBuilderWitness`] (minted ONLY by verified NDJSON DAG builder/audit
//!     validators; required live in `option_b_dag.rs`)
//!   - [`VerifiedCicEnvStateWitness`] (minted ONLY by verified CIC environment/topo/
//!     base-checkpoint/kernel-run validators; required live in `lean_kernel_nostd.rs`)
//!   - [`VerifiedEnvelopeCodecWitness`] (minted ONLY by verified strict-JSON/envelope
//!     custody/BLAKE3 codec validators; required live in `witness_envelope.rs`)
//! - Pure `#![no_std]` NDJSON/ExportDag AST/level/expr/Merkle/DH/tdig/BE/audit engines.
//! - Pure `#![no_std]` CIC arena/cache/decl-info/mentions/SCC/topo/checkpoint engines.
//! - Pure `#![no_std]` witness-envelope strict JSON parser, slot codec, and BLAKE3 digest.
//!
//! Single-source design: zero `assume`/`admit`/`external_body`, zero `unsafe`,
//! zero `#[allow]`, zero `#[cfg(test)]`, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::optb_dag_env_core::spec_env_witness_valid;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::option_b_dag_core::{spec_digest32_nonzero, MAX_NOSTD_EXPR_DEPTH};

use crate::lean_kernel_arena_core::{check_arena_alloc_capacity, ExprMeta, MemoCacheKind};
use crate::lean_kernel_level_core::LevelNode;
use crate::lean_kernel_whnf_core::CoreReducibilityHint;
use crate::tcb_parsers::cic_ev_wc_core::{
    cic_cache_get_mode, cic_cache_put_plan, cic_check_ind_member_unique,
    cic_ea_write_hashcons_slot, cic_mentions_mode_flags, cic_rec_first_all,
    cic_topo_dfs_classify_edge, cic_topo_root_done, CicTopoDfsStep, VerifiedCicWhnfStepWitness,
};
use crate::tcb_parsers::cic_kernel_exec_core::{
    cic_check_base_decl_ids_and_count, cic_check_topo_roots, cic_find_u32_in_multi,
    cic_hint_to_core, cic_ind_block_root, cic_is_ind_family_kind, cic_memo_kind_idx,
    cic_propagate_scc_axiom_masks, cic_rehash_arena_table, cic_scc_emit_dep, cic_scc_is_ind_block,
    cic_scc_kind_rank, cic_strip_rec_suffix, cic_topo_accumulate_decls, cic_validate_kernel_limits,
    CicExecCoreError, CicExprNodeCore, CicExprTag, CicKernelState, KernelCheckLimits,
    CIC_EXEC_PERMITTED_AXIOM_MASK,
};
use crate::tcb_parsers::cic_typecheck_core::{
    cic_ea_plan_alloc, CicCtorInfo, CicDeclHead, CicEaAllocPlan, CicIndInfo, CicRawLevel,
    CicRecInfo, CicRecRuleInfo,
};
use crate::tcb_parsers::export_dag_parse_core::check_ndjson_record_eof;
use crate::tcb_parsers::optb_dag_env_core::{
    dag_art_ok, dag_ax_cls, dag_ax_or, dag_base_pin, dag_cur_decl, dag_cur_u64, dag_dep_ok,
    dag_det_bytes, dag_expr_cdeps_step, dag_expr_hash_core, dag_hash_level_el, dag_mono_ok,
    dag_seg_is_str, dag_tbl_ok, dag_tdig_enter, dag_tdig_memo, dag_thm_fin,
    dag_verify_table_and_meta, env_custody, env_digest, env_map_strict_json_err_class,
    env_slot_tag, env_u64_cls, DagAxiomCheckOutcome, DagDetailRef, DagExprRef, DagTdigEnter,
    DagVastStep, SlotLocationTag, StrictJsonErrClass, StrictJsonScanner, StrictJsonTok,
    VerifiedDagExprTableWitness, VerifiedDagTheoremShapeWitness, VerifiedWitnessEnvelopeWitness,
    WitnessEnvCoreError, MAX_STRICT_JSON_DEPTH,
};
use crate::tcb_parsers::option_b_dag_core::{
    check_export_expr_depth, check_export_raw_len, check_level_nat_bound, optb_cmp_seg_elem,
    optb_digest32_nonzero, optb_encode_expr_domain_tag, optb_encode_name_seg_header,
    optb_hash_expr_bvar, optb_hash_expr_lit, optb_hash_expr_sort, optb_parse_ndjson_line_record,
    verify_ind_block_header, BeEvalMachine, BeNodeView, BeStepAction, BeTask, BinderInfo,
    ByteListLayout, DeclHashMode, ExportDeclKind, ExportLevel, JsonCursorCore, OptionBDagCoreError,
    ParsedDeclObj, ParsedNdjsonRecord, QuotKind, RawParsedExpr, RawParsedLevel, ReducibilityHint,
    VerifiedBaseClosureAuditWitness, MAX_OPTB_MDATA_HOPS, OPTB_PERMITTED_AXIOM_MASK_MAX,
};
use crate::tcb_parsers::strict_json_core::{validate_strict_json_document, StrictJsonCoreError};
use crate::text_early_cutoff::blake3_hash_nostd;

// ============================================================================
// Section 1: Constants, Single-Line Type Aliases & Closed POD Types
// ============================================================================

/// Maximum MData unwrap hops enforced by [`dag_strip_mdata_core`] (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_MAX_MDATA_HOPS: usize = MAX_OPTB_MDATA_HOPS;

/// Maximum recursion fuel for AST/Merkle/tdig traversals (`513`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_MAX_REC_FUEL: usize = 513usize;

/// Maximum worklist fuel for `cdeps` and topological DFS loops (`16_777_216`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_MAX_WORK_FUEL: usize = 16_777_216usize;

/// Maximum permitted axiom bitmask (`0x07`: `propext | Classical.choice | Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_PERMITTED_AXIOM_MASK: u8 = CIC_EXEC_PERMITTED_AXIOM_MASK;

/// Exact number of CIC memo cache tiers (`3`: whnf / whnf_core / infer).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_CACHE_SLOTS: usize = 3usize;

/// Maximum number of optional sections in `WitnessEnvelopeV1` (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_MAX_ENVELOPE_SECTIONS: usize = 4usize;

/// Maximum recursion fuel for strict JSON parsing (`MAX_STRICT_JSON_DEPTH + 2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_MAX_JSON_FUEL: usize = 34usize;

/// Maximum byte-list evaluator step fuel (`16_777_216`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_MAX_BE_FUEL: usize = 16_777_216usize;

/// Canonical JSON opening fragment for `SlotWitnessEntry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_PREFIX_OPEN: &'static str = "{\"slot\":";

/// Canonical JSON middle fragment before slot kind in `SlotWitnessEntry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_KIND_MID: &'static str = ",\"kind\":";

/// Canonical JSON fragment for `SlotLocationTag::Reg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_REG_MID: &'static str = "\"reg\",\"reg\":";

/// Canonical JSON fragment for `SlotLocationTag::Stack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_STACK_MID: &'static str = "\"stack\",\"rbp_offset\":";

/// Canonical JSON fragment for `SlotLocationTag::Const`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_CONST_MID: &'static str = "\"const\",\"value\":";

/// Canonical JSON fragment for `SlotLocationTag::Folded`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_FOLDED_END: &'static str = "\"folded\"}";

/// Canonical JSON fragment for `SlotLocationTag::Dead`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_SLOT_DEAD_END: &'static str = "\"dead\"}";

/// Canonical JSON literal for `null`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_JSON_NULL: &'static str = "null";

/// Canonical Lean recursor suffix (`".rec"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DAG_CIC_ENV_REC_SUFFIX: &'static str = ".rec";

/// Single-line alias for transitive declaration digest results `(digest, saw_cycle)`.
pub type DagTdigRes = ([u8; 32], bool);

/// Single-line alias for DAG audit completion `(thm_witness, audit_witness, builder_witness)`.
pub type DagAuditFinRes = (
    VerifiedDagTheoremShapeWitness,
    VerifiedBaseClosureAuditWitness,
    VerifiedDagBuilderWitness,
);

/// Single-line alias for 5-tuple DAG builder table counts `[names, levels, exprs, decls, top]`.
pub type DagBuilderCounts = [usize; 5];

/// Single-line alias for a borrowed Lean name segment `(kind, bytes, num)`.
pub type DagSegElem<'a> = (u8, &'a [u8], u64);

/// Single-line alias for witness-envelope digest results `(digest, codec_witness)`.
pub type EnvCodecDigestRes = ([u8; 32], VerifiedEnvelopeCodecWitness);

/// Single-line alias for strict JSON parse results `(value, codec_witness)`.
pub type EnvCodecParseRes<V> = (V, VerifiedEnvelopeCodecWitness);

/// Single-line alias for `SlotWitnessEntry` decoded payload `(slot, tag, stack_off, const_val)`.
pub type EnvDecodedSlot = (u32, SlotLocationTag, u32, u64);

/// Single-line alias for slot kind classification `(tag, allowed_keys)`.
pub type EnvSlotKindSpec = (SlotLocationTag, &'static [&'static str]);

/// Single-line alias for axiom pinning results `(permitted_axiom_mask, count)`.
pub type DagAxiomPinRes = (u8, usize);

/// Single-line alias for base checkpoint decl counters `(checked_theorems, checked_defs)`.
pub type CicEnvDeclPair = (usize, usize);

/// Single-line alias for CIC cache lookup plan `(use_closed, decl_slot_a, decl_slot_b)`.
pub type CicEnvCachePlan = (bool, u8, u8);

/// Single-line alias for `(bool, [bool; 3], u32)` cache put decision.
pub type CicEnvCachePutRes = (bool, [bool; 3], u32);

/// Single-line alias for `(name, type_expr, hints, quot_kind, ind_id)` decl core check.
pub type DagDeclCoreOut = (u32, u64, ReducibilityHint, QuotKind, u64);

/// Single-line alias for `(kind_tag, name, binder_info, ty, val, body, nondep)`.
pub type DagBinderOut = (u8, u32, BinderInfo, u64, u64, u64, bool);

/// Closed error enum for pinned-axiom classification during export parsing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAxiomPinErr {
    Core(OptionBDagCoreError),
    Forbidden(u32),
    ForgedDigest(u32, [u8; 32]),
}

/// Pure `#![no_std]` Verus-verified POD recursor rule triple `(ctor, nfields, rhs)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagRecRuleCore {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u64,
}

/// Closed POD summary of an `ExportDecl` header for Verus-verified DH/tdig traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagDeclMeta {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub type_expr: u64,
    pub value_expr: Option<u64>,
    pub rec_rules_len: usize,
}

/// Closed POD node view for recursive universe-level AST matching (`dag_lvl_match_ast`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagLvlAstNode<'a> {
    Zero,
    Succ(usize),
    Max(usize, usize),
    IMax(usize, usize),
    Param(&'a [u8]),
}

/// Closed POD child-navigation descriptor for recursive `vast` matching.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAstChildren {
    None,
    One(usize),
    Two(usize, usize),
    Three(usize, usize, usize),
    ConstLevels(usize),
}

/// Closed POD node view for bounded `Ast::visit_consts` traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAstVisitNode<'a> {
    Skip,
    Const(&'a [u8]),
    Bin(usize, usize),
    Let(usize, usize, usize),
    Proj(&'a [u8], usize),
}

/// Closed POD view of an expected definition entry during `audit_body`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagExpectedDefSpec {
    ExactAst,
    ByteList {
        layout: ByteListLayout,
        expected_blake3: [u8; 32],
        expected_len: usize,
    },
}

/// Closed POD metadata for CIC `decl_head` construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicEnvDeclMeta {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub lp_len: usize,
    pub type_expr: u64,
    pub value_expr: Option<u64>,
    pub quot_kind: Option<QuotKind>,
    pub is_delta: bool,
    pub is_rec: bool,
    pub is_def: bool,
}

/// Closed POD metadata for CIC `ind_info` construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicEnvIndMeta {
    pub name: u32,
    pub type_expr: u64,
    pub num_params: u64,
    pub num_indices: u64,
    pub all_len: usize,
    pub ctors_len: usize,
    pub lp_len: usize,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub num_nested: u64,
    pub has_val: bool,
    pub is_delta: bool,
    pub is_pinned_nested: bool,
}

/// Closed POD metadata for CIC `ctor_info` construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicEnvCtorMeta {
    pub name: u32,
    pub type_expr: u64,
    pub induct: u32,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
    pub lp_len: usize,
    pub has_val: bool,
    pub is_delta: bool,
    pub is_pinned_nested: bool,
}

/// Closed POD metadata for CIC `rec_info` construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicEnvRecMeta {
    pub name: u32,
    pub all_len: usize,
    pub first_all: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules_len: usize,
    pub lp_len: usize,
    pub k: bool,
    pub has_val: bool,
    pub is_delta: bool,
    pub is_pinned_nested: bool,
    pub first_all_pinned_nested: bool,
}

// ============================================================================
// Section 2: Three Private-Field Sealed Witnesses (+6 compile_fail,E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified NDJSON Option B
/// DAG builder validators in [`crate::tcb_parsers::dag_cic_env_core`].
///
/// Proves `raw_len <= max_bytes`, non-zero `raw_blake3`, `name_count >= 1`,
/// `level_count >= 1`, `top_level_decl_count <= decl_count`, `lines_ingested >= 1`,
/// and `expr_hashes_verified == true`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness;
/// let _forged = VerifiedDagBuilderWitness {
///     raw_len: 16,
///     max_bytes: 1024,
///     raw_blake3: [1u8; 32],
///     name_count: 1,
///     level_count: 1,
///     expr_count: 1,
///     decl_count: 1,
///     top_level_decl_count: 1,
///     lines_ingested: 1,
///     expr_hashes_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness;
/// fn steal(w: VerifiedDagBuilderWitness) -> usize {
///     let VerifiedDagBuilderWitness {
///         raw_len,
///         max_bytes: _,
///         raw_blake3: _,
///         name_count: _,
///         level_count: _,
///         expr_count: _,
///         decl_count: _,
///         top_level_decl_count: _,
///         lines_ingested: _,
///         expr_hashes_verified: _,
///     } = w;
///     raw_len
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDagBuilderWitness {
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
    name_count: usize,
    level_count: usize,
    expr_count: usize,
    decl_count: usize,
    top_level_decl_count: usize,
    lines_ingested: usize,
    expr_hashes_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDagBuilderWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_raw_len(*self)))]
    pub const fn raw_len(&self) -> usize {
        self.raw_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_max_bytes(*self)))]
    pub const fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_dag_bw_b3(*self)))]
    pub const fn raw_blake3(&self) -> [u8; 32] {
        self.raw_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_names(*self)))]
    pub const fn name_count(&self) -> usize {
        self.name_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_levels(*self)))]
    pub const fn level_count(&self) -> usize {
        self.level_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_exprs(*self)))]
    pub const fn expr_count(&self) -> usize {
        self.expr_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_decls(*self)))]
    pub const fn decl_count(&self) -> usize {
        self.decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_top_decls(*self)))]
    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_lines(*self)))]
    pub const fn lines_ingested(&self) -> usize {
        self.lines_ingested
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_bw_hashed(*self)))]
    pub const fn expr_hashes_verified(&self) -> bool {
        self.expr_hashes_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            res[0] == spec_dag_bw_names(*self)
            && res[1] == spec_dag_bw_levels(*self)
            && res[2] == spec_dag_bw_exprs(*self)
            && res[3] == spec_dag_bw_decls(*self)
            && res[4] == spec_dag_bw_top_decls(*self)
    ))]
    pub const fn counts(&self) -> DagBuilderCounts {
        [
            self.name_count,
            self.level_count,
            self.expr_count,
            self.decl_count,
            self.top_level_decl_count,
        ]
    }
}

/// Non-forgeable private-field witness minted ONLY by verified CIC environment,
/// topological sort, kernel execution, and base-checkpoint validators in
/// [`crate::tcb_parsers::dag_cic_env_core`].
///
/// Proves `checked_theorems + checked_defs <= checked_decls`,
/// `permitted_axiom_mask <= 0x07`, `expr_nodes_allocated <= max_expr_nodes`,
/// `steps_used <= max_steps`, `topo_sccs <= checked_decls`, and when
/// `is_base_checkpoint` holds, `base_decl_count >= 1 && base_closure_nonzero`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness;
/// let _forged = VerifiedCicEnvStateWitness {
///     base_decl_count: 1,
///     checked_decls: 1,
///     checked_theorems: 1,
///     checked_defs: 0,
///     permitted_axiom_mask: 0,
///     expr_nodes_allocated: 1,
///     max_expr_nodes: 1024,
///     steps_used: 1,
///     max_steps: 1024,
///     topo_sccs: 1,
///     is_base_checkpoint: false,
///     base_closure_nonzero: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness;
/// fn steal(w: VerifiedCicEnvStateWitness) -> usize {
///     let VerifiedCicEnvStateWitness {
///         base_decl_count: _,
///         checked_decls,
///         checked_theorems: _,
///         checked_defs: _,
///         permitted_axiom_mask: _,
///         expr_nodes_allocated: _,
///         max_expr_nodes: _,
///         steps_used: _,
///         max_steps: _,
///         topo_sccs: _,
///         is_base_checkpoint: _,
///         base_closure_nonzero: _,
///     } = w;
///     checked_decls
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicEnvStateWitness {
    base_decl_count: usize,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    expr_nodes_allocated: usize,
    max_expr_nodes: usize,
    steps_used: u64,
    max_steps: u64,
    topo_sccs: usize,
    is_base_checkpoint: bool,
    base_closure_nonzero: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicEnvStateWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_base_decls(*self)))]
    pub const fn base_decl_count(&self) -> usize {
        self.base_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_checked_decls(*self)))]
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_thms(*self)))]
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_defs(*self)))]
    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_ax_mask(*self)))]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_expr_nodes(*self)))]
    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_max_nodes(*self)))]
    pub const fn max_expr_nodes(&self) -> usize {
        self.max_expr_nodes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_steps(*self)))]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_max_steps(*self)))]
    pub const fn max_steps(&self) -> u64 {
        self.max_steps
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_sccs(*self)))]
    pub const fn topo_sccs(&self) -> usize {
        self.topo_sccs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_is_base(*self)))]
    pub const fn is_base_checkpoint(&self) -> bool {
        self.is_base_checkpoint
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cic_ew_closure_nz(*self)))]
    pub const fn base_closure_nonzero(&self) -> bool {
        self.base_closure_nonzero
    }
}

/// Non-forgeable private-field witness minted ONLY by verified witness-envelope
/// strict JSON parser, custody, and BLAKE3 codec validators in
/// [`crate::tcb_parsers::dag_cic_env_core`].
///
/// Proves `depth_reached <= max_depth <= MAX_STRICT_JSON_DEPTH`, `eof_consumed`,
/// and when schema-verified: `schema_v1_matched`, `1 <= section_count <= 4`,
/// `present_section_mask <= 0x0f`, and non-zero `digest_blake3` when hashed.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness;
/// let _forged = VerifiedEnvelopeCodecWitness {
///     raw_len: 32,
///     max_depth: 32,
///     depth_reached: 2,
///     present_section_mask: 1,
///     section_count: 1,
///     canonical_len: 32,
///     digest_blake3: [1u8; 32],
///     eof_consumed: true,
///     schema_v1_matched: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness;
/// fn steal(w: VerifiedEnvelopeCodecWitness) -> usize {
///     let VerifiedEnvelopeCodecWitness {
///         raw_len: _,
///         max_depth: _,
///         depth_reached: _,
///         present_section_mask: _,
///         section_count,
///         canonical_len: _,
///         digest_blake3: _,
///         eof_consumed: _,
///         schema_v1_matched: _,
///     } = w;
///     section_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedEnvelopeCodecWitness {
    raw_len: usize,
    max_depth: usize,
    depth_reached: usize,
    present_section_mask: u8,
    section_count: usize,
    canonical_len: usize,
    digest_blake3: [u8; 32],
    eof_consumed: bool,
    schema_v1_matched: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedEnvelopeCodecWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_raw_len(*self)))]
    pub const fn raw_len(&self) -> usize {
        self.raw_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_max_depth(*self)))]
    pub const fn max_depth(&self) -> usize {
        self.max_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_depth(*self)))]
    pub const fn depth_reached(&self) -> usize {
        self.depth_reached
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_sec_mask(*self)))]
    pub const fn present_section_mask(&self) -> u8 {
        self.present_section_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_sec_count(*self)))]
    pub const fn section_count(&self) -> usize {
        self.section_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_canon_len(*self)))]
    pub const fn canonical_len(&self) -> usize {
        self.canonical_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_env_cw_digest(*self)))]
    pub const fn digest_blake3(&self) -> [u8; 32] {
        self.digest_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_eof(*self)))]
    pub const fn eof_consumed(&self) -> bool {
        self.eof_consumed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_cw_schema_v1(*self)))]
    pub const fn schema_v1_matched(&self) -> bool {
        self.schema_v1_matched
    }
}

// ============================================================================
// Section 3: Ghost Spec Functions & Witness-Minting Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_dag_bw_raw_len(w: VerifiedDagBuilderWitness) -> usize {
    w.raw_len
}

pub closed spec fn spec_dag_bw_max_bytes(w: VerifiedDagBuilderWitness) -> usize {
    w.max_bytes
}

pub closed spec fn spec_dag_bw_b3(w: VerifiedDagBuilderWitness) -> Seq<u8> {
    w.raw_blake3@
}

pub closed spec fn spec_dag_bw_names(w: VerifiedDagBuilderWitness) -> usize {
    w.name_count
}

pub closed spec fn spec_dag_bw_levels(w: VerifiedDagBuilderWitness) -> usize {
    w.level_count
}

pub closed spec fn spec_dag_bw_exprs(w: VerifiedDagBuilderWitness) -> usize {
    w.expr_count
}

pub closed spec fn spec_dag_bw_decls(w: VerifiedDagBuilderWitness) -> usize {
    w.decl_count
}

pub closed spec fn spec_dag_bw_top_decls(w: VerifiedDagBuilderWitness) -> usize {
    w.top_level_decl_count
}

pub closed spec fn spec_dag_bw_lines(w: VerifiedDagBuilderWitness) -> usize {
    w.lines_ingested
}

pub closed spec fn spec_dag_bw_hashed(w: VerifiedDagBuilderWitness) -> bool {
    w.expr_hashes_verified
}

pub open spec fn spec_dag_bw_wf(w: VerifiedDagBuilderWitness) -> bool {
    spec_dag_bw_raw_len(w) <= spec_dag_bw_max_bytes(w)
        && spec_dag_bw_names(w) >= 1usize
        && spec_dag_bw_levels(w) >= 1usize
        && spec_dag_bw_top_decls(w) <= spec_dag_bw_decls(w)
        && spec_dag_bw_lines(w) >= 1usize
        && spec_dag_bw_hashed(w)
        && spec_digest32_nonzero(spec_dag_bw_b3(w))
}

pub closed spec fn spec_cic_ew_base_decls(w: VerifiedCicEnvStateWitness) -> usize {
    w.base_decl_count
}

pub closed spec fn spec_cic_ew_checked_decls(w: VerifiedCicEnvStateWitness) -> usize {
    w.checked_decls
}

pub closed spec fn spec_cic_ew_thms(w: VerifiedCicEnvStateWitness) -> usize {
    w.checked_theorems
}

pub closed spec fn spec_cic_ew_defs(w: VerifiedCicEnvStateWitness) -> usize {
    w.checked_defs
}

pub closed spec fn spec_cic_ew_ax_mask(w: VerifiedCicEnvStateWitness) -> u8 {
    w.permitted_axiom_mask
}

pub closed spec fn spec_cic_ew_expr_nodes(w: VerifiedCicEnvStateWitness) -> usize {
    w.expr_nodes_allocated
}

pub closed spec fn spec_cic_ew_max_nodes(w: VerifiedCicEnvStateWitness) -> usize {
    w.max_expr_nodes
}

pub closed spec fn spec_cic_ew_steps(w: VerifiedCicEnvStateWitness) -> u64 {
    w.steps_used
}

pub closed spec fn spec_cic_ew_max_steps(w: VerifiedCicEnvStateWitness) -> u64 {
    w.max_steps
}

pub closed spec fn spec_cic_ew_sccs(w: VerifiedCicEnvStateWitness) -> usize {
    w.topo_sccs
}

pub closed spec fn spec_cic_ew_is_base(w: VerifiedCicEnvStateWitness) -> bool {
    w.is_base_checkpoint
}

pub closed spec fn spec_cic_ew_closure_nz(w: VerifiedCicEnvStateWitness) -> bool {
    w.base_closure_nonzero
}

pub open spec fn spec_cic_ew_wf(w: VerifiedCicEnvStateWitness) -> bool {
    spec_cic_ew_thms(w) as int + spec_cic_ew_defs(w) as int <= spec_cic_ew_checked_decls(w) as int
        && spec_cic_ew_ax_mask(w) <= DAG_CIC_ENV_PERMITTED_AXIOM_MASK
        && spec_cic_ew_expr_nodes(w) <= spec_cic_ew_max_nodes(w)
        && spec_cic_ew_steps(w) <= spec_cic_ew_max_steps(w)
        && spec_cic_ew_sccs(w) <= spec_cic_ew_checked_decls(w)
        && (!spec_cic_ew_is_base(w)
            || (spec_cic_ew_base_decls(w) >= 1usize && spec_cic_ew_closure_nz(w)))
}

pub closed spec fn spec_env_cw_raw_len(w: VerifiedEnvelopeCodecWitness) -> usize {
    w.raw_len
}

pub closed spec fn spec_env_cw_max_depth(w: VerifiedEnvelopeCodecWitness) -> usize {
    w.max_depth
}

pub closed spec fn spec_env_cw_depth(w: VerifiedEnvelopeCodecWitness) -> usize {
    w.depth_reached
}

pub closed spec fn spec_env_cw_sec_mask(w: VerifiedEnvelopeCodecWitness) -> u8 {
    w.present_section_mask
}

pub closed spec fn spec_env_cw_sec_count(w: VerifiedEnvelopeCodecWitness) -> usize {
    w.section_count
}

pub closed spec fn spec_env_cw_canon_len(w: VerifiedEnvelopeCodecWitness) -> usize {
    w.canonical_len
}

pub closed spec fn spec_env_cw_digest(w: VerifiedEnvelopeCodecWitness) -> Seq<u8> {
    w.digest_blake3@
}

pub closed spec fn spec_env_cw_eof(w: VerifiedEnvelopeCodecWitness) -> bool {
    w.eof_consumed
}

pub closed spec fn spec_env_cw_schema_v1(w: VerifiedEnvelopeCodecWitness) -> bool {
    w.schema_v1_matched
}

pub open spec fn spec_env_cw_wf(w: VerifiedEnvelopeCodecWitness) -> bool {
    spec_env_cw_depth(w) <= spec_env_cw_max_depth(w)
        && spec_env_cw_max_depth(w) <= MAX_STRICT_JSON_DEPTH
        && spec_env_cw_eof(w)
        && spec_env_cw_sec_mask(w) <= 0x0fu8
        && spec_env_cw_sec_count(w) <= DAG_CIC_ENV_MAX_ENVELOPE_SECTIONS
        && (!spec_env_cw_schema_v1(w) || spec_env_cw_sec_count(w) >= 1usize)
}

pub open spec fn spec_pack_sec_mask_4(p0: bool, p1: bool, p2: bool, p3: bool) -> u8 {
    ((if p0 { 1u8 } else { 0u8 })
        | (if p1 { 2u8 } else { 0u8 })
        | (if p2 { 4u8 } else { 0u8 })
        | (if p3 { 8u8 } else { 0u8 }))
}

pub open spec fn spec_pack_sec_mask(p: [bool; 4]) -> u8 {
    spec_pack_sec_mask_4(p[0], p[1], p[2], p[3])
}

pub open spec fn spec_count_sec_mask(m: u8) -> usize {
    ((if (m & 1u8) != 0u8 { 1usize } else { 0usize })
        + (if (m & 2u8) != 0u8 { 1usize } else { 0usize })
        + (if (m & 4u8) != 0u8 { 1usize } else { 0usize })
        + (if (m & 8u8) != 0u8 { 1usize } else { 0usize })) as usize
}

pub open spec fn spec_slot_tag_code(t: SlotLocationTag) -> u8 {
    match t {
        SlotLocationTag::Reg => 0u8,
        SlotLocationTag::Stack => 1u8,
        SlotLocationTag::Const => 2u8,
        SlotLocationTag::Folded => 3u8,
        SlotLocationTag::Dead => 4u8,
    }
}

pub open spec fn spec_err_class_code(c: StrictJsonErrClass) -> u8 {
    match c {
        StrictJsonErrClass::Syntax => 0u8,
        StrictJsonErrClass::Overflow => 1u8,
        StrictJsonErrClass::Depth => 2u8,
        StrictJsonErrClass::Duplicate => 3u8,
    }
}

pub proof fn lemma_pack_sec_mask_4_bounded(b0: u8, b1: u8, b2: u8, b3: u8)
    requires
        b0 == 0u8 || b0 == 1u8,
        b1 == 0u8 || b1 == 2u8,
        b2 == 0u8 || b2 == 4u8,
        b3 == 0u8 || b3 == 8u8,
    ensures
        (b0 | b1 | b2 | b3) <= 0x0fu8,
{
    assert((b0 | b1 | b2 | b3) <= 0x0fu8) by (bit_vector)
        requires
            (b0 == 0u8 || b0 == 1u8)
                && (b1 == 0u8 || b1 == 2u8)
                && (b2 == 0u8 || b2 == 4u8)
                && (b3 == 0u8 || b3 == 8u8);
}

pub proof fn lemma_pack_sec_mask_bounded(p: [bool; 4])
    ensures
        spec_pack_sec_mask(p) <= 0x0fu8,
        spec_count_sec_mask(spec_pack_sec_mask(p)) <= 4usize,
{
    let b0: u8 = if p[0] { 1u8 } else { 0u8 };
    let b1: u8 = if p[1] { 2u8 } else { 0u8 };
    let b2: u8 = if p[2] { 4u8 } else { 0u8 };
    let b3: u8 = if p[3] { 8u8 } else { 0u8 };
    lemma_pack_sec_mask_4_bounded(b0, b1, b2, b3);
}

pub proof fn lemma_sec_mask_nonzero_iff_count_pos(m: u8)
    requires
        m <= 0x0fu8,
    ensures
        (m != 0u8) <==> (spec_count_sec_mask(m) >= 1usize),
{
    assert((m != 0u8) <==> (((m & 1u8) != 0u8) || ((m & 2u8) != 0u8) || ((m & 4u8) != 0u8) || ((m & 8u8) != 0u8))) by (bit_vector)
        requires m <= 0x0fu8;
}

pub proof fn lemma_ax_mask_or_closed(a: u8, b: u8)
    requires
        a <= OPTB_PERMITTED_AXIOM_MASK_MAX,
        b <= OPTB_PERMITTED_AXIOM_MASK_MAX,
    ensures
        (a | b) <= OPTB_PERMITTED_AXIOM_MASK_MAX,
{
    assert((a | b) <= 7u8) by (bit_vector)
        requires a <= 7u8 && b <= 7u8;
}

pub proof fn lemma_slot_tag_codes_distinct(a: SlotLocationTag, b: SlotLocationTag)
    ensures
        (spec_slot_tag_code(a) == spec_slot_tag_code(b)) <==> (a == b),
{
}

pub proof fn lemma_err_class_codes_distinct(a: StrictJsonErrClass, b: StrictJsonErrClass)
    ensures
        (spec_err_class_code(a) == spec_err_class_code(b)) <==> (a == b),
{
}

pub proof fn lemma_dag_bw_wf_implies_table_bounds(w: VerifiedDagBuilderWitness)
    requires
        spec_dag_bw_wf(w),
    ensures
        spec_dag_bw_raw_len(w) <= spec_dag_bw_max_bytes(w),
        spec_dag_bw_names(w) >= 1usize,
        spec_dag_bw_levels(w) >= 1usize,
        spec_dag_bw_top_decls(w) <= spec_dag_bw_decls(w),
        spec_dag_bw_lines(w) >= 1usize,
        spec_dag_bw_hashed(w),
{
}

pub proof fn lemma_cic_ew_wf_implies_budget_bounds(w: VerifiedCicEnvStateWitness)
    requires
        spec_cic_ew_wf(w),
    ensures
        spec_cic_ew_thms(w) <= spec_cic_ew_checked_decls(w),
        spec_cic_ew_defs(w) <= spec_cic_ew_checked_decls(w),
        spec_cic_ew_ax_mask(w) <= DAG_CIC_ENV_PERMITTED_AXIOM_MASK,
        spec_cic_ew_expr_nodes(w) <= spec_cic_ew_max_nodes(w),
        spec_cic_ew_steps(w) <= spec_cic_ew_max_steps(w),
        spec_cic_ew_sccs(w) <= spec_cic_ew_checked_decls(w),
{
}

pub proof fn lemma_env_cw_wf_implies_depth_bounds(w: VerifiedEnvelopeCodecWitness)
    requires
        spec_env_cw_wf(w),
    ensures
        spec_env_cw_depth(w) <= MAX_STRICT_JSON_DEPTH,
        spec_env_cw_eof(w),
        spec_env_cw_sec_count(w) <= 4usize,
{
}

pub proof fn lemma_expr_depth_next_bounded(d: usize)
    requires
        d < MAX_NOSTD_EXPR_DEPTH,
    ensures
        d + 1usize <= MAX_NOSTD_EXPR_DEPTH,
{
}

pub proof fn lemma_digest_eq_reflexive(d: Seq<u8>)
    requires
        d.len() == 32,
    ensures
        spec_digest_eq(d, d),
{
}

} // verus!

// ============================================================================
// Section 4: Witness Minting & Cross-Seam Validation Functions
// ============================================================================

/// Pack 4 optional-section presence booleans into a 4-bit mask (`<= 0x0f`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_pack_sec_mask(present),
        res <= 0x0fu8,
))]
pub const fn env_codec_pack_section_mask(present: [bool; 4]) -> u8 {
    let b0 = if present[0] { 1u8 } else { 0u8 };
    let b1 = if present[1] { 2u8 } else { 0u8 };
    let b2 = if present[2] { 4u8 } else { 0u8 };
    let b3 = if present[3] { 8u8 } else { 0u8 };
    let m = b0 | b1 | b2 | b3;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_pack_sec_mask_bounded(present);
    }
    m
}

/// Count populated bits in a 4-bit section mask (`<= 4`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_count_sec_mask(mask),
        res <= DAG_CIC_ENV_MAX_ENVELOPE_SECTIONS,
))]
pub const fn env_codec_count_section_mask(mask: u8) -> usize {
    let c0 = if (mask & 1u8) != 0u8 { 1usize } else { 0usize };
    let c1 = if (mask & 2u8) != 0u8 { 1usize } else { 0usize };
    let c2 = if (mask & 4u8) != 0u8 { 1usize } else { 0usize };
    let c3 = if (mask & 8u8) != 0u8 { 1usize } else { 0usize };
    c0 + c1 + c2 + c3
}

/// Verify Option B NDJSON DAG builder invariants and mint [`VerifiedDagBuilderWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_dag_bw_wf(w)
                && spec_dag_bw_raw_len(w) == raw_len
                && spec_dag_bw_max_bytes(w) == max_bytes
                && spec_dag_bw_b3(w) == raw_blake3@
                && spec_dag_bw_names(w) == counts[0]
                && spec_dag_bw_levels(w) == counts[1]
                && spec_dag_bw_exprs(w) == counts[2]
                && spec_dag_bw_decls(w) == counts[3]
                && spec_dag_bw_top_decls(w) == counts[4]
                && spec_dag_bw_lines(w) == lines_ingested,
            Err(_) => true,
        }
))]
pub fn dag_verify_builder_final(
    any_record: bool,
    counts: DagBuilderCounts,
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
    lines_ingested: usize,
    expr_hashes_verified: bool,
) -> Result<VerifiedDagBuilderWitness, OptionBDagCoreError> {
    if !any_record || lines_ingested == 0usize || !expr_hashes_verified {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if raw_len > max_bytes {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if counts[0] == 0usize || counts[1] == 0usize || counts[4] > counts[3] {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if !optb_digest32_nonzero(&raw_blake3) {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if let Err(e) = dag_tbl_ok(any_record, counts, raw_len, max_bytes, raw_blake3) {
        return Err(e);
    }
    Ok(VerifiedDagBuilderWitness {
        raw_len,
        max_bytes,
        raw_blake3,
        name_count: counts[0],
        level_count: counts[1],
        expr_count: counts[2],
        decl_count: counts[3],
        top_level_decl_count: counts[4],
        lines_ingested,
        expr_hashes_verified: true,
    })
}

/// Convert a [`VerifiedDagBuilderWitness`] into a [`VerifiedDagExprTableWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_dag_bw_wf(*bw),
))]
pub fn dag_builder_to_table_witness(
    bw: &VerifiedDagBuilderWitness,
) -> Result<VerifiedDagExprTableWitness, OptionBDagCoreError> {
    dag_tbl_ok(
        true,
        bw.counts(),
        bw.raw_len(),
        bw.max_bytes(),
        bw.raw_blake3(),
    )
}

/// Verify Option B DAG builder invariants during `audit_body` and mint [`VerifiedDagBuilderWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_dag_bw_wf(w)
                && spec_dag_bw_raw_len(w) == raw_len
                && spec_dag_bw_max_bytes(w) == max_bytes
                && spec_dag_bw_b3(w) == raw_blake3@,
            Err(_) => true,
        }
))]
pub fn dag_verify_builder_for_audit(
    counts: DagBuilderCounts,
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
) -> Result<VerifiedDagBuilderWitness, OptionBDagCoreError> {
    let lines = if counts[4] > 0usize {
        counts[4]
    } else {
        1usize
    };
    dag_verify_builder_final(true, counts, raw_len, max_bytes, raw_blake3, lines, true)
}

/// Verify CIC environment state bounds and mint [`VerifiedCicEnvStateWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_cic_ew_wf(w)
                && spec_cic_ew_base_decls(w) == base_decl_count
                && spec_cic_ew_checked_decls(w) == checked_decls
                && spec_cic_ew_thms(w) == checked_theorems
                && spec_cic_ew_defs(w) == checked_defs
                && spec_cic_ew_ax_mask(w) == permitted_axiom_mask
                && spec_cic_ew_expr_nodes(w) == expr_nodes_allocated
                && spec_cic_ew_max_nodes(w) == max_expr_nodes
                && spec_cic_ew_steps(w) == steps_used
                && spec_cic_ew_max_steps(w) == max_steps
                && spec_cic_ew_sccs(w) == topo_sccs
                && spec_cic_ew_is_base(w) == is_base_checkpoint
                && spec_cic_ew_closure_nz(w) == base_closure_nonzero,
            Err(_) => true,
        }
))]
pub const fn cic_env_verify_state_witness(
    base_decl_count: usize,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    permitted_axiom_mask: u8,
    expr_nodes_allocated: usize,
    max_expr_nodes: usize,
    steps_used: u64,
    max_steps: u64,
    topo_sccs: usize,
    is_base_checkpoint: bool,
    base_closure_nonzero: bool,
) -> Result<VerifiedCicEnvStateWitness, CicExecCoreError> {
    if checked_theorems > checked_decls || checked_defs > checked_decls - checked_theorems {
        return Err(CicExecCoreError::DeclLimitExceeded);
    }
    if permitted_axiom_mask > DAG_CIC_ENV_PERMITTED_AXIOM_MASK {
        return Err(CicExecCoreError::ForbiddenAxiom);
    }
    if expr_nodes_allocated > max_expr_nodes {
        return Err(CicExecCoreError::AllocExceeded);
    }
    if steps_used > max_steps {
        return Err(CicExecCoreError::FuelExhausted);
    }
    if topo_sccs > checked_decls {
        return Err(CicExecCoreError::DeclLimitExceeded);
    }
    if is_base_checkpoint && (base_decl_count == 0usize || !base_closure_nonzero) {
        return Err(CicExecCoreError::UnknownConst);
    }
    Ok(VerifiedCicEnvStateWitness {
        base_decl_count,
        checked_decls,
        checked_theorems,
        checked_defs,
        permitted_axiom_mask,
        expr_nodes_allocated,
        max_expr_nodes,
        steps_used,
        max_steps,
        topo_sccs,
        is_base_checkpoint,
        base_closure_nonzero,
    })
}

/// Upgrade a [`VerifiedCicWhnfStepWitness`] + topological SCC count into a
/// [`VerifiedCicEnvStateWitness`] for standalone export-DAG kernel runs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_cic_ew_wf(w)
                && !spec_cic_ew_is_base(w)
                && spec_cic_ew_sccs(w) == topo_sccs
                && spec_cic_ew_max_nodes(w) == limits.max_expr_nodes
                && spec_cic_ew_max_steps(w) == limits.max_steps,
            Err(_) => true,
        }
))]
pub fn cic_env_verify_kernel_run(
    ww: &VerifiedCicWhnfStepWitness,
    topo_sccs: usize,
    limits: KernelCheckLimits,
) -> Result<VerifiedCicEnvStateWitness, CicExecCoreError> {
    if let Err(e) = cic_validate_kernel_limits(limits) {
        return Err(e);
    }
    cic_env_verify_state_witness(
        0usize,
        ww.checked_decls(),
        ww.checked_theorems(),
        ww.checked_defs(),
        ww.permitted_axiom_mask(),
        ww.expr_nodes(),
        limits.max_expr_nodes,
        ww.steps_used(),
        limits.max_steps,
        topo_sccs,
        false,
        false,
    )
}

/// Upgrade a [`VerifiedCicWhnfStepWitness`] + base closure digest into a
/// [`VerifiedCicEnvStateWitness`] for `BaseEnvCheckpoint` construction.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_cic_ew_wf(w)
                && spec_cic_ew_is_base(w)
                && spec_cic_ew_closure_nz(w)
                && spec_cic_ew_base_decls(w) == base_decl_count
                && spec_cic_ew_sccs(w) == topo_sccs
                && spec_cic_ew_max_nodes(w) == limits.max_expr_nodes
                && spec_cic_ew_max_steps(w) == limits.max_steps,
            Err(_) => true,
        }
))]
pub fn cic_env_verify_base_checkpoint_witness(
    ww: &VerifiedCicWhnfStepWitness,
    base_decl_count: usize,
    topo_sccs: usize,
    limits: KernelCheckLimits,
    base_closure_b3: &[u8; 32],
) -> Result<VerifiedCicEnvStateWitness, CicExecCoreError> {
    if let Err(e) = cic_validate_kernel_limits(limits) {
        return Err(e);
    }
    let nz = optb_digest32_nonzero(base_closure_b3);
    cic_env_verify_state_witness(
        base_decl_count,
        ww.checked_decls(),
        ww.checked_theorems(),
        ww.checked_defs(),
        ww.permitted_axiom_mask(),
        ww.expr_nodes(),
        limits.max_expr_nodes,
        ww.steps_used(),
        limits.max_steps,
        topo_sccs,
        true,
        nz,
    )
}

/// Verify strict RFC 8259 JSON parse completion and mint [`VerifiedEnvelopeCodecWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_env_cw_wf(w)
                && spec_env_cw_raw_len(w) == raw_len
                && spec_env_cw_max_depth(w) == max_depth
                && spec_env_cw_depth(w) == depth_reached
                && spec_env_cw_eof(w)
                && !spec_env_cw_schema_v1(w),
            Err(_) => true,
        }
))]
pub const fn env_codec_verify_parse_witness(
    raw_len: usize,
    max_depth: usize,
    depth_reached: usize,
    eof_consumed: bool,
) -> Result<VerifiedEnvelopeCodecWitness, StrictJsonErrClass> {
    if max_depth > MAX_STRICT_JSON_DEPTH || depth_reached > max_depth {
        return Err(StrictJsonErrClass::Depth);
    }
    if !eof_consumed {
        return Err(StrictJsonErrClass::Syntax);
    }
    Ok(VerifiedEnvelopeCodecWitness {
        raw_len,
        max_depth,
        depth_reached,
        present_section_mask: 0u8,
        section_count: 0usize,
        canonical_len: 0usize,
        digest_blake3: [0u8; 32],
        eof_consumed: true,
        schema_v1_matched: false,
    })
}

/// Verify a [`VerifiedWitnessEnvelopeWitness`] + non-empty canonical JSON bytes,
/// compute the domain-separated BLAKE3 digest, and mint [`VerifiedEnvelopeCodecWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_env_witness_valid(*ew),
    ensures
        match res {
            Ok((d, w)) =>
                spec_env_cw_wf(w)
                && spec_env_cw_schema_v1(w)
                && spec_env_cw_canon_len(w) == canonical_json@.len()
                && spec_env_cw_digest(w) == d@,
            Err(_) => true,
        }
))]
pub fn env_codec_verify_and_digest(
    ew: &VerifiedWitnessEnvelopeWitness,
    canonical_json: &[u8],
) -> Result<EnvCodecDigestRes, WitnessEnvCoreError> {
    if canonical_json.is_empty() {
        return Err(WitnessEnvCoreError::InvalidValue);
    }
    let mask = env_codec_pack_section_mask([
        ew.has_allocation(),
        ew.has_rewrite(),
        ew.has_dependency(),
        ew.has_layout(),
    ]);
    let cnt = env_codec_count_section_mask(mask);
    if cnt == 0usize {
        return Err(WitnessEnvCoreError::MissingField);
    }
    let d = env_digest(ew, canonical_json);
    let w = VerifiedEnvelopeCodecWitness {
        raw_len: canonical_json.len(),
        max_depth: MAX_STRICT_JSON_DEPTH,
        depth_reached: 0usize,
        present_section_mask: mask,
        section_count: cnt,
        canonical_len: canonical_json.len(),
        digest_blake3: d,
        eof_consumed: true,
        schema_v1_matched: true,
    };
    Ok((d, w))
}

/// Combine a strict-JSON parse [`VerifiedEnvelopeCodecWitness`] and a validated
/// [`VerifiedWitnessEnvelopeWitness`] into a schema-bound [`VerifiedEnvelopeCodecWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_env_cw_wf(w)
                && spec_env_cw_schema_v1(w)
                && spec_env_cw_eof(w),
            Err(_) => true,
        }
))]
pub const fn env_codec_finalize_from_strict_json(
    parse_w: &VerifiedEnvelopeCodecWitness,
    ew: &VerifiedWitnessEnvelopeWitness,
) -> Result<VerifiedEnvelopeCodecWitness, WitnessEnvCoreError> {
    if !parse_w.eof_consumed()
        || parse_w.max_depth() > MAX_STRICT_JSON_DEPTH
        || parse_w.depth_reached() > parse_w.max_depth()
    {
        return Err(WitnessEnvCoreError::InvalidValue);
    }
    let mask = env_codec_pack_section_mask([
        ew.has_allocation(),
        ew.has_rewrite(),
        ew.has_dependency(),
        ew.has_layout(),
    ]);
    let cnt = env_codec_count_section_mask(mask);
    if cnt == 0usize {
        return Err(WitnessEnvCoreError::MissingField);
    }
    Ok(VerifiedEnvelopeCodecWitness {
        raw_len: parse_w.raw_len(),
        max_depth: parse_w.max_depth(),
        depth_reached: parse_w.depth_reached(),
        present_section_mask: mask,
        section_count: cnt,
        canonical_len: 0usize,
        digest_blake3: [0u8; 32],
        eof_consumed: true,
        schema_v1_matched: true,
    })
}

// ============================================================================
// Section 5: Option B DAG Pure Engines (Segments, Merkle, DH, Tdig, BE, AST, Builder)
// ============================================================================

/// Pure `#![no_std]` sink trait for streaming `u64` array values parsed from NDJSON.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagU64Sink {
    fn sink_push_u64(&mut self, v: u64);
}

/// Pure `#![no_std]` sink trait for streaming bytes/scalars into a domain hasher.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagHashSink {
    fn hs_bytes(&mut self, bs: &[u8]);
    fn hs_u64(&mut self, v: u64);
}

/// Pure `#![no_std]` host trait for hashing any [`DagExprRef`] variant inside Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagExprHashHost {
    fn eh_lvl(&mut self, id: u64) -> Result<[u8; 32], OptionBDagCoreError>;
    fn eh_expr(&mut self, id: u64) -> Result<[u8; 32], OptionBDagCoreError>;
    fn eh_named_start(&mut self, tag: &[u8], name: u32, val: u64);
    fn eh_named_feed(&mut self, d: &[u8; 32]);
    fn eh_named_finish(&mut self) -> [u8; 32];
}

/// Pure `#![no_std]` read-only environment host for `smdata`, `cdeps`, and Merkle hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagEnvReadHost {
    fn dr_lv(&self, id: u64) -> Option<ExportLevel>;
    fn dr_ex(&self, id: u64) -> Option<DagExprRef<'_>>;
    fn dr_ed(&self, id: u64) -> Option<[u8; 32]>;
    fn dr_lk(&self, dotted: &str) -> Option<u32>;
}

/// Pure `#![no_std]` worklist host for `cdeps` dependency collection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagU64WorkHost {
    fn dw_pop(&mut self) -> Option<u64>;
    fn dw_push(&mut self, id: u64);
    fn dw_visit(&mut self, id: u64) -> bool;
    fn dw_dep_insert(&mut self, nm: u32);
}

/// Pure `#![no_std]` host trait for `lvl_merkle` and `expr_merkle` recursive hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagMerkleHost {
    fn mk_lv(&self, id: u64) -> Option<ExportLevel>;
    fn mk_lm_get(&self, id: u64) -> Option<[u8; 32]>;
    fn mk_lm_put(&mut self, id: u64, d: [u8; 32]);
    fn mk_hash_param_name(&self, nm: u32) -> [u8; 32];
    fn mk_ed_or_em_get(&self, id: u64) -> Option<[u8; 32]>;
    fn mk_em_put(&mut self, id: u64, d: [u8; 32]);
    fn mk_ex_tag(&self, id: u64) -> Option<DagExprRef<'_>>;
    fn mk_ex_const_u_at(&self, id: u64, idx: usize) -> u64;
    fn mk_named_start(&mut self, tag: &[u8], name: u32, val: u64);
    fn mk_named_feed(&mut self, d: &[u8; 32]);
    fn mk_named_finish(&mut self) -> [u8; 32];
}

/// Pure `#![no_std]` host trait for `DH` declaration header/detail hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagDhHost {
    fn dh_u(&mut self, bs: &[u8]);
    fn dh_u64(&mut self, v: u64);
    fn dh_fl(&mut self, v: bool);
    fn dh_cs(&mut self, s: &str);
    fn dh_hn(&mut self, nm: u32);
    fn dh_expr_merkle_and_deps(
        &mut self,
        id: u64,
        collect_deps: bool,
    ) -> Result<[u8; 32], OptionBDagCoreError>;
}

/// Pure `#![no_std]` host trait for recursive `tdig_env` transitive declaration digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagTdigHost {
    fn td_visiting_has(&self, nm: u32) -> bool;
    fn td_visiting_set(&mut self, nm: u32, active: bool);
    fn td_memo_get(&self, nm: u32) -> Option<[u8; 32]>;
    fn td_memo_put(&mut self, nm: u32, d: [u8; 32]);
    fn td_auth_insert(&mut self, nm: u32);
    fn td_has_decl(&self, nm: u32) -> bool;
    fn td_hash_cycle(&self, nm: u32) -> [u8; 32];
    fn td_push_frame(&mut self, nm: u32, det: bool) -> Result<usize, OptionBDagCoreError>;
    fn td_frame_dep_at(&self, dep_idx: usize) -> u32;
    fn td_frame_feed_dep(&mut self, dep: u32, digest: Option<[u8; 32]>);
    fn td_pop_frame_finish(&mut self) -> [u8; 32];
}

/// Pure `#![no_std]` host trait for `BE::run` byte-list evaluation loop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagBeHost {
    fn be_init(&mut self, first: BeTask) -> Result<BeEvalMachine, OptionBDagCoreError>;
    fn be_step(
        &mut self,
        m: &mut BeEvalMachine,
        nv: Option<BeNodeView>,
    ) -> Result<BeStepAction, OptionBDagCoreError>;
    fn be_emit(&mut self, b: u8);
    fn be_auth(&mut self, nm: u32) -> Result<(), OptionBDagCoreError>;
    fn be_fetch(&self, id: u64) -> BeNodeView;
}

/// Pure `#![no_std]` host trait for recursive `lvl_match` & `vast` structural AST matching.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagAstMatchHost {
    fn am_smdata(&self, id: u64) -> u64;
    fn am_lv(&self, id: u64) -> Option<ExportLevel>;
    fn am_lvl_param_eq(&self, nm: u32, lvl_idx: usize) -> bool;
    fn am_lvl_tag(&self, lvl_idx: usize) -> u8;
    fn am_lvl_push_child(&mut self, lvl_idx: usize, slot: usize) -> usize;
    fn am_vast_step(&mut self, act_id: u64, ast_idx: usize) -> Option<DagVastStep>;
    fn am_ast_push_child(&mut self, ast_idx: usize, slot: usize) -> usize;
    fn am_const_levels_len(&self, act_id: u64, ast_idx: usize) -> Option<usize>;
    fn am_const_level_pair(&mut self, act_id: u64, ast_idx: usize, pos: usize) -> (u64, usize);
}

/// Pure `#![no_std]` host trait for bounded `Ast::visit_consts` traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagAstVisitHost {
    fn av_pop(&mut self) -> Option<usize>;
    fn av_push(&mut self, idx: usize);
    fn av_expand(&mut self, idx: usize) -> (u8, [usize; 3], usize);
    fn av_visit(&mut self, idx: usize, is_proj: bool) -> Result<bool, u8>;
}

/// Pure `#![no_std]` host trait for NDJSON line ingestion and `ExportDag` construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagBuilderHost {
    fn bd_set_meta(
        &mut self,
        tr: &[u8],
        qs: usize,
        qe: usize,
        ln: usize,
    ) -> Result<(), OptionBDagCoreError>;
    fn bd_ingest_name(
        &mut self,
        tr: &[u8],
        id: u64,
        pre: u64,
        sp: Option<(usize, usize)>,
        val: u64,
        ln: usize,
    ) -> Result<(), OptionBDagCoreError>;
    fn bd_ingest_level(&mut self, id: u64, rl: RawParsedLevel) -> Result<(), OptionBDagCoreError>;
    fn bd_ingest_expr(
        &mut self,
        tr: &[u8],
        id: u64,
        re: RawParsedExpr,
        ln: usize,
    ) -> Result<(), OptionBDagCoreError>;
    fn bd_build_decl(
        &mut self,
        tr: &[u8],
        ln: usize,
        kind: ExportDeclKind,
        obj: ParsedDeclObj,
    ) -> Result<u32, OptionBDagCoreError>;
    fn bd_mark_axiom(&mut self, nm: u32);
    fn bd_inc_top_decl(&mut self) -> Result<(), OptionBDagCoreError>;
    fn bd_ind_block_begin(&mut self);
    fn bd_ind_block_push(&mut self, nm: u32, is_ind: bool);
    fn bd_ind_block_finish(&mut self) -> Result<(), OptionBDagCoreError>;
    fn bd_counts(&self) -> DagBuilderCounts;
}

/// Pure `#![no_std]` host trait for pinned-axiom verification across all export axioms.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait DagAxiomPinHost {
    fn ap_len(&self) -> usize;
    fn ap_id_at(&self, idx: usize) -> u32;
    fn ap_name_and_digest(&mut self, ax: u32) -> Result<([u8; 32], u8), DagAxiomPinErr>;
    fn ap_record_admitted(&mut self, ax: u32, digest: [u8; 32]) -> Result<(), OptionBDagCoreError>;
}

/// Compare two Lean name-segment slices lexicographically (`-1`, `0`, `1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res >= -1i8 && res <= 1i8
))]
pub fn dag_seg_cmp_slices(a: &[DagSegElem<'_>], b: &[DagSegElem<'_>]) -> i8 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n <= a@.len(),
            n <= b@.len(),
        decreases n - i,
    ))]
    while i < n {
        let (ka, sa, na) = a[i];
        let (kb, sb, nb) = b[i];
        let c = optb_cmp_seg_elem(ka, sa, na, kb, sb, nb);
        if c < 0i8 {
            return -1i8;
        }
        if c > 0i8 {
            return 1i8;
        }
        i = i + 1usize;
    }
    if a.len() < b.len() {
        -1i8
    } else if a.len() > b.len() {
        1i8
    } else {
        0i8
    }
}

/// Stream Lean name segments into any [`DagHashSink`] using canonical Option B framing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_seg_hash_into<S: DagHashSink>(segs: &[DagSegElem<'_>], h: &mut S) {
    h.hs_u64(segs.len() as u64);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= segs@.len(),
        decreases segs@.len() - i,
    ))]
    while i < segs.len() {
        let (k, s, v) = segs[i];
        let hdr = optb_encode_name_seg_header(k, s.len(), v);
        h.hs_bytes(&hdr);
        if dag_seg_is_str(k) {
            h.hs_bytes(s);
        }
        i = i + 1usize;
    }
}

/// Parse a strict JSON array of `u64` values and verify whole-input EOF exhaustion.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_parse_u64_array_core<S: DagU64Sink>(
    bytes: &[u8],
    ln: usize,
    sink: &mut S,
) -> Result<(), OptionBDagCoreError> {
    let mut c = JsonCursorCore::new(bytes, ln);
    let mut started = false;
    let mut fuel = bytes.len().saturating_add(1usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        if c.pos > c.bytes.len() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
        match dag_cur_u64(&mut c, &mut started, 2usize) {
            Ok(Some(v)) => sink.sink_push_u64(v),
            Ok(None) => {
                let p = c.pos();
                if p > bytes.len() || check_ndjson_record_eof(bytes, p).is_err() {
                    return Err(OptionBDagCoreError::ParseInvalid);
                }
                return Ok(());
            }
            Err(e) => return Err(e),
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Return `true` iff bit `idx` of `mask` is set (delegating to `mask & (1 << idx) != 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures idx >= 8usize ==> !res
))]
pub const fn dag_ax_mask_has_bit(mask: u8, idx: usize) -> bool {
    if idx >= 8usize {
        false
    } else {
        (mask & (1u8 << (idx as u8))) != 0u8
    }
}

/// Count how many permitted axioms (0..=3) are set in `mask & 0x07`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 3usize))]
pub const fn dag_ax_mask_count(mask: u8) -> usize {
    let c0 = if (mask & 1u8) != 0u8 { 1usize } else { 0usize };
    let c1 = if (mask & 2u8) != 0u8 { 1usize } else { 0usize };
    let c2 = if (mask & 4u8) != 0u8 { 1usize } else { 0usize };
    c0 + c1 + c2
}

/// Unwrap up to [`DAG_CIC_ENV_MAX_MDATA_HOPS`] nested `MData` wrappers via [`DagEnvReadHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_strip_mdata_core<H: DagEnvReadHost>(env: &H, mut id: u64) -> u64 {
    let mut hops: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hops <= DAG_CIC_ENV_MAX_MDATA_HOPS,
        decreases DAG_CIC_ENV_MAX_MDATA_HOPS - hops,
    ))]
    while hops < DAG_CIC_ENV_MAX_MDATA_HOPS {
        match env.dr_ex(id) {
            Some(DagExprRef::MData(inner)) => {
                id = inner;
                hops = hops + 1usize;
            }
            _ => break,
        }
    }
    id
}

/// Bounded level-nat value check (`rem` nested `Succ` ending at `Zero`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_level_matches_nat_core<H: DagEnvReadHost>(env: &H, mut id: u64, mut rem: u64) -> bool {
    if check_level_nat_bound(rem).is_err() {
        return false;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0u64 {
        match env.dr_lv(id) {
            Some(ExportLevel::Succ(inner)) => {
                rem = rem - 1u64;
                id = inner;
            }
            _ => return false,
        }
    }
    match env.dr_lv(id) {
        Some(ExportLevel::Zero) => true,
        _ => false,
    }
}

/// Collect transitive constant dependencies of an expression via [`DagEnvReadHost`] + [`DagU64WorkHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_collect_deps_core<H: DagEnvReadHost, W: DagU64WorkHost>(
    env: &H,
    root: u64,
    lit_t: bool,
    w: &mut W,
) -> Result<(), OptionBDagCoreError> {
    w.dw_push(root);
    let mut fuel: usize = DAG_CIC_ENV_MAX_WORK_FUEL;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let raw = match w.dw_pop() {
            Some(x) => x,
            None => return Ok(()),
        };
        let id = dag_strip_mdata_core(env, raw);
        if !w.dw_visit(id) {
            continue;
        }
        let ex = match env.dr_ex(id) {
            Some(e) => e,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        };
        let (direct_nm, lit_nm, kids, nkids) = dag_expr_cdeps_step(ex, lit_t);
        if let Some(nm) = direct_nm {
            w.dw_dep_insert(nm);
        }
        if let Some(lnm) = lit_nm {
            if let Some(cid) = env.dr_lk(lnm) {
                w.dw_dep_insert(cid);
            }
        }
        let mut i: usize = 0usize;
        let lim = if nkids <= 3usize { nkids } else { 3usize };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= lim && lim <= 3usize,
            decreases lim - i,
        ))]
        while i < lim {
            w.dw_push(kids[i]);
            i = i + 1usize;
        }
    }
    Err(OptionBDagCoreError::DepthExceeded)
}

/// Hash any [`DagExprRef`] using [`DagExprHashHost`] (unifying `hash_expr` across DAG & Merkle).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_hash_expr_ref_core<H: DagExprHashHost>(
    expr: DagExprRef<'_>,
    host: &mut H,
) -> Result<[u8; 32], OptionBDagCoreError> {
    let z = [0u8; 32];
    match expr {
        DagExprRef::BVar(v) => Ok(optb_hash_expr_bvar(v)),
        DagExprRef::Sort(l) => {
            let dl = match host.eh_lvl(l) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            Ok(optb_hash_expr_sort(&dl))
        }
        DagExprRef::Bin(_, a, b) => {
            let da = match host.eh_expr(a) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            let db = match host.eh_expr(b) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            match dag_expr_hash_core(expr, &da, &db, &z) {
                Some(d) => Ok(d),
                None => Err(OptionBDagCoreError::ParseInvalid),
            }
        }
        DagExprRef::Let(t, v, b) => {
            let dt = match host.eh_expr(t) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            let dv = match host.eh_expr(v) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            let db = match host.eh_expr(b) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            match dag_expr_hash_core(expr, &dt, &dv, &db) {
                Some(d) => Ok(d),
                None => Err(OptionBDagCoreError::ParseInvalid),
            }
        }
        DagExprRef::MData(inner) => host.eh_expr(inner),
        DagExprRef::Lit(is_s, bs) => Ok(optb_hash_expr_lit(is_s, bs)),
        DagExprRef::Const(name, us) => {
            let (tb, tn) = optb_encode_expr_domain_tag(false);
            let tlen = if tn <= 16usize { tn } else { 16usize };
            host.eh_named_start(&tb[0..tlen], name, us.len() as u64);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= us@.len(),
                decreases us@.len() - i,
            ))]
            while i < us.len() {
                let dl = match host.eh_lvl(us[i]) {
                    Ok(d) => d,
                    Err(e) => return Err(e),
                };
                host.eh_named_feed(&dl);
                i = i + 1usize;
            }
            Ok(host.eh_named_finish())
        }
        DagExprRef::Proj(tn, idx, se) => {
            let ds = match host.eh_expr(se) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            let (tb, tlen) = optb_encode_expr_domain_tag(true);
            let clen = if tlen <= 16usize { tlen } else { 16usize };
            host.eh_named_start(&tb[0..clen], tn, idx);
            host.eh_named_feed(&ds);
            Ok(host.eh_named_finish())
        }
    }
}

/// Verified recursive universe-level Merkle digest computation (`lvl_merkle`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn dag_lvl_merkle_core<H: DagMerkleHost>(
    host: &mut H,
    id: u64,
    d: usize,
    fuel: usize,
) -> Result<[u8; 32], OptionBDagCoreError> {
    if fuel == 0usize {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let nd = match check_export_expr_depth(d) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let Some(c) = host.mk_lm_get(id) {
        return Ok(c);
    }
    let lv = match host.mk_lv(id) {
        Some(l) => l,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    let z = [0u8; 32];
    let nf = fuel - 1usize;
    let out = match lv {
        ExportLevel::Zero => match dag_hash_level_el(lv, &z, &z) {
            Some(x) => x,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        },
        ExportLevel::Succ(a) => {
            let da = match dag_lvl_merkle_core(host, a, nd, nf) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            match dag_hash_level_el(lv, &da, &z) {
                Some(x) => x,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            }
        }
        ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => {
            let da = match dag_lvl_merkle_core(host, a, nd, nf) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let db = match dag_lvl_merkle_core(host, b, nd, nf) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            match dag_hash_level_el(lv, &da, &db) {
                Some(x) => x,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            }
        }
        ExportLevel::Param(nm) => host.mk_hash_param_name(nm),
    };
    host.mk_lm_put(id, out);
    Ok(out)
}

/// Verified recursive expression Merkle digest computation (`expr_merkle`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn dag_expr_merkle_core<H: DagMerkleHost>(
    host: &mut H,
    id: u64,
    d: usize,
    fuel: usize,
) -> Result<[u8; 32], OptionBDagCoreError> {
    if fuel == 0usize {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let nd = match check_export_expr_depth(d) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let Some(c) = host.mk_ed_or_em_get(id) {
        return Ok(c);
    }
    let nf = fuel - 1usize;
    let ex_kind: u8;
    let mut a0: u64 = 0u64;
    let mut a1: u64 = 0u64;
    let mut a2: u64 = 0u64;
    let mut n0: u32 = 0u32;
    let mut ulen: usize = 0usize;
    let mut btag: u8 = 0u8;
    {
        let ex = match host.mk_ex_tag(id) {
            Some(e) => e,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        };
        match ex {
            DagExprRef::BVar(v) => {
                let dig = optb_hash_expr_bvar(v);
                host.mk_em_put(id, dig);
                return Ok(dig);
            }
            DagExprRef::Lit(is_s, bs) => {
                let dig = optb_hash_expr_lit(is_s, bs);
                host.mk_em_put(id, dig);
                return Ok(dig);
            }
            DagExprRef::Sort(l) => {
                ex_kind = 1u8;
                a0 = l;
            }
            DagExprRef::Bin(k, x, y) => {
                ex_kind = 2u8;
                btag = k;
                a0 = x;
                a1 = y;
            }
            DagExprRef::Let(t, v, b) => {
                ex_kind = 3u8;
                a0 = t;
                a1 = v;
                a2 = b;
            }
            DagExprRef::MData(inner) => {
                ex_kind = 4u8;
                a0 = inner;
            }
            DagExprRef::Const(nm, us) => {
                ex_kind = 5u8;
                n0 = nm;
                ulen = us.len();
            }
            DagExprRef::Proj(tn, idx, se) => {
                ex_kind = 6u8;
                n0 = tn;
                a0 = idx;
                a1 = se;
            }
        }
    }
    let z = [0u8; 32];
    let dig = if ex_kind == 1u8 {
        let dl = match dag_lvl_merkle_core(host, a0, 0usize, DAG_CIC_ENV_MAX_REC_FUEL) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        optb_hash_expr_sort(&dl)
    } else if ex_kind == 2u8 {
        let dx = match dag_expr_merkle_core(host, a0, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let dy = match dag_expr_merkle_core(host, a1, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        match dag_expr_hash_core(DagExprRef::Bin(btag, a0, a1), &dx, &dy, &z) {
            Some(x) => x,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        }
    } else if ex_kind == 3u8 {
        let dt = match dag_expr_merkle_core(host, a0, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let dv = match dag_expr_merkle_core(host, a1, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let db = match dag_expr_merkle_core(host, a2, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        match dag_expr_hash_core(DagExprRef::Let(a0, a1, a2), &dt, &dv, &db) {
            Some(x) => x,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        }
    } else if ex_kind == 4u8 {
        match dag_expr_merkle_core(host, a0, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        }
    } else if ex_kind == 5u8 {
        let (tb, tn) = optb_encode_expr_domain_tag(false);
        let tlen = if tn <= 16usize { tn } else { 16usize };
        host.mk_named_start(&tb[0..tlen], n0, ulen as u64);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= ulen,
            decreases ulen - i,
        ))]
        while i < ulen {
            let u = host.mk_ex_const_u_at(id, i);
            let dl = match dag_lvl_merkle_core(host, u, 0usize, DAG_CIC_ENV_MAX_REC_FUEL) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            host.mk_named_feed(&dl);
            i = i + 1usize;
        }
        host.mk_named_finish()
    } else {
        let ds = match dag_expr_merkle_core(host, a1, nd, nf) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let (tb, tn) = optb_encode_expr_domain_tag(true);
        let tlen = if tn <= 16usize { tn } else { 16usize };
        host.mk_named_start(&tb[0..tlen], n0, a0);
        host.mk_named_feed(&ds);
        host.mk_named_finish()
    };
    host.mk_em_put(id, dig);
    Ok(dig)
}

/// Stream a length-prefixed slice of canonical Lean name IDs into [`DagDhHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_names_core<H: DagDhHost>(h: &mut H, ids: &[u32]) {
    h.dh_u64(ids.len() as u64);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ids@.len(),
        decreases ids@.len() - i,
    ))]
    while i < ids.len() {
        h.dh_hn(ids[i]);
        i = i + 1usize;
    }
}

/// Stream a single expression Merkle digest (and optional dependency collection) into [`DagDhHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_expr_core<H: DagDhHost>(
    h: &mut H,
    id: u64,
    collect_deps: bool,
) -> Result<(), OptionBDagCoreError> {
    let d = match h.dh_expr_merkle_and_deps(id, collect_deps) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    h.dh_u(&d);
    Ok(())
}

/// Stream an optional expression Merkle digest into [`DagDhHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_opt_expr_core<H: DagDhHost>(
    h: &mut H,
    v: Option<u64>,
    collect_deps: bool,
) -> Result<(), OptionBDagCoreError> {
    h.dh_fl(v.is_some());
    if let Some(id) = v {
        if let Err(e) = dag_dh_expr_core(h, id, collect_deps) {
            return Err(e);
        }
    }
    Ok(())
}

/// Stream `DeclDetail` canonical bytes, inductive/rec name lists, and rec rules into [`DagDhHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_detail_core<H: DagDhHost>(
    h: &mut H,
    dr: DagDetailRef<'_>,
    rules: &[DagRecRuleCore],
    mode: DeclHashMode,
    collect_deps: bool,
) -> Result<(), OptionBDagCoreError> {
    let db = dag_det_bytes(dr, mode);
    let hlen = if db.head_len <= 48usize {
        db.head_len
    } else {
        48usize
    };
    let tlen = if db.tail_len <= 33usize {
        db.tail_len
    } else {
        33usize
    };
    h.dh_u(&db.head[0..hlen]);
    if matches!(dr.kind, ExportDeclKind::Ctor) {
        h.dh_hn(dr.induct);
    }
    if db.names_first {
        if matches!(dr.kind, ExportDeclKind::Ind) {
            dag_dh_names_core(h, dr.all);
            dag_dh_names_core(h, dr.ctors);
        } else if matches!(dr.kind, ExportDeclKind::Rec) {
            dag_dh_names_core(h, dr.all);
        }
    }
    h.dh_u(&db.tail[0..tlen]);
    if !db.names_first {
        if matches!(dr.kind, ExportDeclKind::Ind) {
            dag_dh_names_core(h, dr.all);
            dag_dh_names_core(h, dr.ctors);
        } else if matches!(dr.kind, ExportDeclKind::Rec) {
            dag_dh_names_core(h, dr.all);
        }
    }
    if matches!(dr.kind, ExportDeclKind::Rec) {
        h.dh_u64(rules.len() as u64);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= rules@.len(),
            decreases rules@.len() - i,
        ))]
        while i < rules.len() {
            let r = rules[i];
            h.dh_hn(r.ctor);
            h.dh_u64(r.nfields);
            if let Err(e) = dag_dh_expr_core(h, r.rhs, collect_deps) {
                return Err(e);
            }
            i = i + 1usize;
        }
    }
    Ok(())
}

/// Stream a declaration header (+ optional detail) into [`DagDhHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_head_det_core<H: DagDhHost>(
    h: &mut H,
    id: u32,
    kind: ExportDeclKind,
    level_params: &[u32],
    type_expr: u64,
    dr: DagDetailRef<'_>,
    rules: &[DagRecRuleCore],
    include_detail: bool,
    collect_deps: bool,
) -> Result<(), OptionBDagCoreError> {
    h.dh_cs(kind.as_str());
    h.dh_hn(id);
    dag_dh_names_core(h, level_params);
    if let Err(e) = dag_dh_expr_core(h, type_expr, collect_deps) {
        return Err(e);
    }
    if include_detail {
        if let Err(e) = dag_dh_detail_core(h, dr, rules, DeclHashMode::OptB, collect_deps) {
            return Err(e);
        }
    }
    Ok(())
}

/// Stream a domain-prefixed declaration header + optional value expression into [`DagDhHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_header_core<H: DagDhHost>(
    h: &mut H,
    dom: &str,
    id: u32,
    kind: ExportDeclKind,
    level_params: &[u32],
    type_expr: u64,
    value_expr: Option<u64>,
    dr: DagDetailRef<'_>,
    rules: &[DagRecRuleCore],
    collect_deps: bool,
) -> Result<(), OptionBDagCoreError> {
    h.dh_cs(dom);
    if let Err(e) = dag_dh_head_det_core(
        h,
        id,
        kind,
        level_params,
        type_expr,
        dr,
        rules,
        false,
        collect_deps,
    ) {
        return Err(e);
    }
    dag_dh_opt_expr_core(h, value_expr, collect_deps)
}

/// Verified recursive transitive declaration digest computation (`tdig_env`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn dag_tdig_env_core<H: DagTdigHost>(
    host: &mut H,
    nm: u32,
    depth: usize,
    det: bool,
    fuel: usize,
) -> Result<DagTdigRes, OptionBDagCoreError> {
    if fuel == 0usize {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let ent = match dag_tdig_enter(depth, host.td_visiting_has(nm), host.td_memo_get(nm)) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    let nd = match ent {
        DagTdigEnter::Cycle => return Ok((host.td_hash_cycle(nm), true)),
        DagTdigEnter::Cached(c) => {
            host.td_auth_insert(nm);
            return Ok((c, false));
        }
        DagTdigEnter::Visit(n) => n,
    };
    if !host.td_has_decl(nm) {
        return Err(OptionBDagCoreError::BaseDigestMismatch);
    }
    host.td_visiting_set(nm, true);
    host.td_auth_insert(nm);
    let dep_count = match host.td_push_frame(nm, det) {
        Ok(n) => n,
        Err(e) => {
            host.td_visiting_set(nm, false);
            return Err(e);
        }
    };
    let mut cyc = false;
    let nf = fuel - 1usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= dep_count,
            fuel > 0usize,
            nf == fuel - 1usize,
        decreases dep_count - i,
    ))]
    while i < dep_count {
        let dep = host.td_frame_dep_at(i);
        if host.td_has_decl(dep) {
            let (dd, dc) = match dag_tdig_env_core(host, dep, nd, det, nf) {
                Ok(pair) => pair,
                Err(e) => {
                    let _ = host.td_pop_frame_finish();
                    host.td_visiting_set(nm, false);
                    return Err(e);
                }
            };
            cyc = cyc || dc;
            host.td_frame_feed_dep(dep, Some(dd));
        } else {
            host.td_frame_feed_dep(dep, None);
        }
        i = i + 1usize;
    }
    let dig = host.td_pop_frame_finish();
    host.td_visiting_set(nm, false);
    if dag_tdig_memo(cyc) {
        host.td_memo_put(nm, dig);
    }
    Ok((dig, cyc))
}

/// Verified bounded byte-list evaluation loop lifting `BE::run`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_be_run_core<H: DagBeHost>(
    host: &mut H,
    first: BeTask,
) -> Result<(), OptionBDagCoreError> {
    let mut m = match host.be_init(first) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let mut nv: Option<BeNodeView> = None;
    let mut fuel: usize = DAG_CIC_ENV_MAX_BE_FUEL;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let act = match host.be_step(&mut m, nv.take()) {
            Ok(a) => a,
            Err(e) => return Err(e),
        };
        match act {
            BeStepAction::Done => return Ok(()),
            BeStepAction::EmitByte(b) => host.be_emit(b),
            BeStepAction::AuthConst(nm) => {
                if let Err(e) = host.be_auth(nm) {
                    return Err(e);
                }
            }
            BeStepAction::FetchExpr(id) => {
                nv = Some(host.be_fetch(id));
            }
        }
    }
    Err(OptionBDagCoreError::DepthExceeded)
}

/// Verified recursive universe-level AST matcher lifting `lvl_match`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn dag_lvl_match_core<H: DagAstMatchHost>(
    host: &mut H,
    id: u64,
    lvl_idx: usize,
    d: usize,
    fuel: usize,
) -> bool {
    if fuel == 0usize {
        return false;
    }
    let nd = match check_export_expr_depth(d) {
        Ok(n) => n,
        Err(_) => return false,
    };
    let nf = fuel - 1usize;
    let tag = host.am_lvl_tag(lvl_idx);
    match (host.am_lv(id), tag) {
        (Some(ExportLevel::Zero), 0u8) => true,
        (Some(ExportLevel::Succ(a)), 1u8) => {
            let e = host.am_lvl_push_child(lvl_idx, 0usize);
            dag_lvl_match_core(host, a, e, nd, nf)
        }
        (Some(ExportLevel::Max(a1, a2)), 2u8) | (Some(ExportLevel::IMax(a1, a2)), 3u8) => {
            let e1 = host.am_lvl_push_child(lvl_idx, 0usize);
            let e2 = host.am_lvl_push_child(lvl_idx, 1usize);
            dag_lvl_match_core(host, a1, e1, nd, nf) && dag_lvl_match_core(host, a2, e2, nd, nf)
        }
        (Some(ExportLevel::Param(nm)), 4u8) => host.am_lvl_param_eq(nm, lvl_idx),
        _ => false,
    }
}

/// Verified recursive expression AST structural matcher lifting `vast`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn dag_vast_match_core<H: DagAstMatchHost>(
    host: &mut H,
    id: u64,
    ast_idx: usize,
    d: usize,
    fuel: usize,
) -> Result<(), OptionBDagCoreError> {
    if fuel == 0usize {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let nd = match check_export_expr_depth(d) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let act_id = host.am_smdata(id);
    if let Some(ulen) = host.am_const_levels_len(act_id, ast_idx) {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= ulen,
            decreases ulen - i,
        ))]
        while i < ulen {
            let (al, el_idx) = host.am_const_level_pair(act_id, ast_idx, i);
            if !dag_lvl_match_core(host, al, el_idx, 0usize, DAG_CIC_ENV_MAX_REC_FUEL) {
                return Err(OptionBDagCoreError::StatementMismatch);
            }
            i = i + 1usize;
        }
        return Ok(());
    }
    let step = match host.am_vast_step(act_id, ast_idx) {
        Some(s) => s,
        None => return Err(OptionBDagCoreError::StatementMismatch),
    };
    let nf = fuel - 1usize;
    match step {
        DagVastStep::Match => Ok(()),
        DagVastStep::Fail => Err(OptionBDagCoreError::StatementMismatch),
        DagVastStep::Check1(a) => {
            let ea = host.am_ast_push_child(ast_idx, 0usize);
            dag_vast_match_core(host, a, ea, nd, nf)
        }
        DagVastStep::Check2(a, b) => {
            let ea = host.am_ast_push_child(ast_idx, 0usize);
            let eb = host.am_ast_push_child(ast_idx, 1usize);
            if let Err(e) = dag_vast_match_core(host, a, ea, nd, nf) {
                return Err(e);
            }
            dag_vast_match_core(host, b, eb, nd, nf)
        }
        DagVastStep::Check3(a, b, c) => {
            let ea = host.am_ast_push_child(ast_idx, 0usize);
            let eb = host.am_ast_push_child(ast_idx, 1usize);
            let ec = host.am_ast_push_child(ast_idx, 2usize);
            if let Err(e) = dag_vast_match_core(host, a, ea, nd, nf) {
                return Err(e);
            }
            if let Err(e) = dag_vast_match_core(host, b, eb, nd, nf) {
                return Err(e);
            }
            dag_vast_match_core(host, c, ec, nd, nf)
        }
    }
}

/// Verified bounded AST constant-visitor traversal lifting `OptionBNoStdExprAst::visit_consts`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_visit_ast_consts_core<H: DagAstVisitHost>(
    host: &mut H,
    max_n: usize,
) -> Result<bool, u8> {
    let mut vis: usize = 0usize;
    let mut fuel: usize = max_n.saturating_add(1usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant vis <= max_n,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let idx = match host.av_pop() {
            Some(x) => x,
            None => return Ok(false),
        };
        if vis >= max_n {
            return Err(1u8);
        }
        vis = vis + 1usize;
        let (visit_mode, kids, nkids) = host.av_expand(idx);
        if visit_mode == 1u8 || visit_mode == 2u8 {
            match host.av_visit(idx, visit_mode == 2u8) {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(code) => return Err(code),
            }
        }
        let mut i: usize = 0usize;
        let lim = if nkids <= 3usize { nkids } else { 3usize };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= lim && lim <= 3usize,
            decreases lim - i,
        ))]
        while i < lim {
            host.av_push(kids[i]);
            i = i + 1usize;
        }
    }
    Err(1u8)
}

/// Verified NDJSON single-line ingestion driver lifting `ExportDag::ingest_ndjson_line`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_ingest_ndjson_line_core<H: DagBuilderHost>(
    host: &mut H,
    raw: &[u8],
    ln: usize,
) -> Result<bool, OptionBDagCoreError> {
    let parsed = match optb_parse_ndjson_line_record(raw) {
        Ok(Some(v)) => v,
        Ok(None) => return Ok(false),
        Err(e) => return Err(e),
    };
    let (os, oe_end, rec) = parsed;
    if os > oe_end || oe_end > raw.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let tr = &raw[os..oe_end];
    match rec {
        ParsedNdjsonRecord::Meta(qs, qe) => {
            if let Err(e) = host.bd_set_meta(tr, qs, qe, ln) {
                return Err(e);
            }
        }
        ParsedNdjsonRecord::Name(id, pre, sp, val) => {
            if let Err(e) = host.bd_ingest_name(tr, id, pre, sp, val, ln) {
                return Err(e);
            }
        }
        ParsedNdjsonRecord::Level(id, rl) => {
            if let Err(e) = host.bd_ingest_level(id, rl) {
                return Err(e);
            }
        }
        ParsedNdjsonRecord::Expr(id, re) => {
            if let Err(e) = host.bd_ingest_expr(tr, id, re, ln) {
                return Err(e);
            }
        }
        ParsedNdjsonRecord::Decl(kind, obj) => {
            let nm = match host.bd_build_decl(tr, ln, kind, obj) {
                Ok(n) => n,
                Err(e) => return Err(e),
            };
            if matches!(kind, ExportDeclKind::Axiom) {
                host.bd_mark_axiom(nm);
            }
            if let Err(e) = host.bd_inc_top_decl() {
                return Err(e);
            }
        }
        ParsedNdjsonRecord::IndBlock(is_unsafe, spans) => {
            if let Err(e) = verify_ind_block_header(is_unsafe) {
                return Err(e);
            }
            host.bd_ind_block_begin();
            let kinds = [
                ExportDeclKind::Ind,
                ExportDeclKind::Ctor,
                ExportDeclKind::Rec,
            ];
            let mut ki: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant ki <= 3usize,
                decreases 3usize - ki,
            ))]
            while ki < 3usize {
                let kind = kinds[ki];
                if let Some((a, b)) = spans[ki] {
                    if a > b || b > tr.len() {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let slice = &tr[a..b];
                    let mut c = JsonCursorCore::new(slice, ln);
                    let mut started = false;
                    let mut fuel = slice.len().saturating_add(1usize);
                    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
                    while fuel > 0usize {
                        fuel = fuel - 1usize;
                        if c.pos > c.bytes.len() {
                            return Err(OptionBDagCoreError::ParseInvalid);
                        }
                        match dag_cur_decl(&mut c, &mut started, 2usize) {
                            Ok(Some(obj)) => {
                                let nm = match host.bd_build_decl(slice, ln, kind, obj) {
                                    Ok(n) => n,
                                    Err(e) => return Err(e),
                                };
                                host.bd_ind_block_push(nm, matches!(kind, ExportDeclKind::Ind));
                            }
                            Ok(None) => break,
                            Err(e) => return Err(e),
                        }
                    }
                }
                ki = ki + 1usize;
            }
            if let Err(e) = host.bd_ind_block_finish() {
                return Err(e);
            }
            if let Err(e) = host.bd_inc_top_decl() {
                return Err(e);
            }
        }
    }
    Ok(true)
}

/// Verified full NDJSON export parser lifting `ExportDag::parse_ndjson` and minting
/// [`VerifiedDagBuilderWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_dag_bw_wf(w)
                && spec_dag_bw_raw_len(w) == raw@.len()
                && spec_dag_bw_max_bytes(w) == max_bytes,
            Err(_) => true,
        }
))]
pub fn dag_parse_ndjson_with_host<H: DagBuilderHost>(
    host: &mut H,
    raw: &[u8],
    max_bytes: usize,
) -> Result<VerifiedDagBuilderWitness, OptionBDagCoreError> {
    if let Err(e) = check_export_raw_len(raw.len(), max_bytes) {
        return Err(e);
    }
    let mut pos: usize = 0usize;
    let mut ln: usize = 1usize;
    let mut lines_ingested: usize = 0usize;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos <= raw@.len(),
        decreases raw@.len() - pos + (if done { 0usize } else { 1usize }),
    ))]
    while !done {
        let mut end = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant pos <= end && end <= raw@.len(),
            decreases raw@.len() - end,
        ))]
        while end < raw.len() && raw[end] != 0x0au8 {
            end = end + 1usize;
        }
        let ingested = match dag_ingest_ndjson_line_core(host, &raw[pos..end], ln) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if ingested {
            lines_ingested = lines_ingested.saturating_add(1usize);
        }
        ln = ln.saturating_add(1usize);
        if end < raw.len() {
            pos = end + 1usize;
        } else {
            done = true;
        }
    }
    let counts = host.bd_counts();
    let b3 = blake3_hash_nostd(raw);
    dag_verify_builder_final(
        lines_ingested > 0usize,
        counts,
        raw.len(),
        max_bytes,
        b3,
        lines_ingested,
        true,
    )
}

/// Verified axiom-pinning loop lifting `AxiomPinnedExportDag::parse_and_pin_axioms`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((mask, _cnt)) => mask <= OPTB_PERMITTED_AXIOM_MASK_MAX,
            Err(_) => true,
        }
))]
pub fn dag_pin_axioms_core<H: DagAxiomPinHost>(
    host: &mut H,
) -> Result<DagAxiomPinRes, DagAxiomPinErr> {
    let total = host.ap_len();
    let mut mask: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= total,
            mask <= OPTB_PERMITTED_AXIOM_MASK_MAX,
        decreases total - i,
    ))]
    while i < total {
        let ax = host.ap_id_at(i);
        let (dig, bit) = match host.ap_name_and_digest(ax) {
            Ok(pair) => pair,
            Err(e) => return Err(e),
        };
        if bit > OPTB_PERMITTED_AXIOM_MASK_MAX {
            return Err(DagAxiomPinErr::Forbidden(ax));
        }
        if let Err(e) = host.ap_record_admitted(ax, dig) {
            return Err(DagAxiomPinErr::Core(e));
        }
        let next_mask = dag_ax_or(mask, bit);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ax_mask_or_closed(mask, bit);
        }
        mask = next_mask;
        i = i + 1usize;
    }
    Ok((mask, total))
}

/// Classify a single axiom `(name_bytes, actual_digest, expected_opt)` for [`DagAxiomPinHost`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(bit) => bit <= OPTB_PERMITTED_AXIOM_MASK_MAX,
            Err(_) => true,
        }
))]
pub fn dag_classify_pinned_axiom(
    ax_id: u32,
    name_bytes: &[u8],
    actual: &[u8; 32],
    expected: Option<&[u8; 32]>,
) -> Result<u8, DagAxiomPinErr> {
    match dag_ax_cls(name_bytes, actual, expected) {
        DagAxiomCheckOutcome::Admitted(bit) => {
            if bit <= OPTB_PERMITTED_AXIOM_MASK_MAX {
                Ok(bit)
            } else {
                Err(DagAxiomPinErr::Forbidden(ax_id))
            }
        }
        DagAxiomCheckOutcome::Forbidden => Err(DagAxiomPinErr::Forbidden(ax_id)),
        DagAxiomCheckOutcome::ForgedDigest => Err(DagAxiomPinErr::ForgedDigest(ax_id, *actual)),
    }
}

/// Pure `#![no_std]` monomorphic declaration check returning its `value_expr` ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_resolve_mono_val(
    actual_kind: ExportDeclKind,
    expected_kind: ExportDeclKind,
    level_params: &[u32],
    value_expr: Option<u64>,
) -> Result<u64, OptionBDagCoreError> {
    if let Err(e) = dag_mono_ok(
        actual_kind,
        expected_kind,
        level_params,
        value_expr.is_some(),
    ) {
        return Err(e);
    }
    match value_expr {
        Some(v) => Ok(v),
        None => Err(OptionBDagCoreError::DefValueMismatch),
    }
}

/// Pure `#![no_std]` helper computing closure-check outcome for `audit_body` and finalizing
/// theorem/base/builder witnesses together.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_thw, _aw, bw)) => spec_dag_bw_wf(bw),
            Err(_) => true,
        }
))]
pub fn dag_audit_finalize_all(
    fver: &[u8],
    counts: DagBuilderCounts,
    raw_len: usize,
    max_export_bytes: usize,
    raw_blake3: [u8; 32],
    thm_name: u32,
    thm_kind: ExportDeclKind,
    thm_lps: &[u32],
    thm_has_val: bool,
    thm_type_expr: u64,
    thm_type_b3: [u8; 32],
    summary_counts: [usize; 3],
    all_deps_closed: bool,
    amask: u8,
) -> Result<DagAuditFinRes, OptionBDagCoreError> {
    let bw = match dag_verify_builder_for_audit(counts, raw_len, max_export_bytes, raw_blake3) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let tw = match dag_verify_table_and_meta(
        fver,
        counts[0],
        counts[1],
        counts[2],
        counts[3],
        counts[4],
        raw_len,
        max_export_bytes,
        raw_blake3,
    ) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let (thw, aw) = match dag_thm_fin(
        &tw,
        thm_name,
        thm_kind,
        thm_lps,
        thm_has_val,
        thm_type_expr,
        thm_type_b3,
        summary_counts,
        all_deps_closed,
        amask,
    ) {
        Ok(pair) => pair,
        Err(e) => return Err(e),
    };
    Ok((thw, aw, bw))
}

/// Verify all expected-def byte-list artifact matches using `dag_art_ok`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_check_decoded_artifact_bytes(
    decoded: &[u8],
    expected_len: usize,
    expected_b3: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    let actual_b3 = blake3_hash_nostd(decoded);
    dag_art_ok(decoded.len(), expected_len, &actual_b3, expected_b3)
}

/// Verify pinned base declaration digest (non-axiom branch).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_check_pinned_base_entry(
    name: &[u8],
    actual: &[u8; 32],
    expected: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    dag_base_pin(name, actual, expected)
}

/// Check closure membership predicate `(in_auth || in_vb)` across a slice of flags.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires in_auth@.len() == in_vb@.len(),
    ensures
        res <==> forall|k: int| 0 <= k < in_auth@.len() ==> (in_auth@[k] || in_vb@[k]),
))]
pub fn dag_all_deps_closed(in_auth: &[bool], in_vb: &[bool]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            in_auth@.len() == in_vb@.len(),
            i <= in_auth@.len(),
            forall|k: int| 0 <= k < i ==> (in_auth@[k] || in_vb@[k]),
        decreases in_auth@.len() - i,
    ))]
    while i < in_auth.len() {
        if !dag_dep_ok(in_auth[i], in_vb[i]) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

// ============================================================================
// Section 6: CIC Environment, Arena, Cache, DeclInfo, SCC/Topo & Checkpoint Core
// ============================================================================

/// Pure `#![no_std]` host trait for layered level-arena allocation (`LA::al`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvLaHost {
    fn la_lookup(&self, nd: LevelNode) -> Option<u32>;
    fn la_base_len(&self) -> usize;
    fn la_delta_len(&self) -> usize;
    fn la_max_nodes(&self) -> usize;
    fn la_insert(&mut self, nd: LevelNode, id: u32);
}

/// Pure `#![no_std]` host trait for layered expression-arena allocation (`EA::al`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvEaHost {
    fn ea_plan(
        &self,
        nd: CicExprNodeCore,
        us: &[u32],
        lit: &[u8],
    ) -> Result<CicEaAllocPlan, CicExecCoreError>;
    fn ea_grow_and_rehash(&mut self, new_cap: usize) -> Result<(), CicExecCoreError>;
    fn ea_write_slot(&mut self, hash: u64, li: u32) -> Result<(), CicExecCoreError>;
    fn ea_push_node(
        &mut self,
        full: CicExprNodeCore,
        copy_us: bool,
        us: &[u32],
        copy_lit: bool,
        lit: &[u8],
    );
}

/// Pure `#![no_std]` host trait for CIC memo-cache lookup & insertion (`lcm`, `cache_get`, `cache_put`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvCacheHost {
    fn cc_state(&self) -> &CicKernelState;
    fn cc_expr_meta(&self, e: u32) -> ExprMeta;
    fn cc_closed_get(&self, slot: usize, e: u32) -> Option<u32>;
    fn cc_base_closed_get(&self, slot: usize, e: u32) -> Option<u32>;
    fn cc_decl_get(&self, slot: usize, e: u32) -> Option<u32>;
    fn cc_decl_lens(&self) -> [usize; 3];
    fn cc_put_slot(&mut self, is_closed: bool, slot: usize, k: u32, v: u32);
}

/// Pure `#![no_std]` host trait for SCC dependency collection (`scc_deps`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvSccHost {
    fn sc_member_count(&self) -> usize;
    fn sc_member_at(&self, idx: usize) -> u32;
    fn sc_member_is_ind_family(&self, nm: u32) -> bool;
    fn sc_collect_member(&mut self, nm: u32) -> Result<(), CicExecCoreError>;
    fn sc_raw_dep_count(&self) -> usize;
    fn sc_raw_dep_at(&self, idx: usize) -> u32;
    fn sc_skip(&self, dep: u32) -> bool;
    fn sc_has_local(&self, dep: u32) -> bool;
    fn sc_rep_of(&self, dep: u32) -> u32;
    fn sc_emit_unique(&mut self, rep: u32);
}

/// Pure `#![no_std]` host trait for iterative topological DFS (`topo_dfs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvTopoDfsHost {
    fn td_rep_of(&self, nm: u32) -> u32;
    fn td_state_get(&self, rep: u32) -> Option<u8>;
    fn td_state_set(&mut self, rep: u32, state: u8);
    fn td_push_node(&mut self, rep: u32) -> Result<(), CicExecCoreError>;
    fn td_top_next_dep(&mut self) -> Option<u32>;
    fn td_pop_emit_block(&mut self) -> Option<(u32, usize)>;
}

/// Pure `#![no_std]` host trait for inductive-block grouping & multi-root topo sort (`topo_multi`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvTopoMultiHost {
    fn tm_ord_len(&self) -> usize;
    fn tm_ord_at(&self, idx: usize) -> u32;
    fn tm_decl_exists(&self, nm: u32) -> bool;
    fn tm_ind_block_root_for(&self, nm: u32) -> Option<u32>;
    fn tm_add_ind_and_ctors(&mut self, root: u32, nm: u32);
    fn tm_attach_rec_if_matching(&mut self, nm: u32);
    fn tm_block_count(&self) -> usize;
    fn tm_finalize_block(&mut self, blk_idx: usize) -> Result<(), CicExecCoreError>;
}

/// Pure `#![no_std]` host trait for base-checkpoint declaration checking & axiom propagation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CicEnvCheckpointHost {
    fn cp_decl_count(&self) -> usize;
    fn cp_decl_at(&self, idx: usize) -> u32;
    fn cp_check_one_decl(
        &mut self,
        nm: u32,
        ct: usize,
        cd: usize,
    ) -> Result<CicEnvBaseDeclAcc, CicExecCoreError>;
    fn cp_scc_block_count(&self) -> usize;
    fn cp_propagate_scc_block(&mut self, blk_idx: usize) -> Result<(), CicExecCoreError>;
}

/// Single-line alias for `cp_check_one_decl` return `(checked_thms, checked_defs, ax_bit)`.
pub type CicEnvBaseDeclAcc = (usize, usize, u8);

/// Verified layered level-arena allocator lifting `LA::al`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_la_alloc_core<H: CicEnvLaHost>(
    h: &mut H,
    nd: LevelNode,
) -> Result<u32, CicExecCoreError> {
    if let Some(id) = h.la_lookup(nd) {
        return Ok(id);
    }
    let id = match check_arena_alloc_capacity(h.la_base_len(), h.la_delta_len(), h.la_max_nodes()) {
        Ok(v) => v,
        Err(_) => return Err(CicExecCoreError::AllocExceeded),
    };
    h.la_insert(nd, id);
    Ok(id)
}

/// Verified layered expression-arena allocator lifting `EA::al`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ea_alloc_core<H: CicEnvEaHost>(
    h: &mut H,
    nd: CicExprNodeCore,
    us: &[u32],
    lit: &[u8],
) -> Result<u32, CicExecCoreError> {
    let plan = match h.ea_plan(nd, us, lit) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    match plan {
        CicEaAllocPlan::Hit(x) => Ok(x),
        CicEaAllocPlan::Insert {
            id,
            li,
            full,
            grow_cap,
            hash,
            copy_us,
            copy_lit,
        } => {
            if let Some(nc) = grow_cap {
                if let Err(e) = h.ea_grow_and_rehash(nc) {
                    return Err(e);
                }
            }
            if let Err(e) = h.ea_write_slot(hash, li) {
                return Err(e);
            }
            h.ea_push_node(full, copy_us, us, copy_lit, lit);
            Ok(id)
        }
    }
}

/// Verified closed-cache lookup lifting `KC::lcm`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_lcm_core<H: CicEnvCacheHost>(h: &H, e: u32, k: MemoCacheKind) -> Option<u32> {
    let st = h.cc_state();
    if !st.fast() {
        return None;
    }
    let meta = h.cc_expr_meta(e);
    let ix = cic_env_memo_kind_idx(k);
    if let Some(v) = h.cc_closed_get(ix, e) {
        if st.memo_ok(e, k, st.epoch, meta, false) {
            return Some(v);
        }
    }
    if let Some(v) = h.cc_base_closed_get(ix, e) {
        if st.memo_ok(e, k, st.base_epoch, meta, true) {
            return Some(v);
        }
    }
    None
}

/// Verified decl-local cache lookup lifting `KC::ldc`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ldc_core<H: CicEnvCacheHost>(h: &H, e: u32, slot: usize) -> Option<u32> {
    if slot >= DAG_CIC_ENV_CACHE_SLOTS {
        return None;
    }
    if !h.cc_state().fast() || h.cc_expr_meta(e).loose_bvar_range != 0u32 {
        return None;
    }
    h.cc_decl_get(slot, e)
}

/// Verified combined memo-cache lookup lifting `Ckh::cache_get`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_cache_get_core<H: CicEnvCacheHost>(
    h: &H,
    e: u32,
    k: MemoCacheKind,
    cl_only: bool,
) -> Option<u32> {
    let (ul, a, b) = cic_cache_get_mode(k, cl_only);
    if ul {
        if let Some(v) = cic_env_lcm_core(h, e, k) {
            return Some(v);
        }
    }
    if a < 3u8 {
        if let Some(v) = cic_env_ldc_core(h, e, a as usize) {
            return Some(v);
        }
    }
    if b < 3u8 {
        if let Some(v) = cic_env_ldc_core(h, e, b as usize) {
            return Some(v);
        }
    }
    None
}

/// Verified combined memo-cache insertion lifting `Ckh::cache_put`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_cache_put_core<H: CicEnvCacheHost>(h: &mut H, k: u32, v: u32, kind: MemoCacheKind) {
    let meta = h.cc_expr_meta(k);
    let lens = h.cc_decl_lens();
    let plan = cic_cache_put_plan(h.cc_state(), kind, meta, v, lens);
    if let Some((cl, mk, val)) = plan {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= 3usize,
            decreases 3usize - i,
        ))]
        while i < 3usize {
            if mk[i] {
                h.cc_put_slot(cl, i, k, val);
            }
            i = i + 1usize;
        }
    }
}

/// Map [`MemoCacheKind`] to slot index `{0, 1, 2}`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res < DAG_CIC_ENV_CACHE_SLOTS))]
pub const fn cic_env_memo_kind_idx(k: MemoCacheKind) -> usize {
    cic_memo_kind_idx(k)
}

/// Map `ExportLevel` to `CicRawLevel` inside Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_map_raw_level(lv: ExportLevel) -> CicRawLevel {
    match lv {
        ExportLevel::Zero => CicRawLevel::Zero,
        ExportLevel::Succ(a) => CicRawLevel::Succ(a),
        ExportLevel::Max(a, b) => CicRawLevel::Max(a, b),
        ExportLevel::IMax(a, b) => CicRawLevel::IMax(a, b),
        ExportLevel::Param(p) => CicRawLevel::Param(p),
    }
}

/// Construct a [`CicDeclHead`] from [`CicEnvDeclMeta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_build_decl_head(m: CicEnvDeclMeta) -> CicDeclHead {
    CicDeclHead::new(
        m.name,
        m.kind,
        m.lp_len,
        m.type_expr,
        m.value_expr,
        m.quot_kind,
        m.is_delta,
        m.is_rec,
        m.is_def,
    )
}

/// Construct a [`CicIndInfo`] from [`CicEnvIndMeta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_build_ind_info(m: CicEnvIndMeta) -> CicIndInfo {
    CicIndInfo::new(
        m.name,
        m.type_expr,
        m.num_params,
        m.num_indices,
        m.all_len,
        m.ctors_len,
        m.lp_len,
        m.is_rec,
        m.is_reflexive,
        m.num_nested,
        m.has_val,
        m.is_delta,
        m.is_pinned_nested,
    )
}

/// Construct a [`CicCtorInfo`] from [`CicEnvCtorMeta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_build_ctor_info(m: CicEnvCtorMeta) -> CicCtorInfo {
    CicCtorInfo::new(
        m.name,
        m.type_expr,
        m.induct,
        m.cidx,
        m.num_params,
        m.num_fields,
        m.lp_len,
        m.has_val,
        m.is_delta,
        m.is_pinned_nested,
    )
}

/// Construct a [`CicRecInfo`] from [`CicEnvRecMeta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_build_rec_info(m: CicEnvRecMeta) -> CicRecInfo {
    CicRecInfo::new(
        m.name,
        m.all_len,
        m.first_all,
        m.num_params,
        m.num_indices,
        m.num_motives,
        m.num_minors,
        m.rules_len,
        m.lp_len,
        m.k,
        m.has_val,
        m.is_delta,
        m.is_pinned_nested,
        m.first_all_pinned_nested,
    )
}

/// Construct a [`CicRecRuleInfo`] from a [`DagRecRuleCore`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_build_rec_rule_info(r: DagRecRuleCore) -> CicRecRuleInfo {
    CicRecRuleInfo::new(r.ctor, r.nfields, r.rhs)
}

/// Check if an expression node is a `Const` and map its `ReducibilityHint` to `CoreReducibilityHint`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_unfold_hint_for_node(
    tag: CicExprTag,
    hints: Option<ReducibilityHint>,
) -> Option<CoreReducibilityHint> {
    if !matches!(tag, CicExprTag::Const) {
        return None;
    }
    match hints {
        Some(h) => Some(cic_hint_to_core(h)),
        None => None,
    }
}

/// Check pinned-nested eligibility for an inductive/ctor declaration (`num_nested != 0 && pin_nest`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (num_nested != 0u64 && pin_nest)
))]
pub const fn cic_env_is_pinned_nested(num_nested: u64, pin_nest: bool) -> bool {
    num_nested != 0u64 && pin_nest
}

/// Strip `.rec` suffix length from recursor display bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_rec_prefix_len(name_bytes: &[u8]) -> Option<usize> {
    cic_strip_rec_suffix(name_bytes)
}

/// Return `true` iff a `mentions_ind_block` mode requests sibling scanning.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.0 == (mode == 0u8 || mode == 1u8)
        && res.1 == (mode != 0u8)
        && res.2 == (mode == 2u8)
))]
pub const fn cic_env_mentions_flags(mode: u8) -> (bool, bool, bool) {
    cic_mentions_mode_flags(mode)
}

/// Extract `(first_all, has_any)` from a recursor `all` slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_rec_head(all: &[u32]) -> (u32, bool) {
    cic_rec_first_all(all)
}

/// Verified SCC dependency collection lifting `scc_deps`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_scc_deps_core<H: CicEnvSccHost>(
    h: &mut H,
    rep: u32,
    all_ind: bool,
) -> Result<(), CicExecCoreError> {
    let mlen = h.sc_member_count();
    let mut ic: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= mlen && ic <= i,
        decreases mlen - i,
    ))]
    while i < mlen {
        let nm = h.sc_member_at(i);
        if h.sc_member_is_ind_family(nm) {
            ic = ic + 1usize;
        }
        i = i + 1usize;
    }
    let is_ind = cic_scc_is_ind_block(all_ind, mlen, ic);
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= mlen,
        decreases mlen - j,
    ))]
    while j < mlen {
        let nm = h.sc_member_at(j);
        if let Err(e) = h.sc_collect_member(nm) {
            return Err(e);
        }
        j = j + 1usize;
    }
    let rlen = h.sc_raw_dep_count();
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= rlen,
        decreases rlen - k,
    ))]
    while k < rlen {
        let dep = h.sc_raw_dep_at(k);
        if !h.sc_skip(dep) {
            let drep = h.sc_rep_of(dep);
            match cic_scc_emit_dep(h.sc_has_local(dep), drep, rep, is_ind) {
                Ok(Some(r)) => h.sc_emit_unique(r),
                Ok(None) => {}
                Err(e) => return Err(e),
            }
        }
        k = k + 1usize;
    }
    Ok(())
}

/// Verified iterative topological DFS driver lifting `topo_dfs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_topo_dfs_core<H: CicEnvTopoDfsHost>(
    h: &mut H,
    roots: &[u32],
    max_d: usize,
) -> Result<usize, CicExecCoreError> {
    let mut tot: usize = 0usize;
    let mut ri: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ri <= roots@.len(),
        decreases roots@.len() - ri,
    ))]
    while ri < roots.len() {
        let rn = roots[ri];
        let rr = h.td_rep_of(rn);
        if !cic_topo_root_done(h.td_state_get(rr)) {
            if let Err(e) = h.td_push_node(rr) {
                return Err(e);
            }
            h.td_state_set(rr, 1u8);
            let mut fuel: usize = DAG_CIC_ENV_MAX_WORK_FUEL;
            #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
            while fuel > 0usize {
                fuel = fuel - 1usize;
                if let Some(nr) = h.td_top_next_dep() {
                    let step = match cic_topo_dfs_classify_edge(h.td_state_get(nr)) {
                        Ok(s) => s,
                        Err(e) => return Err(e),
                    };
                    if matches!(step, CicTopoDfsStep::PushNode) {
                        if let Err(e) = h.td_push_node(nr) {
                            return Err(e);
                        }
                        h.td_state_set(nr, 1u8);
                    }
                } else {
                    match h.td_pop_emit_block() {
                        Some((done, mlen)) => {
                            h.td_state_set(done, 2u8);
                            tot = match cic_topo_accumulate_decls(tot, mlen, max_d) {
                                Ok(v) => v,
                                Err(e) => return Err(e),
                            };
                        }
                        None => break,
                    }
                }
            }
            if fuel == 0usize {
                return Err(CicExecCoreError::FuelExhausted);
            }
        }
        ri = ri + 1usize;
    }
    Ok(tot)
}

/// Verified multi-root inductive-block grouping phase lifting `topo_multi`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_topo_multi_group_core<H: CicEnvTopoMultiHost>(
    h: &mut H,
    roots: &[u32],
) -> Result<(), CicExecCoreError> {
    let mut all_exist = true;
    let mut ri: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ri <= roots@.len(),
        decreases roots@.len() - ri,
    ))]
    while ri < roots.len() {
        if !h.tm_decl_exists(roots[ri]) {
            all_exist = false;
        }
        ri = ri + 1usize;
    }
    if let Err(e) = cic_check_topo_roots(roots.len(), all_exist) {
        return Err(e);
    }
    let olen = h.tm_ord_len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= olen,
        decreases olen - i,
    ))]
    while i < olen {
        let nm = h.tm_ord_at(i);
        if let Some(root) = h.tm_ind_block_root_for(nm) {
            h.tm_add_ind_and_ctors(root, nm);
        }
        i = i + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= olen,
        decreases olen - j,
    ))]
    while j < olen {
        let nm = h.tm_ord_at(j);
        h.tm_attach_rec_if_matching(nm);
        j = j + 1usize;
    }
    let blen = h.tm_block_count();
    let mut bi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant bi <= blen,
        decreases blen - bi,
    ))]
    while bi < blen {
        if let Err(e) = h.tm_finalize_block(bi) {
            return Err(e);
        }
        bi = bi + 1usize;
    }
    Ok(())
}

/// Verified base-checkpoint declaration check loop lifting `checkpoint_base_dag_with_mode`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_ct, _cd, am)) => am <= DAG_CIC_ENV_PERMITTED_AXIOM_MASK,
            Err(_) => true,
        }
))]
pub fn cic_env_run_base_decls_core<H: CicEnvCheckpointHost>(
    h: &mut H,
) -> Result<CicEnvBaseDeclAcc, CicExecCoreError> {
    let n = h.cp_decl_count();
    let mut ct: usize = 0usize;
    let mut cd: usize = 0usize;
    let mut bmask: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            bmask <= DAG_CIC_ENV_PERMITTED_AXIOM_MASK,
        decreases n - i,
    ))]
    while i < n {
        let nm = h.cp_decl_at(i);
        let (nct, ncd, ab) = match h.cp_check_one_decl(nm, ct, cd) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if ab > DAG_CIC_ENV_PERMITTED_AXIOM_MASK {
            return Err(CicExecCoreError::ForbiddenAxiom);
        }
        ct = nct;
        cd = ncd;
        let next_mask = bmask | ab;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ax_mask_or_closed(bmask, ab);
        }
        bmask = next_mask;
        i = i + 1usize;
    }
    Ok((ct, cd, bmask))
}

/// Verified base-checkpoint SCC axiom-mask propagation loop lifting `checkpoint_base_dag_with_mode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_propagate_base_sccs_core<H: CicEnvCheckpointHost>(
    h: &mut H,
) -> Result<(), CicExecCoreError> {
    let n = h.cp_scc_block_count();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i,
    ))]
    while i < n {
        if let Err(e) = h.cp_propagate_scc_block(i) {
            return Err(e);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Check inductive-block member uniqueness and existence, mapping error to `CicExecCoreError`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> (decl_exists && inserted_fresh)
))]
pub const fn cic_env_check_ind_member(
    decl_exists: bool,
    inserted_fresh: bool,
) -> Result<(), CicExecCoreError> {
    if cic_check_ind_member_unique(decl_exists, inserted_fresh).is_ok() {
        Ok(())
    } else {
        Err(CicExecCoreError::InvalidInd)
    }
}

/// Check base decl IDs & increment counters (re-export wrapper for single-module imports).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_check_base_decl_step(
    nm: u32,
    lps: &[u32],
    type_expr: u64,
    value_expr: Option<u64>,
    kind: ExportDeclKind,
    ct: usize,
    cd: usize,
) -> Result<CicEnvDeclPair, CicExecCoreError> {
    cic_check_base_decl_ids_and_count(nm, lps, type_expr, value_expr, kind, ct, cd)
}

/// Compute `cic_ind_block_root` for inductive grouping.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ind_block_root_for(all: &[u32], nm: u32, same_all: bool) -> Option<u32> {
    cic_ind_block_root(all, nm, same_all)
}

/// Return whether a declaration kind belongs to the inductive family (`Ind | Ctor | Rec`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_is_ind_family(kind: ExportDeclKind) -> bool {
    cic_is_ind_family_kind(kind)
}

/// Return canonical SCC member ordering rank (`Ind=0, Ctor=1, Rec=2, other=3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn cic_env_scc_rank(kind: Option<ExportDeclKind>) -> u8 {
    cic_scc_kind_rank(kind)
}

/// Find `target` inside a multi-decl SCC block slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_find_in_scc(blk: &[u32], target: u32) -> Option<usize> {
    cic_find_u32_in_multi(blk, target)
}

/// Propagate SCC axiom masks in-place across edges `(es, ed)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_propagate_masks(mks: &mut [u8], es: &[usize], ed: &[usize]) {
    if es.len() != ed.len() {
        return;
    }
    cic_propagate_scc_axiom_masks(mks, es, ed);
}

/// Rehash an arena hashcons table after capacity growth.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_rehash_table(
    next: &mut [u32],
    nodes: &[CicExprNodeCore],
    us: &[u32],
    bytes: &[u8],
) -> Result<(), CicExecCoreError> {
    cic_rehash_arena_table(next, nodes, us, bytes)
}

/// Write a hashcons slot entry into the arena table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_write_hc_slot(
    table: &mut [u32],
    hash: u64,
    li: u32,
) -> Result<usize, CicExecCoreError> {
    cic_ea_write_hashcons_slot(table, hash, li)
}

/// Plan an expression-arena allocation against base + delta hashcons tables.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_plan_ea(
    base_hc: Option<&[u32]>,
    base_nodes: &[CicExprNodeCore],
    base_us: &[u32],
    base_bytes: &[u8],
    delta_hc: &[u32],
    delta_nodes: &[CicExprNodeCore],
    delta_us: &[u32],
    delta_bytes: &[u8],
    max_nodes: usize,
    nd: CicExprNodeCore,
    us: &[u32],
    lit: &[u8],
) -> Result<CicEaAllocPlan, CicExecCoreError> {
    cic_ea_plan_alloc(
        base_hc,
        base_nodes,
        base_us,
        base_bytes,
        delta_hc,
        delta_nodes,
        delta_us,
        delta_bytes,
        max_nodes,
        nd,
        us,
        lit,
    )
}

// ============================================================================
// Section 7: Witness Envelope Strict JSON, Slot Codec & BLAKE3 Digest Core
// ============================================================================

/// Pure `#![no_std]` host trait for recursive strict JSON value construction (`mini_json::pv`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait EnvJsonBuildHost<V> {
    fn jb_push_obj(&mut self);
    fn jb_obj_seen_slice(&self) -> &[[u8; 32]];
    fn jb_obj_insert_kv(
        &mut self,
        ka: usize,
        kb: usize,
        kh: [u8; 32],
        dup: bool,
        val: V,
    ) -> Result<(), StrictJsonErrClass>;
    fn jb_obj_check_key(
        &mut self,
        ka: usize,
        kb: usize,
        dup: bool,
    ) -> Result<(), StrictJsonErrClass>;
    fn jb_pop_obj(&mut self) -> V;
    fn jb_push_arr(&mut self);
    fn jb_arr_push(&mut self, val: V);
    fn jb_pop_arr(&mut self) -> V;
    fn jb_str(&mut self, a: usize, b: usize) -> Result<V, StrictJsonErrClass>;
    fn jb_int(&mut self, a: usize, b: usize) -> V;
    fn jb_bool(&mut self, v: bool) -> V;
    fn jb_null(&mut self) -> V;
}

/// Pure `#![no_std]` host trait for canonical JSON writing of `SlotWitnessEntry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait EnvJsonWriteHost {
    fn jw_str(&mut self, s: &str);
    fn jw_esc_str(&mut self, s: &str);
    fn jw_u32(&mut self, v: u32);
    fn jw_u64(&mut self, v: u64);
    fn jw_close_brace(&mut self);
}

/// Pure `#![no_std]` host trait for strict decoding of `SlotWitnessEntry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait EnvSlotReadHost {
    fn sr_u32(&mut self, k: &str) -> Result<u32, WitnessEnvCoreError>;
    fn sr_u64(&mut self, k: &str) -> Result<u64, WitnessEnvCoreError>;
    fn sr_kind_tag(
        &mut self,
    ) -> Result<(SlotLocationTag, &'static [&'static str]), WitnessEnvCoreError>;
    fn sr_check_keys(&mut self, allowed: &[&str]) -> Result<(), WitnessEnvCoreError>;
    fn sr_read_reg(&mut self) -> Result<(), WitnessEnvCoreError>;
}

/// Convert a `u64` strict JSON integer to `u32`, rejecting overflow as `StrictJsonErrClass::Overflow`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> v <= u32::MAX as u64,
        match res {
            Ok(x) => x as u64 == v,
            Err(e) => e == StrictJsonErrClass::Overflow,
        }
))]
pub const fn env_codec_u64_to_u32(v: u64) -> Result<u32, StrictJsonErrClass> {
    if v > u32::MAX as u64 {
        Err(StrictJsonErrClass::Overflow)
    } else {
        Ok(v as u32)
    }
}

/// Parse a strict decimal `u32` directly from ASCII bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_parse_u32(bytes: &[u8]) -> Result<u32, StrictJsonErrClass> {
    let v = match env_u64_cls(bytes) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    env_codec_u64_to_u32(v)
}

/// Classify a [`StrictJsonErrClass`] into a compact discriminant (`0..=3`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_err_class_code(c),
        res <= 3u8,
))]
pub const fn env_codec_err_class_code(c: StrictJsonErrClass) -> u8 {
    match c {
        StrictJsonErrClass::Syntax => 0u8,
        StrictJsonErrClass::Overflow => 1u8,
        StrictJsonErrClass::Depth => 2u8,
        StrictJsonErrClass::Duplicate => 3u8,
    }
}

/// Classify a [`SlotLocationTag`] into a compact discriminant (`0..=4`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_slot_tag_code(t),
        res <= 4u8,
))]
pub const fn env_codec_slot_tag_code(t: SlotLocationTag) -> u8 {
    match t {
        SlotLocationTag::Reg => 0u8,
        SlotLocationTag::Stack => 1u8,
        SlotLocationTag::Const => 2u8,
        SlotLocationTag::Folded => 3u8,
        SlotLocationTag::Dead => 4u8,
    }
}

/// Verified recursive strict RFC 8259 JSON value parser lifting `mini_json::pv`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(sc).cur.pos <= old(sc).cur.bytes@.len(),
        old(sc).max_depth <= MAX_STRICT_JSON_DEPTH,
    ensures
        final(sc).cur.pos <= final(sc).cur.bytes@.len(),
        final(sc).cur.bytes@ == old(sc).cur.bytes@,
        final(sc).max_depth == old(sc).max_depth,
        final(sc).preflight_dup == old(sc).preflight_dup,
    decreases fuel
))]
pub fn env_codec_parse_value<V, H: EnvJsonBuildHost<V>>(
    sc: &mut StrictJsonScanner<'_>,
    depth: usize,
    fuel: usize,
    h: &mut H,
) -> Result<V, StrictJsonErrClass> {
    if fuel == 0usize {
        return Err(StrictJsonErrClass::Depth);
    }
    let tok = match sc.next_tok(depth) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let nf = fuel - 1usize;
    match tok {
        StrictJsonTok::Obj(nd) => {
            h.jb_push_obj();
            let mut started = false;
            let mut guard = sc.cur.bytes.len().saturating_add(1usize);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    fuel > 0usize,
                    nf == fuel - 1usize,
                    sc.cur.pos <= sc.cur.bytes@.len(),
                    sc.max_depth == old(sc).max_depth,
                    sc.max_depth <= MAX_STRICT_JSON_DEPTH,
                    sc.cur.bytes@ == old(sc).cur.bytes@,
                    sc.max_depth == old(sc).max_depth,
                    sc.preflight_dup == old(sc).preflight_dup,
                decreases guard,
            ))]
            while guard > 0usize {
                guard = guard - 1usize;
                let step = match sc.next_obj_kv(&mut started, nd, h.jb_obj_seen_slice()) {
                    Ok(opt) => opt,
                    Err(e) => return Err(e),
                };
                match step {
                    Some(((ka, kb), kh, dup)) => {
                        if let Err(e) = h.jb_obj_check_key(ka, kb, dup) {
                            return Err(e);
                        }
                        let v = match env_codec_parse_value(sc, nd, nf, h) {
                            Ok(val) => val,
                            Err(e) => return Err(e),
                        };
                        if let Err(e) = h.jb_obj_insert_kv(ka, kb, kh, dup, v) {
                            return Err(e);
                        }
                    }
                    None => return Ok(h.jb_pop_obj()),
                }
            }
            Err(StrictJsonErrClass::Syntax)
        }
        StrictJsonTok::Arr(nd) => {
            h.jb_push_arr();
            let mut started = false;
            let mut guard = sc.cur.bytes.len().saturating_add(1usize);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    fuel > 0usize,
                    nf == fuel - 1usize,
                    sc.cur.pos <= sc.cur.bytes@.len(),
                    sc.max_depth == old(sc).max_depth,
                    sc.max_depth <= MAX_STRICT_JSON_DEPTH,
                    sc.cur.bytes@ == old(sc).cur.bytes@,
                    sc.max_depth == old(sc).max_depth,
                    sc.preflight_dup == old(sc).preflight_dup,
                decreases guard,
            ))]
            while guard > 0usize {
                guard = guard - 1usize;
                match sc.next_arr_elem(&mut started, nd) {
                    Ok(true) => {
                        let v = match env_codec_parse_value(sc, nd, nf, h) {
                            Ok(val) => val,
                            Err(e) => return Err(e),
                        };
                        h.jb_arr_push(v);
                    }
                    Ok(false) => return Ok(h.jb_pop_arr()),
                    Err(e) => return Err(e),
                }
            }
            Err(StrictJsonErrClass::Syntax)
        }
        StrictJsonTok::Str(a, b) => h.jb_str(a, b),
        StrictJsonTok::Int(a, b) => Ok(h.jb_int(a, b)),
        StrictJsonTok::Bool(v) => Ok(h.jb_bool(v)),
        StrictJsonTok::Null => Ok(h.jb_null()),
    }
}

/// Verified full strict RFC 8259 JSON document parser lifting `mini_json::parse_strict_json`
/// and minting [`VerifiedEnvelopeCodecWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_v, w)) =>
                spec_env_cw_wf(w)
                && spec_env_cw_raw_len(w) == bytes@.len()
                && spec_env_cw_eof(w),
            Err(_) => true,
        }
))]
pub fn env_codec_parse_strict_json_doc<V, H: EnvJsonBuildHost<V>>(
    bytes: &[u8],
    max_depth: usize,
    h: &mut H,
) -> Result<EnvCodecParseRes<V>, StrictJsonErrClass> {
    if max_depth > MAX_STRICT_JSON_DEPTH {
        return Err(StrictJsonErrClass::Depth);
    }
    if let Err(e) = validate_strict_json_document(bytes, max_depth) {
        if e != StrictJsonCoreError::DuplicateKey {
            return Err(env_map_strict_json_err_class(e));
        }
    }
    let mut sc = match StrictJsonScanner::new(bytes, max_depth) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    if sc.cur.pos > sc.cur.bytes.len() || sc.max_depth > MAX_STRICT_JSON_DEPTH {
        return Err(StrictJsonErrClass::Syntax);
    }
    let val = match env_codec_parse_value(&mut sc, 0usize, DAG_CIC_ENV_MAX_JSON_FUEL, h) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if let Err(e) = sc.finish() {
        return Err(e);
    }
    let w = match env_codec_verify_parse_witness(bytes.len(), max_depth, 0usize, true) {
        Ok(wit) => wit,
        Err(e) => return Err(e),
    };
    Ok((val, w))
}

/// Write canonical JSON for a `SlotWitnessEntry` via [`EnvJsonWriteHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_write_slot_entry<W: EnvJsonWriteHost>(
    w: &mut W,
    slot: u32,
    tag: SlotLocationTag,
    reg_str: &str,
    rbp_offset: u32,
    const_val: u64,
) {
    w.jw_str(DAG_CIC_ENV_SLOT_PREFIX_OPEN);
    w.jw_u32(slot);
    w.jw_str(DAG_CIC_ENV_SLOT_KIND_MID);
    match tag {
        SlotLocationTag::Reg => {
            w.jw_str(DAG_CIC_ENV_SLOT_REG_MID);
            w.jw_esc_str(reg_str);
            w.jw_close_brace();
        }
        SlotLocationTag::Stack => {
            w.jw_str(DAG_CIC_ENV_SLOT_STACK_MID);
            w.jw_u32(rbp_offset);
            w.jw_close_brace();
        }
        SlotLocationTag::Const => {
            w.jw_str(DAG_CIC_ENV_SLOT_CONST_MID);
            w.jw_u64(const_val);
            w.jw_close_brace();
        }
        SlotLocationTag::Folded => {
            w.jw_str(DAG_CIC_ENV_SLOT_FOLDED_END);
        }
        SlotLocationTag::Dead => {
            w.jw_str(DAG_CIC_ENV_SLOT_DEAD_END);
        }
    }
}

/// Decode a `SlotWitnessEntry` strictly via [`EnvSlotReadHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_read_slot_entry<H: EnvSlotReadHost>(
    h: &mut H,
) -> Result<EnvDecodedSlot, WitnessEnvCoreError> {
    let slot = match h.sr_u32("slot") {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (tag, keys) = match h.sr_kind_tag() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if let Err(e) = h.sr_check_keys(keys) {
        return Err(e);
    }
    match tag {
        SlotLocationTag::Reg => {
            if let Err(e) = h.sr_read_reg() {
                return Err(e);
            }
            Ok((slot, tag, 0u32, 0u64))
        }
        SlotLocationTag::Stack => {
            let off = match h.sr_u32("rbp_offset") {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((slot, tag, off, 0u64))
        }
        SlotLocationTag::Const => {
            let cv = match h.sr_u64("value") {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((slot, tag, 0u32, cv))
        }
        SlotLocationTag::Folded | SlotLocationTag::Dead => Ok((slot, tag, 0u32, 0u64)),
    }
}

/// Classify a slot-kind byte slice into `(SlotLocationTag, allowed_keys)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_classify_slot_kind(
    kind_bytes: &[u8],
) -> Result<EnvSlotKindSpec, WitnessEnvCoreError> {
    env_slot_tag(kind_bytes)
}

/// Verify witness-envelope section custody and mint [`VerifiedWitnessEnvelopeWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_verify_custody(
    schema: &[u8],
    present: [bool; 4],
    valid: [bool; 4],
) -> Result<VerifiedWitnessEnvelopeWitness, WitnessEnvCoreError> {
    env_custody(schema, present, valid)
}

// ============================================================================
// Section 8: Pure Verified DAG/CIC/Envelope Predicates, Formatters & Proof Lemmas
// ============================================================================

/// Compute decimal length of a `u64` in ASCII digits (`1..=20`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res >= 1usize && res <= 20usize
))]
pub const fn dag_u64_dec_len(mut v: u64) -> usize {
    let mut n: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n >= 1usize && n <= 20usize,
        decreases 20usize - n,
    ))]
    while v >= 10u64 && n < 20usize {
        v = v / 10u64;
        n = n + 1usize;
    }
    n
}

/// Write a `u64` in canonical ASCII decimal into `out[pos..]`, returning new cursor position.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pos <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        res >= pos && res <= final(out)@.len(),
))]
pub fn dag_write_u64_dec_into(mut v: u64, out: &mut [u8], pos: usize) -> usize {
    let mut tmp: [u8; 20] = [0u8; 20];
    let mut len: usize = 0usize;
    if v == 0u64 {
        tmp[0] = 0x30u8;
        len = 1usize;
    } else {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant len <= 20usize,
            decreases 20usize - len,
        ))]
        while v > 0u64 && len < 20usize {
            let d = (v % 10u64) as u8;
            tmp[len] = 0x30u8 + d;
            v = v / 10u64;
            len = len + 1usize;
        }
    }
    let mut p = pos;
    let mut i = len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len && len <= 20usize,
            out@.len() == old(out)@.len(),
            pos <= p && p <= out@.len(),
        decreases i,
    ))]
    while i > 0usize {
        i = i - 1usize;
        if p < out.len() {
            out[p] = tmp[i];
            p = p + 1usize;
        }
    }
    p
}

/// Compute exact formatted byte length of a Lean name segment slice (`a.b.#3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_seg_fmt_len(segs: &[DagSegElem<'_>]) -> usize {
    let mut tot: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= segs@.len(),
        decreases segs@.len() - i,
    ))]
    while i < segs.len() {
        if i > 0usize {
            tot = tot.saturating_add(1usize);
        }
        let (k, s, v) = segs[i];
        if dag_seg_is_str(k) {
            tot = tot.saturating_add(s.len());
        } else {
            tot = tot
                .saturating_add(1usize)
                .saturating_add(dag_u64_dec_len(v));
        }
        i = i + 1usize;
    }
    tot
}

/// Format a Lean name segment slice (`a.b.#3`) into `out`, returning bytes written.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        res <= final(out)@.len(),
))]
pub fn dag_seg_fmt_into(segs: &[DagSegElem<'_>], out: &mut [u8]) -> usize {
    let mut pos: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= segs@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases segs@.len() - i,
    ))]
    while i < segs.len() {
        if i > 0usize && pos < out.len() {
            out[pos] = 0x2eu8;
            pos = pos + 1usize;
        }
        let (k, s, v) = segs[i];
        if dag_seg_is_str(k) {
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= s@.len(),
                    out@.len() == old(out)@.len(),
                    pos <= out@.len(),
                decreases s@.len() - j,
            ))]
            while j < s.len() {
                if pos < out.len() {
                    out[pos] = s[j];
                    pos = pos + 1usize;
                }
                j = j + 1usize;
            }
        } else {
            if pos < out.len() {
                out[pos] = 0x23u8;
                pos = pos + 1usize;
            }
            pos = dag_write_u64_dec_into(v, out, pos);
        }
        i = i + 1usize;
    }
    pos
}

/// Validate a quoted JSON span `[qs, qe)` inside a line buffer of length `buf_len`,
/// returning its unquoted inner range `(qs + 1, qe - 1)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((a, b)) => a <= b && b <= buf_len && qs < a && b < qe && qe <= buf_len,
            Err(_) => true,
        }
))]
pub const fn dag_quoted_span_inner(
    qs: usize,
    qe: usize,
    buf_len: usize,
) -> Result<(usize, usize), OptionBDagCoreError> {
    if qe > buf_len || qe < 2usize || qs > qe - 2usize {
        Err(OptionBDagCoreError::ParseInvalid)
    } else {
        Ok((qs + 1usize, qe - 1usize))
    }
}

/// Validate an arbitrary sub-span `[s, e)` inside a buffer of length `buf_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> (s <= e && e <= buf_len)
))]
pub const fn dag_span_in_bounds(
    s: usize,
    e: usize,
    buf_len: usize,
) -> Result<(), OptionBDagCoreError> {
    if s <= e && e <= buf_len {
        Ok(())
    } else {
        Err(OptionBDagCoreError::ParseInvalid)
    }
}

/// Return `true` iff a byte slice contains an ASCII backslash (`0x5c`), requiring JSON unescaping.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> exists|k: int| 0 <= k < bs@.len() && bs@[k] == 0x5cu8
))]
pub fn dag_needs_json_unescape(bs: &[u8]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bs@.len(),
            forall|k: int| 0 <= k < i ==> bs@[k] != 0x5cu8,
        decreases bs@.len() - i,
    ))]
    while i < bs.len() {
        if bs[i] == 0x5cu8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Return `true` iff `kind` is a numeric Lean name segment (`kind == 2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (kind == 2u8)))]
pub const fn dag_seg_is_num(kind: u8) -> bool {
    kind == 2u8
}

/// Return `true` iff `kind` is a valid Lean name segment tag (`1` or `2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (kind == 1u8 || kind == 2u8)))]
pub const fn dag_seg_tag_valid(kind: u8) -> bool {
    kind == 1u8 || kind == 2u8
}

/// Return `true` iff a permitted axiom mask is bounded (`<= 0x07`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (mask <= OPTB_PERMITTED_AXIOM_MASK_MAX)))]
pub const fn dag_ax_mask_is_valid(mask: u8) -> bool {
    mask <= OPTB_PERMITTED_AXIOM_MASK_MAX
}

/// Return `true` iff a permitted axiom mask has zero axioms set (`mask == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (mask == 0u8)))]
pub const fn dag_ax_mask_is_empty(mask: u8) -> bool {
    mask == 0u8
}

/// Return `true` iff `propext` (bit 0) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 1u8) != 0u8)))]
pub const fn dag_ax_mask_has_propext(mask: u8) -> bool {
    (mask & 1u8) != 0u8
}

/// Return `true` iff `Classical.choice` (bit 1) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 2u8) != 0u8)))]
pub const fn dag_ax_mask_has_choice(mask: u8) -> bool {
    (mask & 2u8) != 0u8
}

/// Return `true` iff `Quot.sound` (bit 2) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 4u8) != 0u8)))]
pub const fn dag_ax_mask_has_quot(mask: u8) -> bool {
    (mask & 4u8) != 0u8
}

/// Return `true` iff axiom bitmask `sub` is a subset of `sup` (`(sub & !sup) == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((sub & !sup) == 0u8)))]
pub const fn dag_ax_mask_is_subset(sub: u8, sup: u8) -> bool {
    (sub & !sup) == 0u8
}

/// Return the initial `BE` task stack capacity (`16` for check-list, `64` for decode-list).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (if is_decode { 64usize } else { 16usize })
))]
pub const fn dag_be_initial_cap(is_decode: bool) -> usize {
    if is_decode {
        64usize
    } else {
        16usize
    }
}

/// Map inductive-block span slot `0..=2` to its `ExportDeclKind` (`Ind`, `Ctor`, `Rec`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures (slot < 3usize) <==> res.is_some()
))]
pub const fn dag_ind_block_slot_kind(slot: usize) -> Option<ExportDeclKind> {
    if slot == 0usize {
        Some(ExportDeclKind::Ind)
    } else if slot == 1usize {
        Some(ExportDeclKind::Ctor)
    } else if slot == 2usize {
        Some(ExportDeclKind::Rec)
    } else {
        None
    }
}

/// Return `true` iff an `ExportDeclKind` belongs to the inductive family (`Ind | Ctor | Rec`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_decl_kind_is_ind_family(kind: ExportDeclKind) -> bool {
    matches!(
        kind,
        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
    )
}

/// Return `true` iff an `ExportDeclKind` carries an `all` type-family slice (`Ind | Rec`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_decl_kind_has_all(kind: ExportDeclKind) -> bool {
    matches!(kind, ExportDeclKind::Ind | ExportDeclKind::Rec)
}

/// Return `true` iff an `ExportDeclKind` carries a `ctors` slice (`Ind`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_decl_kind_has_ctors(kind: ExportDeclKind) -> bool {
    matches!(kind, ExportDeclKind::Ind)
}

/// Return `true` iff an `ExportDeclKind` carries a `rules` slice (`Rec`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_decl_kind_has_rules(kind: ExportDeclKind) -> bool {
    matches!(kind, ExportDeclKind::Rec)
}

/// Return `true` iff an `ExportDeclKind` is a value-bearing decl (`Def | Thm | Opaque`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_decl_kind_has_value(kind: ExportDeclKind) -> bool {
    matches!(
        kind,
        ExportDeclKind::Def | ExportDeclKind::Thm | ExportDeclKind::Opaque
    )
}

/// Return `true` iff `ExportLevel` is compound (`Succ | Max | IMax`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_lvl_is_compound(lv: ExportLevel) -> bool {
    matches!(
        lv,
        ExportLevel::Succ(_) | ExportLevel::Max(_, _) | ExportLevel::IMax(_, _)
    )
}

/// Return the child arity (`0`, `1`, or `2`) of an `ExportLevel`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 2usize))]
pub const fn dag_lvl_arity(lv: ExportLevel) -> usize {
    match lv {
        ExportLevel::Zero | ExportLevel::Param(_) => 0usize,
        ExportLevel::Succ(_) => 1usize,
        ExportLevel::Max(_, _) | ExportLevel::IMax(_, _) => 2usize,
    }
}

/// Return the compact tag (`0..=4`) of an `ExportLevel`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 4u8))]
pub const fn dag_lvl_tag(lv: ExportLevel) -> u8 {
    match lv {
        ExportLevel::Zero => 0u8,
        ExportLevel::Succ(_) => 1u8,
        ExportLevel::Max(_, _) => 2u8,
        ExportLevel::IMax(_, _) => 3u8,
        ExportLevel::Param(_) => 4u8,
    }
}

/// Return `true` iff `counts` satisfy basic DAG table cardinality invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (counts[0] >= 1usize && counts[1] >= 1usize && counts[4] <= counts[3])
))]
pub const fn dag_counts_wf(counts: DagBuilderCounts) -> bool {
    counts[0] >= 1usize && counts[1] >= 1usize && counts[4] <= counts[3]
}

/// Check whether `VerifiedDagBuilderWitness` proves raw size within `max_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires spec_dag_bw_wf(*w),
    ensures res == true,
))]
pub const fn dag_bw_raw_within_cap(w: &VerifiedDagBuilderWitness) -> bool {
    w.raw_len() <= w.max_bytes()
}

/// Check whether `VerifiedDagBuilderWitness` has at least one declaration.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (spec_dag_bw_decls(*w) > 0usize)
))]
pub const fn dag_bw_has_decls(w: &VerifiedDagBuilderWitness) -> bool {
    w.decl_count() > 0usize
}

/// Check whether a CIC cache slot index is strictly in bounds (`< 3`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (slot < DAG_CIC_ENV_CACHE_SLOTS)))]
pub const fn cic_env_cache_slot_valid(slot: usize) -> bool {
    slot < DAG_CIC_ENV_CACHE_SLOTS
}

/// Return `true` iff a CIC cache slot index is the closed-WHNF slot (`0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (slot == 0usize)))]
pub const fn cic_env_cache_slot_is_whnf(slot: usize) -> bool {
    slot == 0usize
}

/// Return `true` iff a CIC cache slot index is the checked-type slot (`1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (slot == 1usize)))]
pub const fn cic_env_cache_slot_is_checked(slot: usize) -> bool {
    slot == 1usize
}

/// Return `true` iff a CIC cache slot index is the inferred-type slot (`2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (slot == 2usize)))]
pub const fn cic_env_cache_slot_is_inferred(slot: usize) -> bool {
    slot == 2usize
}

/// Return `true` iff a 64-bit export ID has the delta high bit (`1 << 63`) clear.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == ((id & (1u64 << 63u64)) == 0u64)
))]
pub const fn cic_env_id_is_base(id: u64) -> bool {
    (id & (1u64 << 63u64)) == 0u64
}

/// Return `true` iff a 32-bit name ID has the delta high bit (`1 << 31`) clear.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == ((id & (1u32 << 31u32)) == 0u32)
))]
pub const fn cic_env_name_is_base(id: u32) -> bool {
    (id & (1u32 << 31u32)) == 0u32
}

/// Return `true` iff both 32-bit name IDs belong to the base checkpoint (neither is delta-tagged).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (((a & (1u32 << 31u32)) == 0u32) && ((b & (1u32 << 31u32)) == 0u32))
))]
pub const fn cic_env_names_both_base(a: u32, b: u32) -> bool {
    cic_env_name_is_base(a) && cic_env_name_is_base(b)
}

/// Return `true` iff a topological DFS state value means unvisited (`None`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == st.is_none()))]
pub const fn cic_env_topo_is_unvisited(st: Option<u8>) -> bool {
    st.is_none()
}

/// Return `true` iff a topological DFS state value means currently on stack (`Some(1)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (st == Some(1u8))))]
pub const fn cic_env_topo_is_visiting(st: Option<u8>) -> bool {
    matches!(st, Some(1u8))
}

/// Return `true` iff a topological DFS state value means completed (`Some(2)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (st == Some(2u8))))]
pub const fn cic_env_topo_is_done(st: Option<u8>) -> bool {
    matches!(st, Some(2u8))
}

/// Return `true` iff an SCC block has more than 1 member (requiring fixed-point mask propagation).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (blk_len > 1usize)))]
pub const fn cic_env_scc_is_multi(blk_len: usize) -> bool {
    blk_len > 1usize
}

/// Return `true` iff SCC edge indices `(src, dst)` are both in bounds of `blk_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (src < blk_len && dst < blk_len)
))]
pub const fn cic_env_scc_edge_in_bounds(src: usize, dst: usize, blk_len: usize) -> bool {
    src < blk_len && dst < blk_len
}

/// Return `true` iff `steps_used <= limits.max_steps`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (steps_used <= limits.max_steps)))]
pub const fn cic_env_steps_within(steps_used: u64, limits: KernelCheckLimits) -> bool {
    steps_used <= limits.max_steps
}

/// Return `true` iff `expr_nodes <= limits.max_expr_nodes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (expr_nodes <= limits.max_expr_nodes)))]
pub const fn cic_env_nodes_within(expr_nodes: usize, limits: KernelCheckLimits) -> bool {
    expr_nodes <= limits.max_expr_nodes
}

/// Return `true` iff `decls <= limits.max_decls`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (decls <= limits.max_decls)))]
pub const fn cic_env_decls_within(decls: usize, limits: KernelCheckLimits) -> bool {
    decls <= limits.max_decls
}

/// Return `true` iff `depth <= limits.max_depth`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (depth <= limits.max_depth)))]
pub const fn cic_env_depth_within(depth: usize, limits: KernelCheckLimits) -> bool {
    depth <= limits.max_depth
}

/// Check whether `VerifiedCicEnvStateWitness` has zero axioms used (`permitted_axiom_mask == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (spec_cic_ew_ax_mask(*w) == 0u8)
))]
pub const fn cic_ew_is_axiom_free(w: &VerifiedCicEnvStateWitness) -> bool {
    w.permitted_axiom_mask() == 0u8
}

/// Check whether `VerifiedCicEnvStateWitness` respects all budget bounds (`steps`, `nodes`, `sccs`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires spec_cic_ew_wf(*w),
    ensures res == true,
))]
pub const fn cic_ew_within_budget(w: &VerifiedCicEnvStateWitness) -> bool {
    w.steps_used() <= w.max_steps()
        && w.expr_nodes_allocated() <= w.max_expr_nodes()
        && w.topo_sccs() <= w.checked_decls()
}

/// Check whether `VerifiedCicEnvStateWitness` certifies a non-empty base checkpoint.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (spec_cic_ew_is_base(*w) && spec_cic_ew_base_decls(*w) > 0usize && spec_cic_ew_closure_nz(*w))
))]
pub const fn cic_ew_is_valid_base(w: &VerifiedCicEnvStateWitness) -> bool {
    w.is_base_checkpoint() && w.base_decl_count() > 0usize && w.base_closure_nonzero()
}

/// Check if a buffer truncation target `new_len` does not exceed current length `cur_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (new_len <= cur_len)))]
pub const fn cic_env_trunc_valid(new_len: usize, cur_len: usize) -> bool {
    new_len <= cur_len
}

/// Check if a recording observer still has spare capacity (`len < max_events`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (len < max_events)))]
pub const fn cic_env_observer_has_room(len: usize, max_events: usize) -> bool {
    len < max_events
}

/// Return `true` iff `depth < max_depth && max_depth <= MAX_STRICT_JSON_DEPTH`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (depth < max_depth && max_depth <= MAX_STRICT_JSON_DEPTH)
))]
pub const fn env_codec_can_descend(depth: usize, max_depth: usize) -> bool {
    depth < max_depth && max_depth <= MAX_STRICT_JSON_DEPTH
}

/// Return `true` iff `max_depth <= MAX_STRICT_JSON_DEPTH`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (max_depth <= MAX_STRICT_JSON_DEPTH)
))]
pub const fn env_codec_max_depth_ok(max_depth: usize) -> bool {
    max_depth <= MAX_STRICT_JSON_DEPTH
}

/// Return `true` iff allocation section bit (bit 0) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 1u8) != 0u8)))]
pub const fn env_codec_mask_has_alloc(mask: u8) -> bool {
    (mask & 1u8) != 0u8
}

/// Return `true` iff rewrite section bit (bit 1) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 2u8) != 0u8)))]
pub const fn env_codec_mask_has_rewrite(mask: u8) -> bool {
    (mask & 2u8) != 0u8
}

/// Return `true` iff dependency section bit (bit 2) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 4u8) != 0u8)))]
pub const fn env_codec_mask_has_dep(mask: u8) -> bool {
    (mask & 4u8) != 0u8
}

/// Return `true` iff layout section bit (bit 3) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == ((mask & 8u8) != 0u8)))]
pub const fn env_codec_mask_has_layout(mask: u8) -> bool {
    (mask & 8u8) != 0u8
}

/// Return `true` iff a 4-bit section mask is non-empty and bounded (`1..=0x0f`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (mask >= 1u8 && mask <= 0x0fu8)))]
pub const fn env_codec_mask_nonempty(mask: u8) -> bool {
    mask >= 1u8 && mask <= 0x0fu8
}

/// Return `true` iff all 4 optional sections are present (`mask == 0x0f`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (mask == 0x0fu8)))]
pub const fn env_codec_mask_all_four(mask: u8) -> bool {
    mask == 0x0fu8
}

/// Return `true` iff a `SlotLocationTag` carries a payload field (`Reg | Stack | Const`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_has_payload(tag: SlotLocationTag) -> bool {
    matches!(
        tag,
        SlotLocationTag::Reg | SlotLocationTag::Stack | SlotLocationTag::Const
    )
}

/// Return `true` iff a `SlotLocationTag` carries a numeric payload (`Stack | Const`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_is_numeric(tag: SlotLocationTag) -> bool {
    matches!(tag, SlotLocationTag::Stack | SlotLocationTag::Const)
}

/// Return `true` iff `tag` is `SlotLocationTag::Reg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_is_reg(tag: SlotLocationTag) -> bool {
    matches!(tag, SlotLocationTag::Reg)
}

/// Return `true` iff `tag` is `SlotLocationTag::Stack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_is_stack(tag: SlotLocationTag) -> bool {
    matches!(tag, SlotLocationTag::Stack)
}

/// Return `true` iff `tag` is `SlotLocationTag::Const`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_is_const(tag: SlotLocationTag) -> bool {
    matches!(tag, SlotLocationTag::Const)
}

/// Return `true` iff `tag` is `SlotLocationTag::Folded`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_is_folded(tag: SlotLocationTag) -> bool {
    matches!(tag, SlotLocationTag::Folded)
}

/// Return `true` iff `tag` is `SlotLocationTag::Dead`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_is_dead(tag: SlotLocationTag) -> bool {
    matches!(tag, SlotLocationTag::Dead)
}

/// Return the exact required JSON key count for a `SlotLocationTag` (`3` for payload, `2` for unit).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == 2usize || res == 3usize))]
pub const fn env_codec_slot_key_count(tag: SlotLocationTag) -> usize {
    match tag {
        SlotLocationTag::Reg | SlotLocationTag::Stack | SlotLocationTag::Const => 3usize,
        SlotLocationTag::Folded | SlotLocationTag::Dead => 2usize,
    }
}

/// Return the canonical JSON wire middle/end fragment for a `SlotLocationTag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_slot_wire_frag(tag: SlotLocationTag) -> &'static str {
    match tag {
        SlotLocationTag::Reg => DAG_CIC_ENV_SLOT_REG_MID,
        SlotLocationTag::Stack => DAG_CIC_ENV_SLOT_STACK_MID,
        SlotLocationTag::Const => DAG_CIC_ENV_SLOT_CONST_MID,
        SlotLocationTag::Folded => DAG_CIC_ENV_SLOT_FOLDED_END,
        SlotLocationTag::Dead => DAG_CIC_ENV_SLOT_DEAD_END,
    }
}

/// Return `true` iff `c` is `StrictJsonErrClass::Duplicate`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_err_is_dup(c: StrictJsonErrClass) -> bool {
    matches!(c, StrictJsonErrClass::Duplicate)
}

/// Return `true` iff `c` is `StrictJsonErrClass::Depth`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_err_is_depth(c: StrictJsonErrClass) -> bool {
    matches!(c, StrictJsonErrClass::Depth)
}

/// Return `true` iff `c` is `StrictJsonErrClass::Overflow`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_err_is_overflow(c: StrictJsonErrClass) -> bool {
    matches!(c, StrictJsonErrClass::Overflow)
}

/// Return `true` iff `c` is `StrictJsonErrClass::Syntax`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_codec_err_is_syntax(c: StrictJsonErrClass) -> bool {
    matches!(c, StrictJsonErrClass::Syntax)
}

/// Return `true` iff a `u64` value fits cleanly inside `u32`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == (v <= u32::MAX as u64)))]
pub const fn env_codec_u64_fits_u32(v: u64) -> bool {
    v <= u32::MAX as u64
}

/// Return `true` iff `VerifiedEnvelopeCodecWitness` carries a digested canonical envelope.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (spec_env_cw_schema_v1(*w) && spec_env_cw_canon_len(*w) > 0usize)
))]
pub const fn env_codec_w_is_digested(w: &VerifiedEnvelopeCodecWitness) -> bool {
    w.schema_v1_matched() && w.canonical_len() > 0usize
}

/// Return `true` iff `VerifiedEnvelopeCodecWitness` certifies a schema-v1 validated envelope.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (spec_env_cw_schema_v1(*w) && spec_env_cw_sec_count(*w) >= 1usize)
))]
pub const fn env_codec_w_is_schema_bound(w: &VerifiedEnvelopeCodecWitness) -> bool {
    w.schema_v1_matched() && w.section_count() >= 1usize
}

/// Return `true` iff an ASCII byte is RFC 8259 JSON whitespace (`SP | HT | LF | CR`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8)
))]
pub const fn env_codec_is_json_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8
}

/// Return `true` iff an ASCII byte requires escaping inside a JSON string (`< 0x20`, `\"`, `\\`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == (b < 0x20u8 || b == 0x22u8 || b == 0x5cu8)
))]
pub const fn env_codec_byte_needs_escape(b: u8) -> bool {
    b < 0x20u8 || b == 0x22u8 || b == 0x5cu8
}

#[cfg(verus_keep_ghost)]
verus! {

pub proof fn lemma_ax_mask_zero_subset_all(sup: u8)
    ensures
        (0u8 & !sup) == 0u8,
{
    assert((0u8 & !sup) == 0u8) by (bit_vector);
}

pub proof fn lemma_ax_mask_subset_reflexive(a: u8)
    ensures
        (a & !a) == 0u8,
{
    assert((a & !a) == 0u8) by (bit_vector);
}

pub proof fn lemma_ax_mask_subset_transitive(a: u8, b: u8, c: u8)
    requires
        (a & !b) == 0u8,
        (b & !c) == 0u8,
    ensures
        (a & !c) == 0u8,
{
    assert((a & !c) == 0u8) by (bit_vector)
        requires (a & !b) == 0u8 && (b & !c) == 0u8;
}

pub proof fn lemma_ax_mask_or_idempotent(a: u8)
    ensures
        (a | a) == a,
{
    assert((a | a) == a) by (bit_vector);
}

pub proof fn lemma_ax_mask_or_commutative(a: u8, b: u8)
    ensures
        (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_ax_mask_or_associative(a: u8, b: u8, c: u8)
    ensures
        ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

pub proof fn lemma_ax_mask_or_superset_left(a: u8, b: u8)
    ensures
        (a & !(a | b)) == 0u8,
{
    assert((a & !(a | b)) == 0u8) by (bit_vector);
}

pub proof fn lemma_ax_mask_or_superset_right(a: u8, b: u8)
    ensures
        (b & !(a | b)) == 0u8,
{
    assert((b & !(a | b)) == 0u8) by (bit_vector);
}

pub proof fn lemma_ax_mask_zero_identity(a: u8)
    ensures
        (a | 0u8) == a,
{
    assert((a | 0u8) == a) by (bit_vector);
}

pub proof fn lemma_ax_mask_bounded_subset_max(a: u8)
    requires
        a <= 7u8,
    ensures
        (a & !7u8) == 0u8,
{
    assert((a & !7u8) == 0u8) by (bit_vector)
        requires a <= 7u8;
}

pub proof fn lemma_sec_mask_all_four_count()
    ensures
        spec_count_sec_mask(0x0fu8) == 4usize,
{
    assert((0x0fu8 & 1u8) != 0u8) by (bit_vector);
    assert((0x0fu8 & 2u8) != 0u8) by (bit_vector);
    assert((0x0fu8 & 4u8) != 0u8) by (bit_vector);
    assert((0x0fu8 & 8u8) != 0u8) by (bit_vector);
}

pub proof fn lemma_sec_mask_zero_count()
    ensures
        spec_count_sec_mask(0u8) == 0usize,
{
    assert((0u8 & 1u8) == 0u8) by (bit_vector);
    assert((0u8 & 2u8) == 0u8) by (bit_vector);
    assert((0u8 & 4u8) == 0u8) by (bit_vector);
    assert((0u8 & 8u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_sec_mask_single_bit_count_one(k: u8)
    requires
        k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8,
    ensures
        spec_count_sec_mask(k) == 1usize,
{
    assert(
        ((k == 1u8) ==> ((k & 1u8) != 0u8 && (k & 2u8) == 0u8 && (k & 4u8) == 0u8 && (k & 8u8) == 0u8))
        && ((k == 2u8) ==> ((k & 1u8) == 0u8 && (k & 2u8) != 0u8 && (k & 4u8) == 0u8 && (k & 8u8) == 0u8))
        && ((k == 4u8) ==> ((k & 1u8) == 0u8 && (k & 2u8) == 0u8 && (k & 4u8) != 0u8 && (k & 8u8) == 0u8))
        && ((k == 8u8) ==> ((k & 1u8) == 0u8 && (k & 2u8) == 0u8 && (k & 4u8) == 0u8 && (k & 8u8) != 0u8))
    ) by (bit_vector);
}

pub proof fn lemma_delta_id_base_disjoint_from_tag(id: u64)
    requires
        (id & (1u64 << 63u64)) == 0u64,
    ensures
        ((id | (1u64 << 63u64)) & (1u64 << 63u64)) != 0u64,
{
    assert(((id | (1u64 << 63u64)) & (1u64 << 63u64)) != 0u64) by (bit_vector);
}

pub proof fn lemma_delta_name_base_disjoint_from_tag(id: u32)
    requires
        (id & (1u32 << 31u32)) == 0u32,
    ensures
        ((id | (1u32 << 31u32)) & (1u32 << 31u32)) != 0u32,
{
    assert(((id | (1u32 << 31u32)) & (1u32 << 31u32)) != 0u32) by (bit_vector);
}

pub proof fn lemma_cache_slot_exhaustive(slot: usize)
    requires
        slot < DAG_CIC_ENV_CACHE_SLOTS,
    ensures
        slot == 0usize || slot == 1usize || slot == 2usize,
{
}

pub proof fn lemma_slot_tag_code_bounded(t: SlotLocationTag)
    ensures
        spec_slot_tag_code(t) <= 4u8,
{
}

pub proof fn lemma_err_class_code_bounded(c: StrictJsonErrClass)
    ensures
        spec_err_class_code(c) <= 3u8,
{
}

pub proof fn lemma_dag_bw_wf_top_le_decls(w: VerifiedDagBuilderWitness)
    requires
        spec_dag_bw_wf(w),
    ensures
        spec_dag_bw_top_decls(w) <= spec_dag_bw_decls(w),
{
}

pub proof fn lemma_dag_bw_wf_digest_nonzero(w: VerifiedDagBuilderWitness)
    requires
        spec_dag_bw_wf(w),
    ensures
        spec_digest32_nonzero(spec_dag_bw_b3(w)),
{
}

pub proof fn lemma_cic_ew_wf_base_nonempty(w: VerifiedCicEnvStateWitness)
    requires
        spec_cic_ew_wf(w),
        spec_cic_ew_is_base(w),
    ensures
        spec_cic_ew_base_decls(w) >= 1usize,
        spec_cic_ew_closure_nz(w),
{
}

pub proof fn lemma_cic_ew_wf_thm_plus_def_bounded(w: VerifiedCicEnvStateWitness)
    requires
        spec_cic_ew_wf(w),
    ensures
        spec_cic_ew_thms(w) as int + spec_cic_ew_defs(w) as int <= spec_cic_ew_checked_decls(w) as int,
{
}

pub proof fn lemma_env_cw_wf_schema_nonempty(w: VerifiedEnvelopeCodecWitness)
    requires
        spec_env_cw_wf(w),
        spec_env_cw_schema_v1(w),
    ensures
        spec_env_cw_sec_count(w) >= 1usize,
        spec_env_cw_sec_count(w) <= 4usize,
{
}

pub proof fn lemma_env_cw_wf_depth_le_max(w: VerifiedEnvelopeCodecWitness)
    requires
        spec_env_cw_wf(w),
    ensures
        spec_env_cw_depth(w) <= spec_env_cw_max_depth(w),
        spec_env_cw_max_depth(w) <= MAX_STRICT_JSON_DEPTH,
{
}

pub proof fn lemma_quoted_span_inner_strictly_shorter(qs: usize, qe: usize, a: usize, b: usize)
    requires
        qs < a,
        a <= b,
        b < qe,
    ensures
        b - a < qe - qs,
{
}

pub proof fn lemma_u64_to_u32_roundtrip(v: u64)
    requires
        v <= u32::MAX as u64,
    ensures
        ((v as u32) as u64) == v,
{
}

pub proof fn lemma_json_ws_disjoint_from_quote_and_backslash(b: u8)
    requires
        b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8,
    ensures
        b != 0x22u8 && b != 0x5cu8,
{
}

pub proof fn lemma_ascii_printable_non_quote_backslash_no_escape(b: u8)
    requires
        b >= 0x20u8,
        b != 0x22u8,
        b != 0x5cu8,
    ensures
        !(b < 0x20u8 || b == 0x22u8 || b == 0x5cu8),
{
}

pub proof fn lemma_scc_multi_implies_nonempty(n: usize)
    requires
        n > 1usize,
    ensures
        n >= 2usize && n > 0usize,
{
}

pub proof fn lemma_topo_states_mutually_exclusive(st: Option<u8>)
    ensures
        !(st.is_none() && st == Some(1u8)),
        !(st.is_none() && st == Some(2u8)),
        !(st == Some(1u8) && st == Some(2u8)),
{
}

} // verus!

// ============================================================================
// Section 9: Orphan-Free Collection Ops Traits & Shared Pure `#![no_std]` Types
// ============================================================================

/// Pure `#![no_std]` string-collection operations host (implemented once on a local ZST).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreStrOps<S> {
    fn s_new(&self) -> S;
    fn s_as_str<'a>(&self, s: &'a S) -> &'a str;
    fn s_from_utf8(&self, bs: &[u8]) -> Option<S>;
    fn s_clone(&self, s: &S) -> S;
}

/// Pure `#![no_std]` vector-collection operations host (implemented once on a local ZST).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreVecOps<V, T> {
    fn v_new(&self) -> V;
    fn v_with_cap(&self, cap: usize) -> V;
    fn v_len(&self, v: &V) -> usize;
    fn v_slice<'a>(&self, v: &'a V) -> &'a [T];
    fn v_mut_slice<'a>(&self, v: &'a mut V) -> &'a mut [T];
    fn v_push(&self, v: &mut V, item: T);
    fn v_pop(&self, v: &mut V) -> Option<T>;
    fn v_truncate(&self, v: &mut V, len: usize);
}

/// Pure `#![no_std]` map-collection operations host (implemented once on a local ZST).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreMapOps<M, K, V> {
    fn m_new(&self) -> M;
    fn m_len(&self, m: &M) -> usize;
    fn m_contains(&self, m: &M, k: &K) -> bool;
    fn m_get<'a>(&self, m: &'a M, k: &K) -> Option<&'a V>;
    fn m_get_mut<'a>(&self, m: &'a mut M, k: &K) -> Option<&'a mut V>;
    fn m_insert_fresh(&self, m: &mut M, k: K, v: V) -> bool;
    fn m_insert(&self, m: &mut M, k: K, v: V);
}

/// Pure `#![no_std]` set-collection operations host (implemented once on a local ZST).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreSetOps<S, T> {
    fn t_new(&self) -> S;
    fn t_contains(&self, s: &S, v: &T) -> bool;
    fn t_insert(&self, s: &mut S, v: T) -> bool;
    fn t_remove(&self, s: &mut S, v: &T) -> bool;
}

/// Pure `#![no_std]` deterministic `u32` set-to-vec projection host.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreSetCollectU32<S, V3> {
    fn t_collect_u32(&self, s: &S, out: &mut V3);
}

/// Pure `#![no_std]` cloning helper for `Vec<u32>` used in SCC/inductive blocks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreVecCloneU32<V3> {
    fn v_clone_u32(&self, v: &V3) -> V3;
}

/// Pure `#![no_std]` domain hasher trait implemented directly on `recipe::H`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDagHasher: Sized {
    fn h_raw(prefix: &[u8]) -> Self;
    fn h_dom(domain: &str) -> Self;
    fn h_bytes(&mut self, bs: &[u8]);
    fn h_bool(&mut self, b: bool);
    fn h_cstr(&mut self, s: &str);
    fn h_u64(&mut self, v: u64);
    fn h_fin(&self) -> [u8; 32];
}

/// Verified byte-slice equality helper (`#![no_std]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len() && a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Verified `u32`-slice equality helper (`#![no_std]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_u32_slices_eq(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len() && a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Pure `#![no_std]` slot location kind lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreSlotLocationKind<S> {
    Reg(S),
    Stack { rbp_offset: u32 },
    Const(u64),
    Folded,
    Dead,
}

/// Pure `#![no_std]` slot witness entry lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreSlotWitnessEntry<S> {
    pub slot: u32,
    pub location: CoreSlotLocationKind<S>,
}

/// Pure `#![no_std]` allocation witness lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreAllocationWitness<VR, VS> {
    pub frame_bytes: u64,
    pub saved_callee_regs: VR,
    pub slots: VS,
}

/// Pure `#![no_std]` rewrite site lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreRewriteSite<S> {
    pub offset: u64,
    pub original_len: u32,
    pub rewritten_len: u32,
    pub rule_id: S,
}

/// Pure `#![no_std]` rewrite witness lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreRewriteWitness<S, VR> {
    pub pass_name: S,
    pub rewritten_sites: VR,
}

/// Pure `#![no_std]` callee dependency entry lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreCalleeDependencyEntry<S> {
    pub symbol: S,
    pub artifact_blake3_hex: S,
    pub call_offset: u64,
}

/// Pure `#![no_std]` dependency witness lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDependencyWitness<VC> {
    pub callees: VC,
}

/// Pure `#![no_std]` fragment layout entry lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreFragmentLayoutEntry<VU> {
    pub offset: u64,
    pub len: u64,
    pub jump_targets: VU,
}

/// Pure `#![no_std]` layout witness lifted from `witness_envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreLayoutWitness<VF> {
    pub text_bytes: u64,
    pub epilogue_offset: u64,
    pub fragments: VF,
}

/// Pure `#![no_std]` export declaration record lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDecl<E, VL, DD> {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub level_params: VL,
    pub type_expr: E,
    pub value_expr: Option<E>,
    pub detail: DD,
}

/// Pure `#![no_std]` export literal lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreExportLit<S> {
    NatVal(S),
    StrVal(S),
}

/// Pure `#![no_std]` expected definition entry lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreOptionBNoStdExpectedDef<S, V> {
    pub name: S,
    pub expected: V,
}

/// Pure `#![no_std]` expected definition value lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreOptionBNoStdExpectedDefValue<A> {
    ExactDefValueAst(A),
    ByteListMatchingBlake3 {
        layout: ByteListLayout,
        expected_blake3: [u8; 32],
        expected_len: usize,
    },
}

/// Pure `#![no_std]` Option B binding specification lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNoStdOptionBBinding<S, A, VD, MP, VP> {
    pub theorem_name: S,
    pub expected_statement: A,
    pub expected_defs: VD,
    pub pinned_base_decls: MP,
    pub protected_namespaces: VP,
    pub max_export_bytes: usize,
}

/// Pure `#![no_std]` sealed recording unfold observer state lifted from `lean_kernel_nostd`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreRecordingUnfoldObserver<VE> {
    events: VE,
    max_events: usize,
    total_unfolds: u64,
    dropped_events: u64,
}

impl<VE> CoreRecordingUnfoldObserver<VE> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_empty(events: VE, max_events: usize) -> Self {
        Self {
            events,
            max_events,
            total_unfolds: 0u64,
            dropped_events: 0u64,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn max_events(&self) -> usize {
        self.max_events
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn total_unfolds(&self) -> u64 {
        self.total_unfolds
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dropped_events(&self) -> u64 {
        self.dropped_events
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn events_inner(&self) -> &VE {
        &self.events
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn events_mut(&mut self) -> &mut VE {
        &mut self.events
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn set_counts(&mut self, total: u64, dropped: u64) {
        self.total_unfolds = total;
        self.dropped_events = dropped;
    }
}

/// Pure `#![no_std]` declaration detail enum lifted from `option_b_dag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreDeclDetail<V3, VR> {
    Axiom,
    Def {
        hints: ReducibilityHint,
    },
    Thm,
    Opaque,
    Quot {
        quot_kind: QuotKind,
    },
    Ind {
        num_params: u64,
        num_indices: u64,
        all: V3,
        ctors: V3,
        is_rec: bool,
        is_reflexive: bool,
        num_nested: u64,
    },
    Ctor {
        induct: u32,
        cidx: u64,
        num_params: u64,
        num_fields: u64,
    },
    Rec {
        all: V3,
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        rules: VR,
        k: bool,
    },
}

/// Single-line alias for `dag_detail_as_ind`.
pub type CoreIndSlices<'a> = (u64, &'a [u32], &'a [u32], u64);

/// Single-line alias for `dag_detail_as_ctor`.
pub type CoreCtorNums = (u32, u64, u64, u64);

/// Single-line alias for `dag_detail_as_rec`.
pub type CoreRecSlices<'a, R> = (&'a [u32], u64, &'a [R]);

/// Single-line alias for `dag_detail_as_rec_full`.
pub type CoreRecFull<'a, R> = (&'a [u32], u64, u64, u64, u64, &'a [R], bool);

/// Project an inductive variant from [`CoreDeclDetail`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_detail_as_ind<'a, V3, VR, O: CoreVecOps<V3, u32>>(
    ops: &O,
    det: &'a CoreDeclDetail<V3, VR>,
) -> Option<CoreIndSlices<'a>> {
    match det {
        CoreDeclDetail::Ind {
            num_params,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested,
        } => Some((
            *num_params,
            ops.v_slice(all),
            ops.v_slice(ctors),
            *num_nested,
        )),
        _ => None,
    }
}

/// Project a constructor variant from [`CoreDeclDetail`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_detail_as_ctor<V3, VR>(det: &CoreDeclDetail<V3, VR>) -> Option<CoreCtorNums> {
    match det {
        CoreDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } => Some((*induct, *cidx, *num_params, *num_fields)),
        _ => None,
    }
}

/// Project a recursor variant from [`CoreDeclDetail`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_detail_as_rec<'a, V3, VR, R, O>(
    ops: &O,
    det: &'a CoreDeclDetail<V3, VR>,
) -> Option<CoreRecSlices<'a, R>>
where
    O: CoreVecOps<V3, u32> + CoreVecOps<VR, R>,
{
    match det {
        CoreDeclDetail::Rec {
            all,
            num_params,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules,
            k: _,
        } => Some((ops.v_slice(all), *num_params, ops.v_slice(rules))),
        _ => None,
    }
}

/// Project all recursor fields from [`CoreDeclDetail`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_detail_as_rec_full<'a, V3, VR, R, O>(
    ops: &O,
    det: &'a CoreDeclDetail<V3, VR>,
) -> Option<CoreRecFull<'a, R>>
where
    O: CoreVecOps<V3, u32> + CoreVecOps<VR, R>,
{
    match det {
        CoreDeclDetail::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => Some((
            ops.v_slice(all),
            *num_params,
            *num_indices,
            *num_motives,
            *num_minors,
            ops.v_slice(rules),
            *k,
        )),
        _ => None,
    }
}

/// Project a [`CoreDeclDetail`] into a borrowed [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_detail_as_core<'a, V3, VR, O: CoreVecOps<V3, u32>>(
    ops: &O,
    det: &'a CoreDeclDetail<V3, VR>,
) -> DagDetailRef<'a> {
    use crate::tcb_parsers::optb_dag_env_core::{dag_dr_ctor, dag_dr_ind, dag_dr_leaf, dag_dr_rec};
    match det {
        CoreDeclDetail::Axiom => dag_dr_leaf(ExportDeclKind::Axiom, None, None),
        CoreDeclDetail::Thm => dag_dr_leaf(ExportDeclKind::Thm, None, None),
        CoreDeclDetail::Opaque => dag_dr_leaf(ExportDeclKind::Opaque, None, None),
        CoreDeclDetail::Def { hints } => dag_dr_leaf(ExportDeclKind::Def, Some(*hints), None),
        CoreDeclDetail::Quot { quot_kind } => {
            dag_dr_leaf(ExportDeclKind::Quot, None, Some(*quot_kind))
        }
        CoreDeclDetail::Ind {
            num_params,
            num_indices,
            all,
            ctors,
            is_rec,
            is_reflexive,
            num_nested,
        } => dag_dr_ind(
            *num_params,
            *num_indices,
            *num_nested,
            *is_rec,
            *is_reflexive,
            ops.v_slice(all),
            ops.v_slice(ctors),
        ),
        CoreDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } => dag_dr_ctor(*induct, *cidx, *num_params, *num_fields),
        CoreDeclDetail::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules: _,
            k,
        } => dag_dr_rec(
            *num_params,
            *num_indices,
            *num_motives,
            *num_minors,
            *k,
            ops.v_slice(all),
        ),
    }
}

// ============================================================================
// Section 10: Lifted Witness Envelope Codec & Strict JSON Value Parser
// ============================================================================

/// Write a canonical JSON slice of `u64` values separated by commas.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_write_u64_array<W: EnvJsonWriteHost>(xs: &[u64], w: &mut W) {
    w.jw_str("[");
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        if i > 0usize {
            w.jw_str(",");
        }
        w.jw_u64(xs[i]);
        i = i + 1usize;
    }
    w.jw_str("]");
}

/// Write a canonical JSON array of escaped strings via [`CoreStrOps`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_write_str_array<S, O: CoreStrOps<S>, W: EnvJsonWriteHost>(
    ops: &O,
    xs: &[S],
    w: &mut W,
) {
    w.jw_str("[");
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        if i > 0usize {
            w.jw_str(",");
        }
        w.jw_esc_str(ops.s_as_str(&xs[i]));
        i = i + 1usize;
    }
    w.jw_str("]");
}

/// Write canonical JSON for a witness envelope's five fields via [`EnvJsonWriteHost`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_write_envelope_parts<S, VR, VS, VW, VC, VU, VF, O, W>(
    ops: &O,
    schema: &S,
    allocation: &Option<CoreAllocationWitness<VR, VS>>,
    rewrite: &Option<CoreRewriteWitness<S, VW>>,
    dependency: &Option<CoreDependencyWitness<VC>>,
    layout: &Option<CoreLayoutWitness<VF>>,
    w: &mut W,
) where
    O: CoreStrOps<S>
        + CoreVecOps<VR, S>
        + CoreVecOps<VS, CoreSlotWitnessEntry<S>>
        + CoreVecOps<VW, CoreRewriteSite<S>>
        + CoreVecOps<VC, CoreCalleeDependencyEntry<S>>
        + CoreVecOps<VU, u64>
        + CoreVecOps<VF, CoreFragmentLayoutEntry<VU>>,
    W: EnvJsonWriteHost,
{
    w.jw_str("{\"schema\":");
    w.jw_esc_str(ops.s_as_str(schema));
    w.jw_str(",\"allocation\":");
    match allocation {
        None => w.jw_str(DAG_CIC_ENV_JSON_NULL),
        Some(a) => {
            w.jw_str("{\"frame_bytes\":");
            w.jw_u64(a.frame_bytes);
            w.jw_str(",\"saved_callee_regs\":");
            env_codec_write_str_array(ops, ops.v_slice(&a.saved_callee_regs), w);
            w.jw_str(",\"slots\":[");
            let sl = ops.v_slice(&a.slots);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sl@.len(), decreases sl@.len() - i))]
            while i < sl.len() {
                if i > 0usize {
                    w.jw_str(",");
                }
                let s = &sl[i];
                match &s.location {
                    CoreSlotLocationKind::Reg(r) => {
                        env_codec_write_slot_entry(
                            w,
                            s.slot,
                            SlotLocationTag::Reg,
                            ops.s_as_str(r),
                            0u32,
                            0u64,
                        );
                    }
                    CoreSlotLocationKind::Stack { rbp_offset } => {
                        env_codec_write_slot_entry(
                            w,
                            s.slot,
                            SlotLocationTag::Stack,
                            "",
                            *rbp_offset,
                            0u64,
                        );
                    }
                    CoreSlotLocationKind::Const(v) => {
                        env_codec_write_slot_entry(w, s.slot, SlotLocationTag::Const, "", 0u32, *v);
                    }
                    CoreSlotLocationKind::Folded => {
                        env_codec_write_slot_entry(
                            w,
                            s.slot,
                            SlotLocationTag::Folded,
                            "",
                            0u32,
                            0u64,
                        );
                    }
                    CoreSlotLocationKind::Dead => {
                        env_codec_write_slot_entry(
                            w,
                            s.slot,
                            SlotLocationTag::Dead,
                            "",
                            0u32,
                            0u64,
                        );
                    }
                }
                i = i + 1usize;
            }
            w.jw_str("]}");
        }
    }
    w.jw_str(",\"rewrite\":");
    match rewrite {
        None => w.jw_str(DAG_CIC_ENV_JSON_NULL),
        Some(r) => {
            w.jw_str("{\"pass_name\":");
            w.jw_esc_str(ops.s_as_str(&r.pass_name));
            w.jw_str(",\"rewritten_sites\":[");
            let rs = ops.v_slice(&r.rewritten_sites);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rs@.len(), decreases rs@.len() - i))]
            while i < rs.len() {
                if i > 0usize {
                    w.jw_str(",");
                }
                let s = &rs[i];
                w.jw_str("{\"offset\":");
                w.jw_u64(s.offset);
                w.jw_str(",\"original_len\":");
                w.jw_u32(s.original_len);
                w.jw_str(",\"rewritten_len\":");
                w.jw_u32(s.rewritten_len);
                w.jw_str(",\"rule_id\":");
                w.jw_esc_str(ops.s_as_str(&s.rule_id));
                w.jw_close_brace();
                i = i + 1usize;
            }
            w.jw_str("]}");
        }
    }
    w.jw_str(",\"dependency\":");
    match dependency {
        None => w.jw_str(DAG_CIC_ENV_JSON_NULL),
        Some(d) => {
            w.jw_str("{\"callees\":[");
            let cs = ops.v_slice(&d.callees);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cs@.len(), decreases cs@.len() - i))]
            while i < cs.len() {
                if i > 0usize {
                    w.jw_str(",");
                }
                let c = &cs[i];
                w.jw_str("{\"symbol\":");
                w.jw_esc_str(ops.s_as_str(&c.symbol));
                w.jw_str(",\"artifact_blake3_hex\":");
                w.jw_esc_str(ops.s_as_str(&c.artifact_blake3_hex));
                w.jw_str(",\"call_offset\":");
                w.jw_u64(c.call_offset);
                w.jw_close_brace();
                i = i + 1usize;
            }
            w.jw_str("]}");
        }
    }
    w.jw_str(",\"layout\":");
    match layout {
        None => w.jw_str(DAG_CIC_ENV_JSON_NULL),
        Some(l) => {
            w.jw_str("{\"text_bytes\":");
            w.jw_u64(l.text_bytes);
            w.jw_str(",\"epilogue_offset\":");
            w.jw_u64(l.epilogue_offset);
            w.jw_str(",\"fragments\":[");
            let fs = ops.v_slice(&l.fragments);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= fs@.len(), decreases fs@.len() - i))]
            while i < fs.len() {
                if i > 0usize {
                    w.jw_str(",");
                }
                let f = &fs[i];
                w.jw_str("{\"offset\":");
                w.jw_u64(f.offset);
                w.jw_str(",\"len\":");
                w.jw_u64(f.len);
                w.jw_str(",\"jump_targets\":");
                env_codec_write_u64_array(ops.v_slice(&f.jump_targets), w);
                w.jw_close_brace();
                i = i + 1usize;
            }
            w.jw_str("]}");
        }
    }
    w.jw_close_brace();
}

/// Validate all four optional sections of a witness envelope and mint [`VerifiedWitnessEnvelopeWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_validate_envelope_parts<S, VR, VS, VW, VC, VU, VF, O>(
    ops: &O,
    schema: &S,
    allocation: &Option<CoreAllocationWitness<VR, VS>>,
    rewrite: &Option<CoreRewriteWitness<S, VW>>,
    dependency: &Option<CoreDependencyWitness<VC>>,
    layout: &Option<CoreLayoutWitness<VF>>,
) -> Result<VerifiedWitnessEnvelopeWitness, WitnessEnvCoreError>
where
    O: CoreStrOps<S>
        + CoreVecOps<VR, S>
        + CoreVecOps<VS, CoreSlotWitnessEntry<S>>
        + CoreVecOps<VW, CoreRewriteSite<S>>
        + CoreVecOps<VC, CoreCalleeDependencyEntry<S>>
        + CoreVecOps<VU, u64>
        + CoreVecOps<VF, CoreFragmentLayoutEntry<VU>>,
{
    use crate::tcb_parsers::optb_dag_env_core::{env_callee_ok, env_frag_ok, env_id_ok};
    let mut ao = true;
    if let Some(a) = allocation {
        let regs = ops.v_slice(&a.saved_callee_regs);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= regs@.len(), decreases regs@.len() - i))]
        while i < regs.len() {
            if env_id_ok(ops.s_as_str(&regs[i]).as_bytes()).is_err() {
                ao = false;
            }
            i = i + 1usize;
        }
        let sls = ops.v_slice(&a.slots);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= sls@.len(), decreases sls@.len() - j))]
        while j < sls.len() {
            if let CoreSlotLocationKind::Reg(r) = &sls[j].location {
                if env_id_ok(ops.s_as_str(r).as_bytes()).is_err() {
                    ao = false;
                }
            }
            j = j + 1usize;
        }
    }
    let mut wo = true;
    if let Some(w) = rewrite {
        if env_id_ok(ops.s_as_str(&w.pass_name).as_bytes()).is_err() {
            wo = false;
        }
        let rs = ops.v_slice(&w.rewritten_sites);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rs@.len(), decreases rs@.len() - i))]
        while i < rs.len() {
            if env_id_ok(ops.s_as_str(&rs[i].rule_id).as_bytes()).is_err() {
                wo = false;
            }
            i = i + 1usize;
        }
    }
    let mut do_ = true;
    if let Some(d) = dependency {
        let cs = ops.v_slice(&d.callees);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cs@.len(), decreases cs@.len() - i))]
        while i < cs.len() {
            if env_callee_ok(
                ops.s_as_str(&cs[i].symbol).as_bytes(),
                ops.s_as_str(&cs[i].artifact_blake3_hex).as_bytes(),
            )
            .is_err()
            {
                do_ = false;
            }
            i = i + 1usize;
        }
    }
    let mut lo = true;
    if let Some(l) = layout {
        let fs = ops.v_slice(&l.fragments);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= fs@.len(), decreases fs@.len() - i))]
        while i < fs.len() {
            if env_frag_ok(fs[i].len).is_err() {
                lo = false;
            }
            i = i + 1usize;
        }
    }
    env_custody(
        ops.s_as_str(schema).as_bytes(),
        [
            allocation.is_some(),
            rewrite.is_some(),
            dependency.is_some(),
            layout.is_some(),
        ],
        [ao, wo, do_, lo],
    )
}

/// Pure `#![no_std]` JSON object reader trait backing [`env_codec_read_envelope_parts`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreEnvJsonRead<S, V>: Sized {
    fn jr_check_keys(&self, v: &V, allowed: &[&str]) -> Result<(), WitnessEnvCoreError>;
    fn jr_req_u64(&self, v: &V, k: &str) -> Result<u64, WitnessEnvCoreError>;
    fn jr_req_u32(&self, v: &V, k: &str) -> Result<u32, WitnessEnvCoreError>;
    fn jr_req_str(&self, v: &V, k: &str) -> Result<S, WitnessEnvCoreError>;
    fn jr_req_arr<'a>(&self, v: &'a V, k: &str) -> Result<&'a [V], WitnessEnvCoreError>;
    fn jr_opt_val<'a>(&self, v: &'a V, k: &str) -> Option<&'a V>;
    fn jr_as_str(&self, v: &V) -> Result<S, WitnessEnvCoreError>;
    fn jr_as_u64(&self, v: &V) -> Result<u64, WitnessEnvCoreError>;
}

/// Single-line alias for the five decoded witness-envelope components.
pub type CoreEnvParts<S, VR, VS, VW, VC, VF> = (
    S,
    Option<CoreAllocationWitness<VR, VS>>,
    Option<CoreRewriteWitness<S, VW>>,
    Option<CoreDependencyWitness<VC>>,
    Option<CoreLayoutWitness<VF>>,
);

/// Verified full `WitnessEnvelopeV1` strict JSON decoder lifted from `witness_envelope.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_read_envelope_parts<S, V, VR, VS, VW, VC, VU, VF, O, H>(
    ops: &O,
    root: &V,
    h: &H,
) -> Result<CoreEnvParts<S, VR, VS, VW, VC, VF>, WitnessEnvCoreError>
where
    O: CoreStrOps<S>
        + CoreVecOps<VR, S>
        + CoreVecOps<VS, CoreSlotWitnessEntry<S>>
        + CoreVecOps<VW, CoreRewriteSite<S>>
        + CoreVecOps<VC, CoreCalleeDependencyEntry<S>>
        + CoreVecOps<VU, u64>
        + CoreVecOps<VF, CoreFragmentLayoutEntry<VU>>,
    H: CoreEnvJsonRead<S, V>,
{
    if let Err(e) = h.jr_check_keys(
        root,
        &["schema", "allocation", "rewrite", "dependency", "layout"],
    ) {
        return Err(e);
    }
    let schema = match h.jr_req_str(root, "schema") {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let allocation = match h.jr_opt_val(root, "allocation") {
        None => None,
        Some(av) => {
            if let Err(e) = h.jr_check_keys(av, &["frame_bytes", "saved_callee_regs", "slots"]) {
                return Err(e);
            }
            let frame_bytes = match h.jr_req_u64(av, "frame_bytes") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let ra = match h.jr_req_arr(av, "saved_callee_regs") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let mut saved_callee_regs = ops.v_with_cap(ra.len());
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ra@.len(), decreases ra@.len() - i))]
            while i < ra.len() {
                match h.jr_as_str(&ra[i]) {
                    Ok(x) => ops.v_push(&mut saved_callee_regs, x),
                    Err(e) => return Err(e),
                }
                i = i + 1usize;
            }
            let sa = match h.jr_req_arr(av, "slots") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let mut slots = ops.v_with_cap(sa.len());
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= sa@.len(), decreases sa@.len() - j))]
            while j < sa.len() {
                let sv = &sa[j];
                let slot = match h.jr_req_u32(sv, "slot") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let ks = match h.jr_req_str(sv, "kind") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let (tag, keys) = match env_slot_tag(ops.s_as_str(&ks).as_bytes()) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                if let Err(e) = h.jr_check_keys(sv, keys) {
                    return Err(e);
                }
                let location = match tag {
                    SlotLocationTag::Reg => match h.jr_req_str(sv, "reg") {
                        Ok(r) => CoreSlotLocationKind::Reg(r),
                        Err(e) => return Err(e),
                    },
                    SlotLocationTag::Stack => match h.jr_req_u32(sv, "rbp_offset") {
                        Ok(p) => CoreSlotLocationKind::Stack { rbp_offset: p },
                        Err(e) => return Err(e),
                    },
                    SlotLocationTag::Const => match h.jr_req_u64(sv, "value") {
                        Ok(c) => CoreSlotLocationKind::Const(c),
                        Err(e) => return Err(e),
                    },
                    SlotLocationTag::Folded => CoreSlotLocationKind::Folded,
                    SlotLocationTag::Dead => CoreSlotLocationKind::Dead,
                };
                ops.v_push(&mut slots, CoreSlotWitnessEntry { slot, location });
                j = j + 1usize;
            }
            Some(CoreAllocationWitness {
                frame_bytes,
                saved_callee_regs,
                slots,
            })
        }
    };
    let rewrite = match h.jr_opt_val(root, "rewrite") {
        None => None,
        Some(rv) => {
            if let Err(e) = h.jr_check_keys(rv, &["pass_name", "rewritten_sites"]) {
                return Err(e);
            }
            let pass_name = match h.jr_req_str(rv, "pass_name") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sa = match h.jr_req_arr(rv, "rewritten_sites") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let mut rewritten_sites = ops.v_with_cap(sa.len());
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sa@.len(), decreases sa@.len() - i))]
            while i < sa.len() {
                let sv = &sa[i];
                if let Err(e) =
                    h.jr_check_keys(sv, &["offset", "original_len", "rewritten_len", "rule_id"])
                {
                    return Err(e);
                }
                let offset = match h.jr_req_u64(sv, "offset") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let original_len = match h.jr_req_u32(sv, "original_len") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let rewritten_len = match h.jr_req_u32(sv, "rewritten_len") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let rule_id = match h.jr_req_str(sv, "rule_id") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                ops.v_push(
                    &mut rewritten_sites,
                    CoreRewriteSite {
                        offset,
                        original_len,
                        rewritten_len,
                        rule_id,
                    },
                );
                i = i + 1usize;
            }
            Some(CoreRewriteWitness {
                pass_name,
                rewritten_sites,
            })
        }
    };
    let dependency = match h.jr_opt_val(root, "dependency") {
        None => None,
        Some(dv) => {
            if let Err(e) = h.jr_check_keys(dv, &["callees"]) {
                return Err(e);
            }
            let ca = match h.jr_req_arr(dv, "callees") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let mut callees = ops.v_with_cap(ca.len());
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ca@.len(), decreases ca@.len() - i))]
            while i < ca.len() {
                let cv = &ca[i];
                if let Err(e) =
                    h.jr_check_keys(cv, &["symbol", "artifact_blake3_hex", "call_offset"])
                {
                    return Err(e);
                }
                let symbol = match h.jr_req_str(cv, "symbol") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let artifact_blake3_hex = match h.jr_req_str(cv, "artifact_blake3_hex") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let call_offset = match h.jr_req_u64(cv, "call_offset") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                ops.v_push(
                    &mut callees,
                    CoreCalleeDependencyEntry {
                        symbol,
                        artifact_blake3_hex,
                        call_offset,
                    },
                );
                i = i + 1usize;
            }
            Some(CoreDependencyWitness { callees })
        }
    };
    let layout = match h.jr_opt_val(root, "layout") {
        None => None,
        Some(lv) => {
            if let Err(e) = h.jr_check_keys(lv, &["text_bytes", "epilogue_offset", "fragments"]) {
                return Err(e);
            }
            let text_bytes = match h.jr_req_u64(lv, "text_bytes") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let epilogue_offset = match h.jr_req_u64(lv, "epilogue_offset") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let fa = match h.jr_req_arr(lv, "fragments") {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let mut fragments = ops.v_with_cap(fa.len());
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= fa@.len(), decreases fa@.len() - i))]
            while i < fa.len() {
                let fv = &fa[i];
                if let Err(e) = h.jr_check_keys(fv, &["offset", "len", "jump_targets"]) {
                    return Err(e);
                }
                let offset = match h.jr_req_u64(fv, "offset") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let len = match h.jr_req_u64(fv, "len") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let ja = match h.jr_req_arr(fv, "jump_targets") {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let mut jump_targets = ops.v_with_cap(ja.len());
                let mut k: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= ja@.len(), decreases ja@.len() - k))]
                while k < ja.len() {
                    match h.jr_as_u64(&ja[k]) {
                        Ok(x) => ops.v_push(&mut jump_targets, x),
                        Err(e) => return Err(e),
                    }
                    k = k + 1usize;
                }
                ops.v_push(
                    &mut fragments,
                    CoreFragmentLayoutEntry {
                        offset,
                        len,
                        jump_targets,
                    },
                );
                i = i + 1usize;
            }
            Some(CoreLayoutWitness {
                text_bytes,
                epilogue_offset,
                fragments,
            })
        }
    };
    Ok((schema, allocation, rewrite, dependency, layout))
}

// ============================================================================
// Section 11: Lifted Option B DAG, Merkle, ByteEval, AST & Audit Engines
// ============================================================================

/// Pure `#![no_std]` lifted `ExportNameArena` storage backing `option_b_dag::ExportNameArena`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct CoreExportNameArena<S, VE, VB, MK, V3, MS> {
    pub entries: VE,
    pub str_buf: VB,
    pub intern: MK,
    pub dense: V3,
    pub sparse: MS,
    pub _marker: core::marker::PhantomData<S>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, VE: Clone, VB: Clone, MK: Clone, V3: Clone, MS: Clone> Clone
    for CoreExportNameArena<S, VE, VB, MK, V3, MS>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn clone(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            str_buf: self.str_buf.clone(),
            intern: self.intern.clone(),
            dense: self.dense.clone(),
            sparse: self.sparse.clone(),
            _marker: core::marker::PhantomData,
        }
    }
}

impl<S, VE, VB, MK, V3, MS> CoreExportNameArena<S, VE, VB, MK, V3, MS> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_root<O>(ops: &O) -> Self
    where
        O: CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreMapOps<MS, u64, u32>,
    {
        let mut entries = ops.v_new();
        ops.v_push(
            &mut entries,
            crate::tcb_parsers::optb_dag_env_core::dag_root_nm(),
        );
        let mut dense = ops.v_new();
        ops.v_push(&mut dense, 0u32);
        Self {
            entries,
            str_buf: ops.v_new(),
            intern: ops.m_new(),
            dense,
            sparse: ops.m_new(),
            _marker: core::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn get_by_export_id<O>(&self, ops: &O, id: u64) -> Option<u32>
    where
        O: CoreVecOps<V3, u32> + CoreMapOps<MS, u64, u32>,
    {
        let ds = ops.v_slice(&self.dense);
        match crate::tcb_parsers::optb_dag_env_core::dag_dense_idx(id, ds.len()) {
            Some(i) => {
                if i < ds.len() {
                    Some(ds[i])
                } else {
                    None
                }
            }
            None => match ops.m_get(&self.sparse, &id) {
                Some(v) => Some(*v),
                None => None,
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lookup_dotted<O>(&self, ops: &O, d: &str) -> Option<u32>
    where
        O: CoreStrOps<S> + CoreMapOps<MK, (u32, Option<S>, u64), u32>,
    {
        let bs = d.as_bytes();
        if bs.is_empty() {
            return Some(0u32);
        }
        let mut cur: u32 = 0u32;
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
            let seg = match ops.s_from_utf8(&bs[pos..end]) {
                Some(s) => s,
                None => return None,
            };
            cur = match ops.m_get(&self.intern, &(cur, Some(seg), 0u64)) {
                Some(nxt) => *nxt,
                None => return None,
            };
            if end < bs.len() {
                pos = end + 1usize;
            } else {
                done = true;
            }
        }
        Some(cur)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn matches_dotted_str<O>(&self, ops: &O, c: u32, e: &str) -> bool
    where
        O: CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry> + CoreVecOps<VB, u8>,
    {
        crate::tcb_parsers::optb_dag_env_core::dag_match_dot(
            ops.v_slice(&self.entries),
            ops.v_slice(&self.str_buf),
            c,
            e.as_bytes(),
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn in_protected_namespace<O>(&self, ops: &O, c: u32, pre: &str) -> bool
    where
        O: CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry> + CoreVecOps<VB, u8>,
    {
        crate::tcb_parsers::optb_dag_env_core::dag_prot_ns(
            ops.v_slice(&self.entries),
            ops.v_slice(&self.str_buf),
            c,
            pre.as_bytes(),
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cmp_names_i8<O>(&self, ops: &O, x: u32, y: u32) -> i8
    where
        O: CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry> + CoreVecOps<VB, u8>,
    {
        crate::tcb_parsers::optb_dag_env_core::dag_cmp_nm(
            ops.v_slice(&self.entries),
            ops.v_slice(&self.str_buf),
            x,
            y,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn wire_vec<O>(&self, ops: &O, c: u32) -> VB
    where
        O: CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry> + CoreVecOps<VB, u8>,
    {
        let es = ops.v_slice(&self.entries);
        let sb = ops.v_slice(&self.str_buf);
        let n = crate::tcb_parsers::optb_dag_env_core::dag_wire_len(es, sb, c);
        let mut buf = ops.v_with_cap(n);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, decreases n - i))]
        while i < n {
            ops.v_push(&mut buf, 0u8);
            i = i + 1usize;
        }
        let k = crate::tcb_parsers::optb_dag_env_core::dag_wire_into(
            es,
            sb,
            c,
            ops.v_mut_slice(&mut buf),
        );
        ops.v_truncate(&mut buf, k);
        buf
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn display_str<O>(&self, ops: &O, c: u32) -> S
    where
        O: CoreStrOps<S>
            + CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry>
            + CoreVecOps<VB, u8>,
    {
        let es = ops.v_slice(&self.entries);
        let sb = ops.v_slice(&self.str_buf);
        let n = crate::tcb_parsers::optb_dag_env_core::dag_fmt_len(es, sb, c);
        let mut buf = ops.v_with_cap(n);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, decreases n - i))]
        while i < n {
            ops.v_push(&mut buf, 0u8);
            i = i + 1usize;
        }
        let k = crate::tcb_parsers::optb_dag_env_core::dag_fmt_into(
            es,
            sb,
            c,
            ops.v_mut_slice(&mut buf),
        );
        ops.v_truncate(&mut buf, k);
        match ops.s_from_utf8(ops.v_slice(&buf)) {
            Some(s) => s,
            None => ops.s_new(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ingest<O>(
        &mut self,
        ops: &O,
        id: u64,
        pre: u64,
        ts: Option<S>,
        val: u64,
    ) -> Result<(), OptionBDagCoreError>
    where
        O: CoreStrOps<S>
            + CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry>
            + CoreVecOps<VB, u8>
            + CoreMapOps<MK, (u32, Option<S>, u64), u32>
            + CoreVecOps<V3, u32>
            + CoreMapOps<MS, u64, u32>,
    {
        let pre_id = self.get_by_export_id(ops, pre);
        let exists = self.get_by_export_id(ops, id).is_some();
        let (has_s, sbytes): (bool, &[u8]) = match &ts {
            Some(s) => (true, ops.s_as_str(s).as_bytes()),
            None => (false, &[]),
        };
        let (act, par, nid) = match crate::tcb_parsers::optb_dag_env_core::dag_name_plan(
            id,
            pre,
            pre_id,
            has_s,
            sbytes,
            ops.v_len(&self.dense),
            ops.m_len(&self.sparse) > 0usize,
            exists,
            ops.v_len(&self.entries),
        ) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let key = (par, ts, val);
        let c = match ops.m_get(&self.intern, &key) {
            Some(ex) => *ex,
            None => {
                let (off, len, is_s) = match &key.1 {
                    Some(s) => {
                        let o = ops.v_len(&self.str_buf);
                        let bs = ops.s_as_str(s).as_bytes();
                        let mut i: usize = 0usize;
                        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= bs@.len(), decreases bs@.len() - i))]
                        while i < bs.len() {
                            ops.v_push(&mut self.str_buf, bs[i]);
                            i = i + 1usize;
                        }
                        (o, bs.len(), true)
                    }
                    None => (0usize, 0usize, false),
                };
                ops.v_push(
                    &mut self.entries,
                    crate::tcb_parsers::optb_dag_env_core::dag_name_entry(par, is_s, off, len, val),
                );
                let _ = ops.m_insert_fresh(&mut self.intern, key, nid);
                nid
            }
        };
        if matches!(
            act,
            crate::tcb_parsers::optb_dag_env_core::DagNameInsertAction::PushDense
        ) {
            ops.v_push(&mut self.dense, c);
        } else {
            let _ = ops.m_insert_fresh(&mut self.sparse, id, c);
        }
        Ok(())
    }
}

/// Single-line alias for borrowed declaration metadata returned by [`CoreDagEnvHost::env_dc_meta`].
pub type CoreDeclMeta<'a> = (
    ExportDeclKind,
    u64,
    Option<u64>,
    &'a [u32],
    DagDetailRef<'a>,
);

/// Unified pure `#![no_std]` environment view backing all DAG Merkle, `tdig_env`, `BE`, `cdeps`,
/// `vast`, and CIC topology algorithms (implemented once via blanket adapter for `option_b_dag::EV`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDagEnvHost<H: CoreDagHasher, S> {
    fn env_lv(&self, id: u64) -> Option<ExportLevel>;
    fn env_ex_ref(&self, id: u64) -> Option<DagExprRef<'_>>;
    fn env_dc_meta(&self, nm: u32) -> Option<CoreDeclMeta<'_>>;
    fn env_dc_rec_rule_len(&self, nm: u32) -> Option<usize>;
    fn env_dc_rec_rule_at(&self, nm: u32, idx: usize) -> Option<DagRecRuleCore>;
    fn env_sb(&self, nm: u32) -> Option<&[u32]>;
    fn env_nm(&self, nm: u32, expected: &str) -> bool;
    fn env_lk(&self, dotted: &str) -> Option<u32>;
    fn env_dp(&self, nm: u32) -> S;
    fn env_hn(&self, nm: u32, h: &mut H);
    fn env_cn_i8(&self, a: u32, b: u32) -> i8;
    fn env_ed(&self, id: u64) -> Option<[u8; 32]>;
    fn env_ln(&self, id: u64, expected: u64) -> bool;
}

/// Verified `#![no_std]` `MData` wrapper-stripping loop lifted from `option_b_dag::smdata`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_smdata_core<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(env: &E, mut id: u64) -> u64 {
    let mut hop: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hop <= MAX_OPTB_MDATA_HOPS,
        decreases MAX_OPTB_MDATA_HOPS - hop,
    ))]
    while hop < MAX_OPTB_MDATA_HOPS {
        match env.env_ex_ref(id) {
            Some(DagExprRef::MData(inner)) => {
                id = inner;
            }
            _ => break,
        }
        hop = hop + 1usize;
    }
    id
}

/// Verified `#![no_std]` iterative expression constant-dependency collector lifted from `option_b_dag::cdeps`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_cdeps_core<H, S, E, O, V6, S6, S3>(
    ops: &O,
    env: &E,
    root: u64,
    lit_t: bool,
    deps: &mut S3,
    max_iters: usize,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<V6, u64> + CoreSetOps<S6, u64> + CoreSetOps<S3, u32>,
{
    let mut st = ops.v_new();
    ops.v_push(&mut st, root);
    let mut vis = ops.t_new();
    let mut fuel = max_iters;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        let raw = match ops.v_pop(&mut st) {
            Some(v) => v,
            None => return Ok(()),
        };
        fuel = fuel - 1usize;
        let id = dag_smdata_core(env, raw);
        if !ops.t_insert(&mut vis, id) {
            continue;
        }
        let er = match env.env_ex_ref(id) {
            Some(x) => x,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        };
        let (dn, ln, ks, n) = crate::tcb_parsers::optb_dag_env_core::dag_expr_cdeps_step(er, lit_t);
        if let Some(c) = dn {
            let _ = ops.t_insert(deps, c);
        }
        if let Some(ls) = ln {
            if let Some(c) = env.env_lk(ls) {
                let _ = ops.t_insert(deps, c);
            }
        }
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n && n <= 3usize, decreases n - i))]
        while i < n && i < 3usize {
            ops.v_push(&mut st, ks[i]);
            i = i + 1usize;
        }
    }
    Err(OptionBDagCoreError::DepthExceeded)
}

/// Verified `#![no_std]` level Merkle hash lifted from `option_b_dag::lvl_merkle`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases (crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize) - depth))]
pub fn dag_lvl_merkle_core_ops<H, S, E, O, DM>(
    ops: &O,
    env: &E,
    id: u64,
    lm: &mut DM,
    depth: usize,
) -> Result<[u8; 32], OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>,
{
    if depth > crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let nd = match check_export_expr_depth(depth) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let Some(x) = ops.m_get(lm, &id) {
        return Ok(*x);
    }
    let lv = match env.env_lv(id) {
        Some(l) => l,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    let x = match lv {
        ExportLevel::Param(nm) => {
            let mut h =
                H::h_raw(&crate::tcb_parsers::option_b_dag_core::optb_encode_level_param_prefix());
            env.env_hn(nm, &mut h);
            h.h_fin()
        }
        ExportLevel::Zero => {
            match crate::tcb_parsers::optb_dag_env_core::dag_hash_level_el(
                lv, &[0u8; 32], &[0u8; 32],
            ) {
                Some(d) => d,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            }
        }
        ExportLevel::Succ(a) => {
            let d0 = match dag_lvl_merkle_core_ops(ops, env, a, lm, nd) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            match crate::tcb_parsers::optb_dag_env_core::dag_hash_level_el(lv, &d0, &[0u8; 32]) {
                Some(d) => d,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            }
        }
        ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => {
            let d0 = match dag_lvl_merkle_core_ops(ops, env, a, lm, nd) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            let d1 = match dag_lvl_merkle_core_ops(ops, env, b, lm, nd) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            match crate::tcb_parsers::optb_dag_env_core::dag_hash_level_el(lv, &d0, &d1) {
                Some(d) => d,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            }
        }
    };
    ops.m_insert(lm, id, x);
    Ok(x)
}

/// Verified `#![no_std]` expression Merkle hash lifted from `option_b_dag::expr_merkle` & `hash_expr`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases (crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize) - depth))]
pub fn dag_expr_merkle_core_ops<H, S, E, O, DM>(
    ops: &O,
    env: &E,
    id: u64,
    lm: &mut DM,
    em: &mut DM,
    depth: usize,
) -> Result<[u8; 32], OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>,
{
    if depth > crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let nd = match check_export_expr_depth(depth) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let Some(d) = env.env_ed(id) {
        return Ok(d);
    }
    if let Some(d) = ops.m_get(em, &id) {
        return Ok(*d);
    }
    let er = match env.env_ex_ref(id) {
        Some(x) => x,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    let d0 = match er {
        DagExprRef::Sort(l) => match dag_lvl_merkle_core_ops(ops, env, l, lm, 0usize) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        DagExprRef::Bin(_, a, _) | DagExprRef::Let(a, _, _) | DagExprRef::MData(a) => {
            match dag_expr_merkle_core_ops(ops, env, a, lm, em, nd) {
                Ok(d) => d,
                Err(e) => return Err(e),
            }
        }
        _ => [0u8; 32],
    };
    let d1 = match er {
        DagExprRef::Bin(_, _, b) | DagExprRef::Let(_, b, _) => {
            match dag_expr_merkle_core_ops(ops, env, b, lm, em, nd) {
                Ok(d) => d,
                Err(e) => return Err(e),
            }
        }
        _ => [0u8; 32],
    };
    let d2 = match er {
        DagExprRef::Let(_, _, c) => match dag_expr_merkle_core_ops(ops, env, c, lm, em, nd) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        _ => [0u8; 32],
    };
    let x = match crate::tcb_parsers::optb_dag_env_core::dag_expr_hash_core(er, &d0, &d1, &d2) {
        Some(d) => d,
        None => match er {
            DagExprRef::Const(n, us) => {
                let (tb, tn) =
                    crate::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag(false);
                let mut h = H::h_raw(&tb[0..tn]);
                env.env_hn(n, &mut h);
                h.h_u64(us.len() as u64);
                let mut i: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= us@.len(), decreases us@.len() - i))]
                while i < us.len() {
                    let ld = match dag_lvl_merkle_core_ops(ops, env, us[i], lm, 0usize) {
                        Ok(d) => d,
                        Err(e) => return Err(e),
                    };
                    h.h_bytes(&ld);
                    i = i + 1usize;
                }
                h.h_fin()
            }
            DagExprRef::Proj(tn_id, idx, s) => {
                let (tb, tn) =
                    crate::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag(true);
                let mut h = H::h_raw(&tb[0..tn]);
                env.env_hn(tn_id, &mut h);
                h.h_u64(idx);
                let sd = match dag_expr_merkle_core_ops(ops, env, s, lm, em, nd) {
                    Ok(d) => d,
                    Err(e) => return Err(e),
                };
                h.h_bytes(&sd);
                h.h_fin()
            }
            _ => return Err(OptionBDagCoreError::ParseInvalid),
        },
    };
    ops.m_insert(em, id, x);
    Ok(x)
}

/// Lookup trait for raw expression hashing during NDJSON ingestion (`ingest_ndjson_line`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreIngestHashHost<H: CoreDagHasher> {
    fn ih_lvl(&self, q: u64) -> Option<[u8; 32]>;
    fn ih_expr(&self, q: u64) -> Option<[u8; 32]>;
    fn ih_hn(&self, n: u32, h: &mut H);
}

/// Verified `#![no_std]` raw expression Merkle hash during NDJSON ingestion.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_hash_expr_ingest_ops<H: CoreDagHasher, Ih: CoreIngestHashHost<H>>(
    ih: &Ih,
    id: u64,
    er: DagExprRef<'_>,
) -> Result<[u8; 32], OptionBDagCoreError> {
    use crate::tcb_parsers::optb_dag_env_core::{dag_expr_hash_core, dag_ref_dig};
    let d0 = match er {
        DagExprRef::Sort(l) => match dag_ref_dig(0u64, l, ih.ih_lvl(l)) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        DagExprRef::Bin(_, a, _) | DagExprRef::Let(a, _, _) | DagExprRef::MData(a) => {
            match dag_ref_dig(id, a, ih.ih_expr(a)) {
                Ok(d) => d,
                Err(e) => return Err(e),
            }
        }
        _ => [0u8; 32],
    };
    let d1 = match er {
        DagExprRef::Bin(_, _, b) | DagExprRef::Let(_, b, _) => {
            match dag_ref_dig(id, b, ih.ih_expr(b)) {
                Ok(d) => d,
                Err(e) => return Err(e),
            }
        }
        _ => [0u8; 32],
    };
    let d2 = match er {
        DagExprRef::Let(_, _, c) => match dag_ref_dig(id, c, ih.ih_expr(c)) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        _ => [0u8; 32],
    };
    if let Some(d) = dag_expr_hash_core(er, &d0, &d1, &d2) {
        return Ok(d);
    }
    match er {
        DagExprRef::Const(n, us) => {
            let (tb, tn) =
                crate::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag(false);
            let mut h = H::h_raw(&tb[0..tn]);
            ih.ih_hn(n, &mut h);
            h.h_u64(us.len() as u64);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= us@.len(), decreases us@.len() - i))]
            while i < us.len() {
                let ld = match dag_ref_dig(0u64, us[i], ih.ih_lvl(us[i])) {
                    Ok(d) => d,
                    Err(e) => return Err(e),
                };
                h.h_bytes(&ld);
                i = i + 1usize;
            }
            Ok(h.h_fin())
        }
        DagExprRef::Proj(tn_id, idx, sv) => {
            let (tb, tn) = crate::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag(true);
            let mut h = H::h_raw(&tb[0..tn]);
            ih.ih_hn(tn_id, &mut h);
            h.h_u64(idx);
            let sd = match dag_ref_dig(id, sv, ih.ih_expr(sv)) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            h.h_bytes(&sd);
            Ok(h.h_fin())
        }
        _ => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Verified `#![no_std]` declaration-hasher name-list feed lifted from `DH::names`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_names_core_ops<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    h: &mut H,
    ids: &[u32],
) {
    h.h_u64(ids.len() as u64);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ids@.len(), decreases ids@.len() - i))]
    while i < ids.len() {
        env.env_hn(ids[i], h);
        i = i + 1usize;
    }
}

/// Verified `#![no_std]` declaration-hasher expression feed lifted from `DH::expr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_expr_core_ops<H, S, E, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    h: &mut H,
    lm: &mut DM,
    em: &mut DM,
    id: u64,
    deps: Option<&mut S3>,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    let d = match dag_expr_merkle_core_ops(ops, env, id, lm, em, 0usize) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    h.h_bytes(&d);
    if let Some(ds) = deps {
        if let Err(e) =
            dag_cdeps_core::<H, S, E, O, V6, S6, S3>(ops, env, id, false, ds, 10_000_000usize)
        {
            return Err(e);
        }
    }
    Ok(())
}

/// Verified `#![no_std]` declaration-hasher optional-expression feed lifted from `DH::opt_expr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_opt_expr_core_ops<H, S, E, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    h: &mut H,
    lm: &mut DM,
    em: &mut DM,
    v: Option<u64>,
    deps: Option<&mut S3>,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    h.h_bool(v.is_some());
    if let Some(id) = v {
        return dag_dh_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(ops, env, h, lm, em, id, deps);
    }
    Ok(())
}

/// Verified `#![no_std]` declaration-detail hash feed lifted from `DH::detail`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_detail_core_ops<H, S, E, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    h: &mut H,
    lm: &mut DM,
    em: &mut DM,
    decl_id: u32,
    dr: DagDetailRef<'_>,
    mode: crate::tcb_parsers::option_b_dag_core::DeclHashMode,
    mut deps: Option<&mut S3>,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    let db = crate::tcb_parsers::optb_dag_env_core::dag_det_bytes(dr, mode);
    h.h_bytes(&db.head[0..db.head_len]);
    if matches!(dr.kind, ExportDeclKind::Ctor) {
        env.env_hn(dr.induct, h);
    }
    if db.names_first {
        if matches!(dr.kind, ExportDeclKind::Ind) {
            dag_dh_names_core_ops(env, h, dr.all);
            dag_dh_names_core_ops(env, h, dr.ctors);
        } else if matches!(dr.kind, ExportDeclKind::Rec) {
            dag_dh_names_core_ops(env, h, dr.all);
        }
    }
    h.h_bytes(&db.tail[0..db.tail_len]);
    if !db.names_first {
        if matches!(dr.kind, ExportDeclKind::Ind) {
            dag_dh_names_core_ops(env, h, dr.all);
            dag_dh_names_core_ops(env, h, dr.ctors);
        } else if matches!(dr.kind, ExportDeclKind::Rec) {
            dag_dh_names_core_ops(env, h, dr.all);
        }
    }
    if let Some(rlen) = env.env_dc_rec_rule_len(decl_id) {
        h.h_u64(rlen as u64);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rlen, decreases rlen - i))]
        while i < rlen {
            if let Some(r) = env.env_dc_rec_rule_at(decl_id, i) {
                env.env_hn(r.ctor, h);
                h.h_u64(r.nfields);
                let dp_ref = match &mut deps {
                    Some(d) => Some(&mut **d),
                    None => None,
                };
                if let Err(e) = dag_dh_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(
                    ops, env, h, lm, em, r.rhs, dp_ref,
                ) {
                    return Err(e);
                }
            }
            i = i + 1usize;
        }
    }
    Ok(())
}

/// Verified `#![no_std]` declaration head-and-detail hash feed lifted from `DH::head_det`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_head_det_core_ops<H, S, E, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    h: &mut H,
    lm: &mut DM,
    em: &mut DM,
    id: u32,
    det: bool,
    mut deps: Option<&mut S3>,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    let (kind, ty_expr, _, lps, dr) = match env.env_dc_meta(id) {
        Some(m) => m,
        None => return Err(OptionBDagCoreError::BaseDigestMismatch),
    };
    h.h_cstr(kind.as_str());
    env.env_hn(id, h);
    dag_dh_names_core_ops(env, h, lps);
    let dp_ref = match &mut deps {
        Some(d) => Some(&mut **d),
        None => None,
    };
    if let Err(e) =
        dag_dh_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(ops, env, h, lm, em, ty_expr, dp_ref)
    {
        return Err(e);
    }
    if det {
        return dag_dh_detail_core_ops::<H, S, E, O, DM, V6, S6, S3>(
            ops,
            env,
            h,
            lm,
            em,
            id,
            dr,
            crate::tcb_parsers::option_b_dag_core::DeclHashMode::OptB,
            deps,
        );
    }
    Ok(())
}

/// Verified `#![no_std]` declaration header hash feed lifted from `DH::header`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_header_core_ops<H, S, E, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    h: &mut H,
    lm: &mut DM,
    em: &mut DM,
    dom: &str,
    id: u32,
    mut deps: Option<&mut S3>,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    let (_, _, val_expr, _, _) = match env.env_dc_meta(id) {
        Some(m) => m,
        None => return Err(OptionBDagCoreError::BaseDigestMismatch),
    };
    h.h_cstr(dom);
    let dp_ref = match &mut deps {
        Some(d) => Some(&mut **d),
        None => None,
    };
    if let Err(e) = dag_dh_head_det_core_ops::<H, S, E, O, DM, V6, S6, S3>(
        ops, env, h, lm, em, id, false, dp_ref,
    ) {
        return Err(e);
    }
    dag_dh_opt_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(ops, env, h, lm, em, val_expr, deps)
}

/// Deterministic in-place insertion sort of `u32` names using `env.env_cn_i8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_sort_names_by_env<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    xs: &mut [u32],
) {
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == xs@.len() && i <= n, decreases n - i))]
    while i < n {
        let key = xs[i];
        let mut j = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == xs@.len() && j <= i && i < n, decreases j))]
        while j > 0usize && env.env_cn_i8(xs[j - 1usize], key) > 0i8 {
            xs[j] = xs[j - 1usize];
            j = j - 1usize;
        }
        xs[j] = key;
        i = i + 1usize;
    }
}

/// Single-line alias for `dag_tdig_env_core_ops` result.
pub type DagTdigOut = ([u8; 32], bool);

/// Verified `#![no_std]` transitive declaration digest engine lifted from `option_b_dag::tdig_env`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases (crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize) - depth))]
pub fn dag_tdig_env_core_ops<H, S, E, O, DM, MD, V3, V6, S6, S3>(
    ops: &O,
    env: &E,
    nm: u32,
    visiting: &mut S3,
    decl_memo: &mut MD,
    authorized: &mut S3,
    lm: &mut DM,
    em: &mut DM,
    depth: usize,
    det: bool,
) -> Result<DagTdigOut, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreMapOps<MD, u32, [u8; 32]>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    if depth > crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let cached = match ops.m_get(decl_memo, &nm) {
        Some(c) => Some(*c),
        None => None,
    };
    let nd = match crate::tcb_parsers::optb_dag_env_core::dag_tdig_enter(
        depth,
        ops.t_contains(visiting, &nm),
        cached,
    ) {
        Ok(crate::tcb_parsers::optb_dag_env_core::DagTdigEnter::Cycle) => {
            let mut cyc = H::h_dom("noble-pcc-optb-cycle/v1");
            env.env_hn(nm, &mut cyc);
            return Ok((cyc.h_fin(), true));
        }
        Ok(crate::tcb_parsers::optb_dag_env_core::DagTdigEnter::Cached(c)) => {
            let _ = ops.t_insert(authorized, nm);
            return Ok((c, false));
        }
        Ok(crate::tcb_parsers::optb_dag_env_core::DagTdigEnter::Visit(n)) => {
            if n <= depth
                || n > crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize
            {
                return Err(OptionBDagCoreError::DepthExceeded);
            }
            n
        }
        Err(e) => return Err(e),
    };
    let (_, _, _, _, dr) = match env.env_dc_meta(nm) {
        Some(m) => m,
        None => return Err(OptionBDagCoreError::BaseDigestMismatch),
    };
    let _ = ops.t_insert(visiting, nm);
    let _ = ops.t_insert(authorized, nm);
    let mut deps = ops.t_new();
    let mut h = H::h_raw(&[]);
    if let Err(e) = dag_dh_header_core_ops::<H, S, E, O, DM, V6, S6, S3>(
        ops,
        env,
        &mut h,
        lm,
        em,
        "noble-pcc-optb-base-decl/v1",
        nm,
        Some(&mut deps),
    ) {
        return Err(e);
    }
    if det {
        if let Err(e) = dag_dh_detail_core_ops::<H, S, E, O, DM, V6, S6, S3>(
            ops,
            env,
            &mut h,
            lm,
            em,
            nm,
            dr,
            crate::tcb_parsers::option_b_dag_core::DeclHashMode::OptB,
            Some(&mut deps),
        ) {
            return Err(e);
        }
    }
    if let Some(sibs) = env.env_sb(nm) {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sibs@.len(), decreases sibs@.len() - i))]
        while i < sibs.len() {
            let sib = sibs[i];
            let _ = ops.t_insert(authorized, sib);
            if sib != nm && env.env_dc_meta(sib).is_some() {
                h.h_bytes(&crate::tcb_parsers::optb_dag_env_core::OPTB_IND_SIB_PREFIX);
                if let Err(e) = dag_dh_head_det_core_ops::<H, S, E, O, DM, V6, S6, S3>(
                    ops,
                    env,
                    &mut h,
                    lm,
                    em,
                    sib,
                    det,
                    Some(&mut deps),
                ) {
                    return Err(e);
                }
            }
            i = i + 1usize;
        }
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= sibs@.len(), decreases sibs@.len() - j))]
        while j < sibs.len() {
            let _ = ops.t_remove(&mut deps, &sibs[j]);
            j = j + 1usize;
        }
    }
    if det {
        let _ = ops.t_remove(&mut deps, &nm);
    }
    let mut ord = ops.v_new();
    ops.t_collect_u32(&deps, &mut ord);
    dag_sort_names_by_env(env, ops.v_mut_slice(&mut ord));
    let mut cyc = false;
    let ord_sl = ops.v_slice(&ord);
    let ord_len = ord_sl.len();
    h.h_u64(ord_len as u64);
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= ord_sl@.len() && ord_len == ord_sl@.len(),
            depth <= crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH,
            nd > depth && nd <= crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize,
        decreases ord_sl@.len() - k,
    ))]
    while k < ord_sl.len() {
        let dep = ord_sl[k];
        let has_dc = env.env_dc_meta(dep).is_some();
        let d_opt = if has_dc {
            match dag_tdig_env_core_ops::<H, S, E, O, DM, MD, V3, V6, S6, S3>(
                ops, env, dep, visiting, decl_memo, authorized, lm, em, nd, det,
            ) {
                Ok(v) => Some(v),
                Err(e) => return Err(e),
            }
        } else {
            None
        };
        h.h_bytes(&crate::tcb_parsers::option_b_dag_core::optb_tdig_dep_tag(
            d_opt.is_some(),
        ));
        env.env_hn(dep, &mut h);
        if let Some((dd, dc)) = d_opt {
            cyc = cyc || dc;
            h.h_bytes(&dd);
        }
        k = k + 1usize;
    }
    let _ = ops.t_remove(visiting, &nm);
    let dig = h.h_fin();
    if crate::tcb_parsers::optb_dag_env_core::dag_tdig_memo(cyc) {
        ops.m_insert(decl_memo, nm, dig);
    }
    Ok((dig, cyc))
}

/// Authorization callback trait for [`dag_be_run_core_ops`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBeAuthHost {
    fn be_auth_const(&self, nm: u32, display: &str) -> Result<(), OptionBDagCoreError>;
}

/// Verified `#![no_std]` ByteList evaluator loop lifted from `option_b_dag::BE::run`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_be_run_core_ops<H, S, E, A, O, VT, VL, VB>(
    ops: &O,
    env: &E,
    auth: &A,
    allow_unfold: bool,
    first: crate::tcb_parsers::option_b_dag_core::BeTask,
    cap: usize,
    max_steps: usize,
) -> Result<VB, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    A: CoreBeAuthHost,
    O: CoreStrOps<S>
        + CoreVecOps<VT, crate::tcb_parsers::option_b_dag_core::BeTask>
        + CoreVecOps<VL, crate::tcb_parsers::option_b_dag_core::BeLetNode>
        + CoreVecOps<VB, u8>,
{
    use crate::tcb_parsers::optb_dag_env_core::{dag_be_caps, dag_be_unfold, dag_expr_be_view};
    use crate::tcb_parsers::option_b_dag_core::{
        BeEvalMachine, BeStepAction, OPTB_BE_LET_EMPTY, OPTB_BE_TASK_EMPTY,
    };
    let mut ts = ops.v_with_cap(cap);
    let mut ci: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= cap, decreases cap - ci))]
    while ci < cap {
        ops.v_push(&mut ts, OPTB_BE_TASK_EMPTY);
        ci = ci + 1usize;
    }
    let mut tl: usize = 0usize;
    let mut ls = ops.v_new();
    let mut ll: usize = 0usize;
    let mut out = ops.v_new();
    let mut nv = None;
    let mut m = match BeEvalMachine::new_with_task(
        allow_unfold,
        first,
        ops.v_mut_slice(&mut ts),
        &mut tl,
    ) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let mut fuel = max_steps;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let tcap = ops.v_len(&ts);
        let lcap = ops.v_len(&ls);
        let (nt, nl) = dag_be_caps(tl, tcap, ll, lcap);
        let mut ti = tcap;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ti <= nt || nt < tcap, decreases nt - ti))]
        while ti < nt {
            ops.v_push(&mut ts, OPTB_BE_TASK_EMPTY);
            ti = ti + 1usize;
        }
        let mut li = lcap;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant li <= nl || nl < lcap, decreases nl - li))]
        while li < nl {
            ops.v_push(&mut ls, OPTB_BE_LET_EMPTY);
            li = li + 1usize;
        }
        let next_v = nv;
        nv = None;
        let tsl = ops.v_mut_slice(&mut ts);
        let lsl = ops.v_mut_slice(&mut ls);
        if tl > tsl.len() || ll > lsl.len() {
            return Err(OptionBDagCoreError::DepthExceeded);
        }
        let act = match m.step(next_v, tsl, &mut tl, lsl, &mut ll) {
            Ok(a) => a,
            Err(e) => return Err(e),
        };
        match act {
            BeStepAction::Done => return Ok(out),
            BeStepAction::EmitByte(b) => ops.v_push(&mut out, b),
            BeStepAction::AuthConst(nm) => {
                let dp = env.env_dp(nm);
                if let Err(e) = auth.be_auth_const(nm, ops.s_as_str(&dp)) {
                    return Err(e);
                }
            }
            BeStepAction::FetchExpr(id) => {
                let er = env.env_ex_ref(id);
                let (cn, z0, uf) = match er {
                    Some(DagExprRef::Const(n, us)) => {
                        let z = if us.len() > 0usize {
                            matches!(env.env_lv(us[0]), Some(ExportLevel::Zero))
                        } else {
                            false
                        };
                        let u = match env.env_dc_meta(n) {
                            Some((k, _, ve, lps, _)) => dag_be_unfold(
                                allow_unfold,
                                matches!(k, ExportDeclKind::Def),
                                lps.len(),
                                ve,
                            ),
                            None => None,
                        };
                        (env.env_dp(n), z, u)
                    }
                    _ => (ops.s_new(), false, None),
                };
                nv = Some(dag_expr_be_view(er, ops.s_as_str(&cn).as_bytes(), z0, uf));
            }
        }
    }
    Err(OptionBDagCoreError::DepthExceeded)
}

/// Verified `#![no_std]` inductive-block membership check lifted from `option_b_dag::val_ind_blk`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_val_ind_blk_core<H, S, E, O, VD, V3>(
    ops: &O,
    env: &E,
    bt: &[u32],
    bm: &[u32],
) -> Result<(), crate::dag_scc_core::DagSccCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<VD, crate::dag_scc_core::IndBlockMemberDesc> + CoreVecOps<V3, u32>,
{
    let mut descs = ops.v_with_cap(bm.len());
    let mut pool = ops.v_new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= bm@.len(), decreases bm@.len() - i))]
    while i < bm.len() {
        let nm = bm[i];
        let (_, _, _, _, dr) = match env.env_dc_meta(nm) {
            Some(m) => m,
            None => return Err(crate::dag_scc_core::DagSccCoreError::EmptyBlockTypes),
        };
        let ok = if matches!(dr.kind, ExportDeclKind::Ctor) {
            match env.env_dc_meta(dr.induct) {
                Some((_, _, _, _, idr)) => {
                    matches!(idr.kind, ExportDeclKind::Ind)
                        && crate::tcb_parsers::option_b_dag_core::optb_u32_slice_contains(
                            idr.ctors, nm,
                        )
                }
                None => false,
            }
        } else {
            false
        };
        let off = ops.v_len(&pool);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dr.all@.len(), decreases dr.all@.len() - j))]
        while j < dr.all.len() {
            ops.v_push(&mut pool, dr.all[j]);
            j = j + 1usize;
        }
        ops.v_push(
            &mut descs,
            crate::tcb_parsers::optb_dag_env_core::dag_ind_mem(nm, dr, off, ok),
        );
        i = i + 1usize;
    }
    crate::dag_scc_core::validate_ind_block_membership(bt, ops.v_slice(&descs), ops.v_slice(&pool))
}

/// Borrowed `#![no_std]` view of an `OptionBNoStdLevelAst` node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum CoreLvlAstRef<'a, L> {
    Zero,
    Succ(&'a L),
    Max(&'a L, &'a L),
    IMax(&'a L, &'a L),
    Param(&'a str),
}

/// Borrowed `#![no_std]` view of an `OptionBNoStdExprAst` node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum CoreExprAstRef<'a, A, L> {
    BVar(u64),
    Sort(u64),
    Const(&'a str),
    ConstLevels(&'a str, &'a [L]),
    Bin(u8, &'a A, &'a A),
    Let(&'a A, &'a A, &'a A),
    Proj(&'a str, u64, &'a A),
    Lit(bool, &'a str),
}

/// Read-only AST projection trait backing `dag_lvl_match_core_ops`, `dag_vast_core`, and `dag_ast_visit_consts_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreAstView<A, L> {
    fn ast_lvl<'a>(&self, l: &'a L) -> CoreLvlAstRef<'a, L>;
    fn ast_expr<'a>(&self, a: &'a A) -> CoreExprAstRef<'a, A, L>;
}

/// Verified `#![no_std]` level AST structural matcher lifted from `option_b_dag::lvl_match`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases (crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize) - depth))]
pub fn dag_lvl_match_core_ops<H, S, E, A, L, V>(
    env: &E,
    av: &V,
    id: u64,
    exp: &L,
    depth: usize,
) -> bool
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    V: CoreAstView<A, L>,
{
    if depth > crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH {
        return false;
    }
    let nd = match check_export_expr_depth(depth) {
        Ok(n) => n,
        Err(_) => return false,
    };
    match (env.env_lv(id), av.ast_lvl(exp)) {
        (Some(ExportLevel::Zero), CoreLvlAstRef::Zero) => true,
        (Some(ExportLevel::Succ(a)), CoreLvlAstRef::Succ(e)) => {
            dag_lvl_match_core_ops(env, av, a, e, nd)
        }
        (Some(ExportLevel::Max(a1, a2)), CoreLvlAstRef::Max(e1, e2))
        | (Some(ExportLevel::IMax(a1, a2)), CoreLvlAstRef::IMax(e1, e2)) => {
            dag_lvl_match_core_ops(env, av, a1, e1, nd)
                && dag_lvl_match_core_ops(env, av, a2, e2, nd)
        }
        (Some(ExportLevel::Param(nm)), CoreLvlAstRef::Param(e)) => env.env_nm(nm, e),
        _ => false,
    }
}

/// Verified `#![no_std]` exact AST equality verifier lifted from `option_b_dag::vast`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases (crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH + 1usize) - depth))]
pub fn dag_vast_core<H, S, E, A, L, V>(env: &E, av: &V, id: u64, exp: &A, depth: usize) -> bool
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    V: CoreAstView<A, L>,
{
    if depth > crate::tcb_parsers::option_b_dag_core::MAX_NOSTD_EXPR_DEPTH {
        return false;
    }
    let nd = match check_export_expr_depth(depth) {
        Ok(n) => n,
        Err(_) => return false,
    };
    let act = match env.env_ex_ref(dag_smdata_core(env, id)) {
        Some(x) => x,
        None => return false,
    };
    match (act, av.ast_expr(exp)) {
        (DagExprRef::Bin(k1, a, b), CoreExprAstRef::Bin(k2, x, y)) => {
            k1 == k2 && dag_vast_core(env, av, a, x, nd) && dag_vast_core(env, av, b, y, nd)
        }
        (DagExprRef::Let(a, b, c), CoreExprAstRef::Let(ty, val, body)) => {
            dag_vast_core(env, av, a, ty, nd)
                && dag_vast_core(env, av, b, val, nd)
                && dag_vast_core(env, av, c, body, nd)
        }
        (DagExprRef::Proj(a, i, s), CoreExprAstRef::Proj(b, j, t)) => {
            env.env_nm(a, b) && i == j && dag_vast_core(env, av, s, t, nd)
        }
        (DagExprRef::BVar(a), CoreExprAstRef::BVar(e)) => a == e,
        (DagExprRef::Sort(l), CoreExprAstRef::Sort(e)) => env.env_ln(l, e),
        (DagExprRef::Lit(is_s1, a), CoreExprAstRef::Lit(is_s2, e)) => {
            is_s1 == is_s2 && core_bytes_eq(a, e.as_bytes())
        }
        (DagExprRef::Const(nm, _), CoreExprAstRef::Const(e)) => env.env_nm(nm, e),
        (DagExprRef::Const(nm, us), CoreExprAstRef::ConstLevels(en, eu)) => {
            if !env.env_nm(nm, en) || us.len() != eu.len() {
                return false;
            }
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= us@.len() && us@.len() == eu@.len(), decreases us@.len() - i))]
            while i < us.len() {
                if !dag_lvl_match_core_ops(env, av, us[i], &eu[i], 0usize) {
                    return false;
                }
                i = i + 1usize;
            }
            true
        }
        _ => false,
    }
}

/// Callback trait for [`dag_ast_visit_consts_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreAstConstVisitor<Err> {
    fn on_const(&mut self, name: &str, is_proj: bool) -> Result<bool, Err>;
    fn on_limit(&mut self) -> Err;
}

/// Verified `#![no_std]` iterative AST constant visitor lifted from `OptionBNoStdExprAst::visit_consts`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_ast_visit_consts_core<'a, A, L: 'a, V, O, VS, Cb, Err>(
    ops: &O,
    av: &V,
    root: &'a A,
    max_n: usize,
    cb: &mut Cb,
) -> Result<bool, Err>
where
    V: CoreAstView<A, L>,
    O: CoreVecOps<VS, &'a A>,
    Cb: CoreAstConstVisitor<Err>,
{
    let mut st = ops.v_new();
    ops.v_push(&mut st, root);
    let mut vis: usize = 0usize;
    let mut fuel = max_n.saturating_add(1usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0usize {
        let n = match ops.v_pop(&mut st) {
            Some(x) => x,
            None => return Ok(false),
        };
        fuel = fuel - 1usize;
        match crate::tcb_parsers::optb_dag_env_core::dag_ast_step(vis, max_n) {
            Ok(nx) => vis = nx,
            Err(_) => return Err(cb.on_limit()),
        }
        match av.ast_expr(n) {
            CoreExprAstRef::Bin(_, a, b) => {
                ops.v_push(&mut st, a);
                ops.v_push(&mut st, b);
            }
            CoreExprAstRef::Let(ty, val, body) => {
                ops.v_push(&mut st, ty);
                ops.v_push(&mut st, val);
                ops.v_push(&mut st, body);
            }
            CoreExprAstRef::Const(s) | CoreExprAstRef::ConstLevels(s, _) => {
                match cb.on_const(s, false) {
                    Ok(true) => return Ok(true),
                    Ok(false) => {}
                    Err(e) => return Err(e),
                }
            }
            CoreExprAstRef::Proj(s, _, e) => {
                match cb.on_const(s, true) {
                    Ok(true) => return Ok(true),
                    Ok(false) => {}
                    Err(e) => return Err(e),
                }
                ops.v_push(&mut st, e);
            }
            _ => {}
        }
    }
    Err(cb.on_limit())
}

// ============================================================================
// Section 12: Lifted CIC Env, Layered Arena & Topology Engines (`lean_kernel_nostd`)
// ============================================================================

/// Pure `#![no_std]` frozen level arena lifted from `lean_kernel_nostd::FLA`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreFrozenLevelArena<VL, ML> {
    pub nodes: VL,
    pub intern: ML,
}

/// Initialize layered level arena delta vectors (`LA::new`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_la_new_core<VL, ML, O>(ops: &O, has_base: bool) -> (VL, ML)
where
    O: CoreVecOps<VL, LevelNode> + CoreMapOps<ML, LevelNode, u32>,
{
    let mut nodes = ops.v_new();
    let mut intern = ops.m_new();
    if !has_base {
        let z = crate::lean_kernel_level_core::level_node_zero();
        ops.v_push(&mut nodes, z);
        let _ = ops.m_insert_fresh(&mut intern, z, 0u32);
    }
    (nodes, intern)
}

/// Allocate/intern a `LevelNode` in a layered level arena (`LA::alloc`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_la_alloc_core_ops<VL, ML, O>(
    ops: &O,
    base: Option<&CoreFrozenLevelArena<VL, ML>>,
    nodes: &mut VL,
    intern: &mut ML,
    max_nodes: usize,
    nd: LevelNode,
) -> Result<u32, CicExecCoreError>
where
    O: CoreVecOps<VL, LevelNode> + CoreMapOps<ML, LevelNode, u32>,
{
    if let Some(b) = base {
        if let Some(id) = ops.m_get(&b.intern, &nd) {
            return Ok(*id);
        }
    }
    if let Some(id) = ops.m_get(intern, &nd) {
        return Ok(*id);
    }
    let base_len = match base {
        Some(b) => ops.v_len(&b.nodes),
        None => 0usize,
    };
    let id = match check_arena_alloc_capacity(base_len, ops.v_len(nodes), max_nodes) {
        Ok(v) => v,
        Err(_) => return Err(CicExecCoreError::AllocExceeded),
    };
    ops.v_push(nodes, nd);
    let _ = ops.m_insert_fresh(intern, nd, id);
    Ok(id)
}

/// Pure `#![no_std]` frozen expression arena lifted from `lean_kernel_nostd::FEA`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreFrozenExprArena<VN, V3, VB> {
    pub nodes: VN,
    pub hc: V3,
    pub us: V3,
    pub bytes: VB,
}

/// Single-line alias for `cic_env_ea_new_core` return tuple.
pub type CoreEaBuffers<VN, V3, VB> = (VN, V3, V3, VB);

/// Initialize layered expression arena delta buffers (`EA::new`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ea_new_core<VN, V3, VB, O>(ops: &O, has_base: bool) -> CoreEaBuffers<VN, V3, VB>
where
    O: CoreVecOps<VN, CicExprNodeCore> + CoreVecOps<V3, u32> + CoreVecOps<VB, u8>,
{
    let init_cap = crate::tcb_parsers::cic_ev_wc_core::cic_ea_init_capacity(has_base);
    let hmin = crate::lean_kernel_arena_core::HASHCONS_MIN_TABLE_CAP;
    let hemp = crate::lean_kernel_arena_core::HASHCONS_EMPTY_SLOT;
    let mut hc = ops.v_with_cap(hmin);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= hmin, decreases hmin - i))]
    while i < hmin {
        ops.v_push(&mut hc, hemp);
        i = i + 1usize;
    }
    (ops.v_with_cap(init_cap), hc, ops.v_new(), ops.v_new())
}

/// Resolve a layered expression node safely (`EA::node`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ea_node_core(
    base: &[CicExprNodeCore],
    delta: &[CicExprNodeCore],
    id: u32,
) -> CicExprNodeCore {
    let idx = id as usize;
    if idx < base.len() {
        base[idx]
    } else if idx - base.len() < delta.len() {
        delta[idx - base.len()]
    } else {
        CicExprNodeCore::bvar(0u32)
    }
}

/// Allocate/hashcons a `CicExprNodeCore` in a layered expression arena (`EA::alloc`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ea_alloc_core_ops<VN, V3, VB, O>(
    ops: &O,
    base: Option<&CoreFrozenExprArena<VN, V3, VB>>,
    nodes: &mut VN,
    hc: &mut V3,
    us_buf: &mut V3,
    bytes: &mut VB,
    max_nodes: usize,
    nd: CicExprNodeCore,
    us: &[u32],
    lit: &[u8],
) -> Result<u32, CicExecCoreError>
where
    O: CoreVecOps<VN, CicExprNodeCore> + CoreVecOps<V3, u32> + CoreVecOps<VB, u8>,
{
    let (base_hc, base_nodes, base_us, base_bytes): (
        Option<&[u32]>,
        &[CicExprNodeCore],
        &[u32],
        &[u8],
    ) = match base {
        Some(b) => (
            Some(ops.v_slice(&b.hc)),
            ops.v_slice(&b.nodes),
            ops.v_slice(&b.us),
            ops.v_slice(&b.bytes),
        ),
        None => (None, &[], &[], &[]),
    };
    let plan = match cic_ea_plan_alloc(
        base_hc,
        base_nodes,
        base_us,
        base_bytes,
        ops.v_slice(hc),
        ops.v_slice(nodes),
        ops.v_slice(us_buf),
        ops.v_slice(bytes),
        max_nodes,
        nd,
        us,
        lit,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    match plan {
        CicEaAllocPlan::Hit(x) => Ok(x),
        CicEaAllocPlan::Insert {
            id,
            li,
            full,
            grow_cap,
            hash,
            copy_us,
            copy_lit,
        } => {
            if let Some(nc) = grow_cap {
                let hemp = crate::lean_kernel_arena_core::HASHCONS_EMPTY_SLOT;
                let mut nxt = ops.v_with_cap(nc);
                let mut i: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= nc, decreases nc - i))]
                while i < nc {
                    ops.v_push(&mut nxt, hemp);
                    i = i + 1usize;
                }
                if let Err(e) = cic_rehash_arena_table(
                    ops.v_mut_slice(&mut nxt),
                    ops.v_slice(nodes),
                    ops.v_slice(us_buf),
                    ops.v_slice(bytes),
                ) {
                    return Err(e);
                }
                *hc = nxt;
            }
            if let Err(e) = cic_ea_write_hashcons_slot(ops.v_mut_slice(hc), hash, li) {
                return Err(e);
            }
            if copy_us {
                let mut i: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= us@.len(), decreases us@.len() - i))]
                while i < us.len() {
                    ops.v_push(us_buf, us[i]);
                    i = i + 1usize;
                }
            } else if copy_lit {
                let mut i: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= lit@.len(), decreases lit@.len() - i))]
                while i < lit.len() {
                    ops.v_push(bytes, lit[i]);
                    i = i + 1usize;
                }
            }
            ops.v_push(nodes, full);
            Ok(id)
        }
    }
}

/// Push a `u32` into a vector if not already present (`lean_kernel_nostd::push_unique`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_push_unique_u32<V3, O: CoreVecOps<V3, u32>>(ops: &O, v: &mut V3, x: u32) {
    if !crate::tcb_parsers::option_b_dag_core::optb_u32_slice_contains(ops.v_slice(v), x) {
        ops.v_push(v, x);
    }
}

/// Push declaration-detail dependencies into `ds` and `es` (`lean_kernel_nostd::push_dd`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_push_dd_core<H, S, E, V3, V6, O>(
    ops: &O,
    env: &E,
    decl_id: u32,
    dr: DagDetailRef<'_>,
    ds: &mut V3,
    es: &mut V6,
) where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<V3, u32> + CoreVecOps<V6, u64>,
{
    if matches!(dr.kind, ExportDeclKind::Ind) {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dr.all@.len(), decreases dr.all@.len() - i))]
        while i < dr.all.len() {
            ops.v_push(ds, dr.all[i]);
            i = i + 1usize;
        }
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dr.ctors@.len(), decreases dr.ctors@.len() - j))]
        while j < dr.ctors.len() {
            ops.v_push(ds, dr.ctors[j]);
            j = j + 1usize;
        }
    } else if matches!(dr.kind, ExportDeclKind::Ctor) {
        ops.v_push(ds, dr.induct);
    } else if matches!(dr.kind, ExportDeclKind::Rec) {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dr.all@.len(), decreases dr.all@.len() - i))]
        while i < dr.all.len() {
            ops.v_push(ds, dr.all[i]);
            i = i + 1usize;
        }
        if let Some(rlen) = env.env_dc_rec_rule_len(decl_id) {
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= rlen, decreases rlen - j))]
            while j < rlen {
                if let Some(r) = env.env_dc_rec_rule_at(decl_id, j) {
                    ops.v_push(ds, r.ctor);
                    ops.v_push(es, r.rhs);
                }
                j = j + 1usize;
            }
        }
    }
}

/// Predicate pair for [`cic_env_scc_deps_core_ops`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreSccFilter {
    fn scc_skip(&self, dep: u32) -> bool;
    fn scc_has_local(&self, dep: u32) -> bool;
}

/// Verified `#![no_std]` SCC dependency collector lifted from `lean_kernel_nostd::scc_deps`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_scc_deps_core_ops<H, S, E, F, O, MR, MB, V3, V6, S6, S3>(
    ops: &O,
    env: &E,
    flt: &F,
    rep: u32,
    rep_of: &MR,
    bm: &MB,
    all_ind: bool,
) -> Result<V3, CicExecCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    F: CoreSccFilter,
    O: CoreMapOps<MR, u32, u32>
        + CoreMapOps<MB, u32, V3>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    let rep_one = [rep];
    let ms: &[u32] = match ops.m_get(bm, &rep) {
        Some(v) => ops.v_slice(v),
        None => &rep_one,
    };
    let mut ic: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ms@.len() && ic <= i, decreases ms@.len() - i))]
    while i < ms.len() {
        if let Some((k, _, _, _, _)) = env.env_dc_meta(ms[i]) {
            if cic_env_is_ind_family(k) {
                ic = ic + 1usize;
            }
        }
        i = i + 1usize;
    }
    let is_ind =
        crate::tcb_parsers::cic_kernel_exec_core::cic_scc_is_ind_block(all_ind, ms.len(), ic);
    let mut raw = ops.t_new();
    let mut xd = ops.v_new();
    let mut xe = ops.v_new();
    let mut m_idx: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant m_idx <= ms@.len(), decreases ms@.len() - m_idx))]
    while m_idx < ms.len() {
        let m = ms[m_idx];
        let (_, te, ve, _, dr) = match env.env_dc_meta(m) {
            Some(x) => x,
            None => return Err(CicExecCoreError::UnknownConst),
        };
        ops.v_push(&mut xe, te);
        if let Some(v) = ve {
            ops.v_push(&mut xe, v);
        }
        cic_env_push_dd_core(ops, env, m, dr, &mut xd, &mut xe);
        m_idx = m_idx + 1usize;
    }
    let xd_sl = ops.v_slice(&xd);
    let mut di: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= xd_sl@.len(), decreases xd_sl@.len() - di))]
    while di < xd_sl.len() {
        let _ = ops.t_insert(&mut raw, xd_sl[di]);
        di = di + 1usize;
    }
    let xe_sl = ops.v_slice(&xe);
    let mut ei: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ei <= xe_sl@.len(), decreases xe_sl@.len() - ei))]
    while ei < xe_sl.len() {
        let eid = xe_sl[ei];
        if dag_cdeps_core::<H, S, E, O, V6, S6, S3>(ops, env, eid, true, &mut raw, 10_000_000usize)
            .is_err()
        {
            return Err(CicExecCoreError::UnknownConst);
        }
        ei = ei + 1usize;
    }
    let mut raw_vec = ops.v_new();
    ops.t_collect_u32(&raw, &mut raw_vec);
    let raw_sl = ops.v_slice(&raw_vec);
    let mut dr_out = ops.v_with_cap(raw_sl.len());
    let mut seen = ops.t_new();
    let mut ri: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= raw_sl@.len(), decreases raw_sl@.len() - ri))]
    while ri < raw_sl.len() {
        let dep = raw_sl[ri];
        if !flt.scc_skip(dep) {
            let drep = match ops.m_get(rep_of, &dep) {
                Some(r) => *r,
                None => dep,
            };
            match crate::tcb_parsers::cic_kernel_exec_core::cic_scc_emit_dep(
                flt.scc_has_local(dep),
                drep,
                rep,
                is_ind,
            ) {
                Ok(Some(r)) => {
                    if ops.t_insert(&mut seen, r) {
                        ops.v_push(&mut dr_out, r);
                    }
                }
                Ok(None) => {}
                Err(e) => return Err(e),
            }
        }
        ri = ri + 1usize;
    }
    Ok(dr_out)
}

/// Dependency-provider trait for [`cic_env_topo_dfs_core_ops`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreTopoDepsHost<V3, Err> {
    fn topo_deps(&mut self, rep: u32) -> Result<V3, Err>;
    fn map_exec_err(&self, e: CicExecCoreError) -> Err;
}

/// Verified `#![no_std]` iterative topological DFS over SCCs lifted from `lean_kernel_nostd::topo_dfs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_topo_dfs_core_ops<O, MR, MB, MS, V3, VO, VF, D, Err>(
    ops: &O,
    roots: &[u32],
    rep_of: &MR,
    bm: &MB,
    max_d: usize,
    cdeps: &mut D,
    max_iters: usize,
) -> Result<VO, Err>
where
    O: CoreMapOps<MR, u32, u32>
        + CoreMapOps<MB, u32, V3>
        + CoreMapOps<MS, u32, u8>
        + CoreVecOps<V3, u32>
        + CoreVecCloneU32<V3>
        + CoreVecOps<VO, V3>
        + CoreVecOps<VF, (u32, V3, usize)>,
    D: CoreTopoDepsHost<V3, Err>,
{
    let mut st = ops.m_new();
    let mut out = ops.v_new();
    let mut tot: usize = 0usize;
    let mut fuel = max_iters;
    let mut ri: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= roots@.len(), decreases roots@.len() - ri))]
    while ri < roots.len() {
        let rn = roots[ri];
        ri = ri + 1usize;
        let rr = match ops.m_get(rep_of, &rn) {
            Some(x) => *x,
            None => rn,
        };
        let cur_st = match ops.m_get(&st, &rr) {
            Some(x) => Some(*x),
            None => None,
        };
        if crate::tcb_parsers::cic_ev_wc_core::cic_topo_root_done(cur_st) {
            continue;
        }
        let rdeps = match cdeps.topo_deps(rr) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut stk = ops.v_new();
        ops.v_push(&mut stk, (rr, rdeps, 0usize));
        ops.m_insert(&mut st, rr, 1u8);
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
        while ops.v_len(&stk) > 0usize {
            if fuel == 0usize {
                return Err(cdeps.map_exec_err(CicExecCoreError::FuelExhausted));
            }
            fuel = fuel - 1usize;
            let next_opt = {
                let stk_sl = ops.v_mut_slice(&mut stk);
                if stk_sl.len() == 0usize {
                    None
                } else {
                    let top_idx = stk_sl.len() - 1usize;
                    let fr = &mut stk_sl[top_idx];
                    let fsl = ops.v_slice(&fr.1);
                    if fr.2 < fsl.len() {
                        let nr = fsl[fr.2];
                        fr.2 = fr.2 + 1usize;
                        Some(nr)
                    } else {
                        None
                    }
                }
            };
            match next_opt {
                Some(nr) => {
                    let nst = match ops.m_get(&st, &nr) {
                        Some(x) => Some(*x),
                        None => None,
                    };
                    match crate::tcb_parsers::cic_ev_wc_core::cic_topo_dfs_classify_edge(nst) {
                        Ok(crate::tcb_parsers::cic_ev_wc_core::CicTopoDfsStep::PushNode) => {
                            let ndeps = match cdeps.topo_deps(nr) {
                                Ok(v) => v,
                                Err(e) => return Err(e),
                            };
                            ops.v_push(&mut stk, (nr, ndeps, 0usize));
                            ops.m_insert(&mut st, nr, 1u8);
                        }
                        Ok(crate::tcb_parsers::cic_ev_wc_core::CicTopoDfsStep::SkipDone) => {}
                        Err(e) => return Err(cdeps.map_exec_err(e)),
                    }
                }
                None => {
                    let done = match ops.v_pop(&mut stk) {
                        Some(fr) => fr.0,
                        None => break,
                    };
                    ops.m_insert(&mut st, done, 2u8);
                    let ms = match ops.m_get(bm, &done) {
                        Some(v) => ops.v_clone_u32(v),
                        None => {
                            let mut single = ops.v_new();
                            ops.v_push(&mut single, done);
                            single
                        }
                    };
                    let mlen = ops.v_len(&ms);
                    tot = match crate::tcb_parsers::cic_kernel_exec_core::cic_topo_accumulate_decls(
                        tot, mlen, max_d,
                    ) {
                        Ok(nt) => nt,
                        Err(e) => return Err(cdeps.map_exec_err(e)),
                    };
                    ops.v_push(&mut out, ms);
                }
            }
        }
    }
    Ok(out)
}

/// Deterministic in-place sort of an inductive SCC block by declaration kind rank.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_sort_scc_by_rank<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    xs: &mut [u32],
) {
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == xs@.len() && i <= n, decreases n - i))]
    while i < n {
        let key = xs[i];
        let kr = cic_env_scc_rank(match env.env_dc_meta(key) {
            Some((k, _, _, _, _)) => Some(k),
            None => None,
        });
        let mut j = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == xs@.len() && j <= i && i < n, decreases j))]
        while j > 0usize {
            let pr = cic_env_scc_rank(match env.env_dc_meta(xs[j - 1usize]) {
                Some((k, _, _, _, _)) => Some(k),
                None => None,
            });
            if pr > kr {
                xs[j] = xs[j - 1usize];
                j = j - 1usize;
            } else {
                break;
            }
        }
        xs[j] = key;
        i = i + 1usize;
    }
}

/// Verified `#![no_std]` inductive-block partitioner lifting the first half of `lean_kernel_nostd::topo_multi`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_build_ind_scc_maps_core<H, S, E, O, MR, MB, V3>(
    ops: &O,
    env: &E,
    ord: &[u32],
    roots: &[u32],
) -> Result<(MR, MB), CicExecCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreMapOps<MR, u32, u32>
        + CoreMapOps<MB, u32, V3>
        + CoreVecOps<V3, u32>
        + CoreVecCloneU32<V3>,
{
    let mut roots_ok = true;
    let mut ri: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= roots@.len(), decreases roots@.len() - ri))]
    while ri < roots.len() {
        if env.env_dc_meta(roots[ri]).is_none() {
            roots_ok = false;
        }
        ri = ri + 1usize;
    }
    if let Err(e) =
        crate::tcb_parsers::cic_kernel_exec_core::cic_check_topo_roots(roots.len(), roots_ok)
    {
        return Err(e);
    }
    let mut rep = ops.m_new();
    let mut bm = ops.m_new();
    let mut ibp = ops.m_new();
    let mut p_keys = ops.v_new();
    let mut oi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant oi <= ord@.len(), decreases ord@.len() - oi))]
    while oi < ord.len() {
        let nm = ord[oi];
        oi = oi + 1usize;
        let dr = match env.env_dc_meta(nm) {
            Some((_, _, _, _, d)) if matches!(d.kind, ExportDeclKind::Ind) => d,
            _ => continue,
        };
        let mut all_match = true;
        let mut si: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= dr.all@.len(), decreases dr.all@.len() - si))]
        while si < dr.all.len() {
            let s = dr.all[si];
            let ok = match env.env_dc_meta(s) {
                Some((_, _, _, _, sd)) if matches!(sd.kind, ExportDeclKind::Ind) => {
                    core_u32_slices_eq(sd.all, dr.all)
                }
                _ => false,
            };
            if !ok {
                all_match = false;
            }
            si = si + 1usize;
        }
        let p = match cic_env_ind_block_root_for(dr.all, nm, all_match) {
            Some(v) => v,
            None => continue,
        };
        if !ops.m_contains(&ibp, &p) {
            ops.m_insert(&mut ibp, p, ops.v_new());
            ops.v_push(&mut p_keys, p);
        }
        if let Some(ms) = ops.m_get_mut(&mut ibp, &p) {
            let mut ai: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= dr.all@.len(), decreases dr.all@.len() - ai))]
            while ai < dr.all.len() {
                cic_env_push_unique_u32(ops, ms, dr.all[ai]);
                ai = ai + 1usize;
            }
            let mut ci: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= dr.ctors@.len(), decreases dr.ctors@.len() - ci))]
            while ci < dr.ctors.len() {
                let c = dr.ctors[ci];
                let ok_c = match env.env_dc_meta(c) {
                    Some((_, _, _, _, cd)) => {
                        matches!(cd.kind, ExportDeclKind::Ctor) && cd.induct == nm
                    }
                    None => false,
                };
                if ok_c {
                    cic_env_push_unique_u32(ops, ms, c);
                }
                ci = ci + 1usize;
            }
        }
    }
    let mut r_oi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant r_oi <= ord@.len(), decreases ord@.len() - r_oi))]
    while r_oi < ord.len() {
        let nm = ord[r_oi];
        r_oi = r_oi + 1usize;
        let dr = match env.env_dc_meta(nm) {
            Some((_, _, _, _, d)) if matches!(d.kind, ExportDeclKind::Rec) => d,
            _ => continue,
        };
        if dr.all.len() > 0usize {
            let p = dr.all[0];
            let sa = match env.env_dc_meta(p) {
                Some((_, _, _, _, pd)) if matches!(pd.kind, ExportDeclKind::Ind) => {
                    core_u32_slices_eq(pd.all, dr.all)
                }
                _ => false,
            };
            if sa {
                if let Some(ms) = ops.m_get_mut(&mut ibp, &p) {
                    cic_env_push_unique_u32(ops, ms, nm);
                }
            }
        }
    }
    let pk_sl = ops.v_slice(&p_keys);
    let mut ki: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ki <= pk_sl@.len(), decreases pk_sl@.len() - ki))]
    while ki < pk_sl.len() {
        let p = pk_sl[ki];
        ki = ki + 1usize;
        if let Some(ms_ref) = ops.m_get(&ibp, &p) {
            let mut ms = ops.v_clone_u32(ms_ref);
            cic_env_sort_scc_by_rank(env, ops.v_mut_slice(&mut ms));
            let ms_sl = ops.v_slice(&ms);
            let mut mi: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant mi <= ms_sl@.len(), decreases ms_sl@.len() - mi))]
            while mi < ms_sl.len() {
                let m = ms_sl[mi];
                let exists = env.env_dc_meta(m).is_some();
                let fresh = ops.m_insert_fresh(&mut rep, m, p);
                if let Err(e) = cic_env_check_ind_member(exists, fresh) {
                    return Err(e);
                }
                mi = mi + 1usize;
            }
            ops.m_insert(&mut bm, p, ms);
        }
    }
    Ok((rep, bm))
}

/// Verified `#![no_std]` base-checkpoint SCC axiom-mask propagation lifted from `checkpoint_base_dag_with_mode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_propagate_base_sccs_core_ops<H, S, E, O, VO, V3, V6, S6, S3, VU, VB, MB>(
    ops: &O,
    env: &E,
    topo: &VO,
    vids: &S3,
    bam: &mut MB,
) -> Result<(), CicExecCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<VO, V3>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>
        + CoreVecOps<VU, usize>
        + CoreVecOps<VB, u8>
        + CoreMapOps<MB, u32, u8>,
{
    let topo_sl = ops.v_slice(topo);
    let mut bi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant bi <= topo_sl@.len(), decreases topo_sl@.len() - bi))]
    while bi < topo_sl.len() {
        let blk = ops.v_slice(&topo_sl[bi]);
        let mut mks = ops.v_with_cap(blk.len());
        let mut es = ops.v_new();
        let mut ed = ops.v_new();
        let mut di: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= blk@.len(), decreases blk@.len() - di))]
        while di < blk.len() {
            let d = blk[di];
            let (_, te, ve, _, _) = match env.env_dc_meta(d) {
                Some(x) => x,
                None => return Err(CicExecCoreError::UnknownConst),
            };
            let mut raw = ops.t_new();
            if dag_cdeps_core::<H, S, E, O, V6, S6, S3>(
                ops,
                env,
                te,
                false,
                &mut raw,
                10_000_000usize,
            )
            .is_err()
            {
                return Err(CicExecCoreError::UnknownConst);
            }
            if let Some(v) = ve {
                if dag_cdeps_core::<H, S, E, O, V6, S6, S3>(
                    ops,
                    env,
                    v,
                    false,
                    &mut raw,
                    10_000_000usize,
                )
                .is_err()
                {
                    return Err(CicExecCoreError::UnknownConst);
                }
            }
            let mut m = match ops.m_get(bam, &d) {
                Some(x) => *x,
                None => 0u8,
            };
            let mut rv = ops.v_new();
            ops.t_collect_u32(&raw, &mut rv);
            let rv_sl = ops.v_slice(&rv);
            let mut ri: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= rv_sl@.len(), decreases rv_sl@.len() - ri))]
            while ri < rv_sl.len() {
                let x = rv_sl[ri];
                if x != d && ops.t_contains(vids, &x) {
                    let xm = match ops.m_get(bam, &x) {
                        Some(v) => *v,
                        None => 0u8,
                    };
                    m = m | xm;
                    if let Some(si) = cic_env_find_in_scc(blk, x) {
                        ops.v_push(&mut es, si);
                        ops.v_push(&mut ed, di);
                    }
                }
                ri = ri + 1usize;
            }
            ops.m_insert(bam, d, m);
            ops.v_push(&mut mks, m);
            di = di + 1usize;
        }
        if cic_env_scc_is_multi(blk.len()) {
            cic_env_propagate_masks(
                ops.v_mut_slice(&mut mks),
                ops.v_slice(&es),
                ops.v_slice(&ed),
            );
            let mks_sl = ops.v_slice(&mks);
            let mut wi: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant wi <= blk@.len() && wi <= mks_sl@.len()
                    || wi == blk@.len() || wi == mks_sl@.len(),
                decreases blk@.len() - wi,
            ))]
            while wi < blk.len() && wi < mks_sl.len() {
                ops.m_insert(bam, blk[wi], mks_sl[wi]);
                wi = wi + 1usize;
            }
        }
        bi = bi + 1usize;
    }
    Ok(())
}

/// Verified `#![no_std]` inductive-block mention target collector lifted from `mentions_ind_block`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_mentions_collect_core<H, S, E, O, S3>(
    ops: &O,
    env: &E,
    ind_all: &[u32],
    mode: u8,
    ex_c: u32,
) -> (S3, bool)
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreSetOps<S3, u32>,
{
    let mut ib = ops.t_new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ind_all@.len(), decreases ind_all@.len() - i))]
    while i < ind_all.len() {
        let _ = ops.t_insert(&mut ib, ind_all[i]);
        i = i + 1usize;
    }
    let (inc_ib, add_sib, excl_ib) = cic_env_mentions_flags(mode);
    if !add_sib {
        return (ib, false);
    }
    let mut b = ops.t_new();
    if inc_ib {
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= ind_all@.len(), decreases ind_all@.len() - j))]
        while j < ind_all.len() {
            let _ = ops.t_insert(&mut b, ind_all[j]);
            j = j + 1usize;
        }
    } else {
        let _ = ops.t_insert(&mut b, ex_c);
    }
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= ind_all@.len(), decreases ind_all@.len() - k))]
    while k < ind_all.len() {
        let sib = ind_all[k];
        if let Some((_, _, _, _, dr)) = env.env_dc_meta(sib) {
            if matches!(dr.kind, ExportDeclKind::Ind) {
                let mut ci: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= dr.ctors@.len(), decreases dr.ctors@.len() - ci))]
                while ci < dr.ctors.len() {
                    let _ = ops.t_insert(&mut b, dr.ctors[ci]);
                    ci = ci + 1usize;
                }
            }
        }
        if let Some(ms) = env.env_sb(sib) {
            let mut mi: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant mi <= ms@.len(), decreases ms@.len() - mi))]
            while mi < ms.len() {
                let m = ms[mi];
                if !excl_ib || !ops.t_contains(&ib, &m) {
                    let _ = ops.t_insert(&mut b, m);
                }
                mi = mi + 1usize;
            }
        }
        k = k + 1usize;
    }
    (b, true)
}

/// Pure `#![no_std]` strict JSON value builder trait lifting `witness_envelope::mini_json::pv`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreJsonBuild<J, S, V, M, E> {
    fn jb_unesc_span(&self, src: &str, start: usize, end: usize) -> Result<S, E>;
    fn jb_int_span(&self, src: &str, start: usize, end: usize) -> J;
    fn jb_str(&self, s: S) -> J;
    fn jb_bool(&self, b: bool) -> J;
    fn jb_null(&self) -> J;
    fn jb_arr(&self, v: V) -> J;
    fn jb_obj(&self, m: M) -> J;
    fn jb_dup(&self, k: S) -> E;
    fn jb_cls(&self, c: StrictJsonErrClass) -> E;
}

/// Verified `#![no_std]` strict JSON value parser lifted from `witness_envelope::mini_json::pv`.
#[cfg_attr(verus_keep_ghost, verus_spec(_res =>
    requires
        old(sc).cur.pos <= old(sc).cur.bytes@.len(),
        old(sc).max_depth <= MAX_STRICT_JSON_DEPTH,
    ensures
        final(sc).cur.pos <= final(sc).cur.bytes@.len(),
        final(sc).max_depth == old(sc).max_depth,
    decreases (MAX_STRICT_JSON_DEPTH + 1usize) - depth,
))]
pub fn env_codec_parse_json_value_core<J, S, VJ, VH, MJ, O, B, E>(
    ops: &O,
    b: &B,
    sc: &mut StrictJsonScanner<'_>,
    src: &str,
    depth: usize,
    max_elems: usize,
) -> Result<J, E>
where
    O: CoreVecOps<VJ, J> + CoreVecOps<VH, [u8; 32]> + CoreMapOps<MJ, S, J>,
    B: CoreJsonBuild<J, S, VJ, MJ, E>,
{
    if depth > MAX_STRICT_JSON_DEPTH {
        return Err(b.jb_cls(StrictJsonErrClass::Depth));
    }
    let tok = match sc.next_tok(depth) {
        Ok(t) => t,
        Err(c) => return Err(b.jb_cls(c)),
    };
    match tok {
        StrictJsonTok::Obj(nd) => {
            if nd <= depth || nd > MAX_STRICT_JSON_DEPTH {
                return Err(b.jb_cls(StrictJsonErrClass::Depth));
            }
            let mut m = ops.m_new();
            let mut sn = ops.v_new();
            let mut st = false;
            let mut fuel = max_elems;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sc.cur.pos <= sc.cur.bytes@.len(),
                    sc.max_depth == old(sc).max_depth,
                    sc.max_depth <= MAX_STRICT_JSON_DEPTH,
                    nd > depth && nd <= MAX_STRICT_JSON_DEPTH,
                decreases fuel,
            ))]
            while fuel > 0usize {
                fuel = fuel - 1usize;
                match sc.next_obj_kv(&mut st, nd, ops.v_slice(&sn)) {
                    Ok(Some(((a, e_idx), kh, dup))) => {
                        if a > e_idx || e_idx > src.len() {
                            return Err(b.jb_cls(StrictJsonErrClass::Syntax));
                        }
                        let k = match b.jb_unesc_span(src, a, e_idx) {
                            Ok(ks) => ks,
                            Err(e) => return Err(e),
                        };
                        if dup {
                            return Err(b.jb_dup(k));
                        }
                        ops.v_push(&mut sn, kh);
                        let val = match env_codec_parse_json_value_core::<J, S, VJ, VH, MJ, O, B, E>(
                            ops, b, sc, src, nd, max_elems,
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        };
                        ops.m_insert(&mut m, k, val);
                    }
                    Ok(None) => return Ok(b.jb_obj(m)),
                    Err(c) => return Err(b.jb_cls(c)),
                }
            }
            Err(b.jb_cls(StrictJsonErrClass::Depth))
        }
        StrictJsonTok::Arr(nd) => {
            if nd <= depth || nd > MAX_STRICT_JSON_DEPTH {
                return Err(b.jb_cls(StrictJsonErrClass::Depth));
            }
            let mut a = ops.v_new();
            let mut st = false;
            let mut fuel = max_elems;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sc.cur.pos <= sc.cur.bytes@.len(),
                    sc.max_depth == old(sc).max_depth,
                    sc.max_depth <= MAX_STRICT_JSON_DEPTH,
                    nd > depth && nd <= MAX_STRICT_JSON_DEPTH,
                decreases fuel,
            ))]
            while fuel > 0usize {
                fuel = fuel - 1usize;
                match sc.next_arr_elem(&mut st, nd) {
                    Ok(true) => {
                        let val = match env_codec_parse_json_value_core::<J, S, VJ, VH, MJ, O, B, E>(
                            ops, b, sc, src, nd, max_elems,
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        };
                        ops.v_push(&mut a, val);
                    }
                    Ok(false) => return Ok(b.jb_arr(a)),
                    Err(c) => return Err(b.jb_cls(c)),
                }
            }
            Err(b.jb_cls(StrictJsonErrClass::Depth))
        }
        StrictJsonTok::Str(a, e_idx) => {
            if a > e_idx || e_idx > src.len() {
                return Err(b.jb_cls(StrictJsonErrClass::Syntax));
            }
            match b.jb_unesc_span(src, a, e_idx) {
                Ok(s) => Ok(b.jb_str(s)),
                Err(e) => Err(e),
            }
        }
        StrictJsonTok::Int(a, e_idx) => {
            if a > e_idx || e_idx > src.len() {
                return Err(b.jb_cls(StrictJsonErrClass::Syntax));
            }
            Ok(b.jb_int_span(src, a, e_idx))
        }
        StrictJsonTok::Bool(v) => Ok(b.jb_bool(v)),
        StrictJsonTok::Null => Ok(b.jb_null()),
    }
}

// ============================================================================
// Section 13: Full Option B Builder/Ingest/Audit & CIC Metadata/Checkpoint Engines
// ============================================================================

/// Minimal 1-method declaration-detail lookup trait for [`dag_val_ind_blk_lookup_ops`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeclDetailLookup {
    fn decl_detail_core(&self, nm: u32) -> Option<DagDetailRef<'_>>;
}

/// Verified `#![no_std]` inductive-block validator taking only [`CoreDeclDetailLookup`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_val_ind_blk_lookup_ops<L, O, VD, V3>(
    ops: &O,
    lk: &L,
    bt: &[u32],
    bm: &[u32],
) -> Result<(), crate::dag_scc_core::DagSccCoreError>
where
    L: CoreDeclDetailLookup,
    O: CoreVecOps<VD, crate::dag_scc_core::IndBlockMemberDesc> + CoreVecOps<V3, u32>,
{
    let mut descs = ops.v_with_cap(bm.len());
    let mut pool = ops.v_new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= bm@.len(), decreases bm@.len() - i))]
    while i < bm.len() {
        let nm = bm[i];
        let dr = match lk.decl_detail_core(nm) {
            Some(m) => m,
            None => return Err(crate::dag_scc_core::DagSccCoreError::EmptyBlockTypes),
        };
        let ok = if matches!(dr.kind, ExportDeclKind::Ctor) {
            match lk.decl_detail_core(dr.induct) {
                Some(idr) => {
                    matches!(idr.kind, ExportDeclKind::Ind)
                        && crate::tcb_parsers::option_b_dag_core::optb_u32_slice_contains(
                            idr.ctors, nm,
                        )
                }
                None => false,
            }
        } else {
            false
        };
        let off = ops.v_len(&pool);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dr.all@.len(), decreases dr.all@.len() - j))]
        while j < dr.all.len() {
            ops.v_push(&mut pool, dr.all[j]);
            j = j + 1usize;
        }
        ops.v_push(
            &mut descs,
            crate::tcb_parsers::optb_dag_env_core::dag_ind_mem(nm, dr, off, ok),
        );
        i = i + 1usize;
    }
    crate::dag_scc_core::validate_ind_block_membership(bt, ops.v_slice(&descs), ops.v_slice(&pool))
}

/// Borrowed recursor-rule slice projection trait (`#![no_std]`, Verus-verified).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreRecRuleView {
    fn rr_len(&self) -> Option<usize>;
    fn rr_at(&self, idx: usize) -> Option<DagRecRuleCore>;
}

/// Verified `#![no_std]` declaration-detail hash feed taking an explicit [`CoreRecRuleView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_dh_detail_view_ops<H, S, E, Rr, O, DM, V6, S6, S3>(
    ops: &O,
    env: &E,
    h: &mut H,
    lm: &mut DM,
    em: &mut DM,
    dr: DagDetailRef<'_>,
    rr: &Rr,
    mode: crate::tcb_parsers::option_b_dag_core::DeclHashMode,
    mut deps: Option<&mut S3>,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    Rr: CoreRecRuleView,
    O: CoreMapOps<DM, u64, [u8; 32]>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>,
{
    let db = crate::tcb_parsers::optb_dag_env_core::dag_det_bytes(dr, mode);
    h.h_bytes(&db.head[0..db.head_len]);
    if matches!(dr.kind, ExportDeclKind::Ctor) {
        env.env_hn(dr.induct, h);
    }
    if db.names_first {
        if matches!(dr.kind, ExportDeclKind::Ind) {
            dag_dh_names_core_ops(env, h, dr.all);
            dag_dh_names_core_ops(env, h, dr.ctors);
        } else if matches!(dr.kind, ExportDeclKind::Rec) {
            dag_dh_names_core_ops(env, h, dr.all);
        }
    }
    h.h_bytes(&db.tail[0..db.tail_len]);
    if !db.names_first {
        if matches!(dr.kind, ExportDeclKind::Ind) {
            dag_dh_names_core_ops(env, h, dr.all);
            dag_dh_names_core_ops(env, h, dr.ctors);
        } else if matches!(dr.kind, ExportDeclKind::Rec) {
            dag_dh_names_core_ops(env, h, dr.all);
        }
    }
    if let Some(rlen) = rr.rr_len() {
        h.h_u64(rlen as u64);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rlen, decreases rlen - i))]
        while i < rlen {
            if let Some(r) = rr.rr_at(i) {
                env.env_hn(r.ctor, h);
                h.h_u64(r.nfields);
                let dp_ref = match &mut deps {
                    Some(d) => Some(&mut **d),
                    None => None,
                };
                if let Err(e) = dag_dh_expr_core_ops::<H, S, E, O, DM, V6, S6, S3>(
                    ops, env, h, lm, em, r.rhs, dp_ref,
                ) {
                    return Err(e);
                }
            }
            i = i + 1usize;
        }
    }
    Ok(())
}

/// Push declaration-detail dependencies using [`CoreRecRuleView`] (`lean_kernel_nostd::push_dd`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_push_dd_view_ops<Rr, V3, V6, O>(
    ops: &O,
    dr: DagDetailRef<'_>,
    rr: &Rr,
    ds: &mut V3,
    es: &mut V6,
) where
    Rr: CoreRecRuleView,
    O: CoreVecOps<V3, u32> + CoreVecOps<V6, u64>,
{
    if matches!(dr.kind, ExportDeclKind::Ind) {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dr.all@.len(), decreases dr.all@.len() - i))]
        while i < dr.all.len() {
            ops.v_push(ds, dr.all[i]);
            i = i + 1usize;
        }
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dr.ctors@.len(), decreases dr.ctors@.len() - j))]
        while j < dr.ctors.len() {
            ops.v_push(ds, dr.ctors[j]);
            j = j + 1usize;
        }
    } else if matches!(dr.kind, ExportDeclKind::Ctor) {
        ops.v_push(ds, dr.induct);
    } else if matches!(dr.kind, ExportDeclKind::Rec) {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dr.all@.len(), decreases dr.all@.len() - i))]
        while i < dr.all.len() {
            ops.v_push(ds, dr.all[i]);
            i = i + 1usize;
        }
        if let Some(rlen) = rr.rr_len() {
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= rlen, decreases rlen - j))]
            while j < rlen {
                if let Some(r) = rr.rr_at(j) {
                    ops.v_push(ds, r.ctor);
                    ops.v_push(es, r.rhs);
                }
                j = j + 1usize;
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct CoreOpsU64Sink<'a, O, V6> {
    ops: &'a O,
    out: &'a mut V6,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<O: CoreVecOps<V6, u64>, V6> DagU64Sink for CoreOpsU64Sink<'_, O, V6> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sink_push_u64(&mut self, v: u64) {
        self.ops.v_push(self.out, v);
    }
}

/// Verified `#![no_std]` CIC `CicDeclHead` builder lifted from `lean_kernel_nostd::KC::decl_head`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_decl_head_core<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    nm: u32,
    is_delta: bool,
) -> Option<crate::tcb_parsers::cic_typecheck_core::CicDeclHead> {
    let (kind, te, ve, lps, dr) = match env.env_dc_meta(nm) {
        Some(m) => m,
        None => return None,
    };
    Some(crate::tcb_parsers::cic_typecheck_core::CicDeclHead::new(
        nm,
        kind,
        lps.len(),
        te,
        ve,
        dr.quot_kind,
        is_delta,
        matches!(dr.kind, ExportDeclKind::Rec),
        matches!(dr.kind, ExportDeclKind::Def),
    ))
}

/// Verified `#![no_std]` CIC `CicIndInfo` builder lifted from `lean_kernel_nostd::KC::ind_info`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ind_info_core<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    nm: u32,
    is_delta: bool,
    pin_nest: bool,
) -> Option<crate::tcb_parsers::cic_typecheck_core::CicIndInfo> {
    let (_, te, ve, lps, dr) = match env.env_dc_meta(nm) {
        Some(m) => m,
        None => return None,
    };
    if !matches!(dr.kind, ExportDeclKind::Ind) {
        return None;
    }
    Some(crate::tcb_parsers::cic_typecheck_core::CicIndInfo::new(
        nm,
        te,
        dr.nums[0usize],
        dr.nums[1usize],
        dr.all.len(),
        dr.ctors.len(),
        lps.len(),
        dr.flags[0usize],
        dr.flags[1usize],
        dr.nums[4usize],
        ve.is_some(),
        is_delta,
        cic_env_is_pinned_nested(dr.nums[4usize], pin_nest),
    ))
}

/// Verified `#![no_std]` CIC `CicCtorInfo` builder lifted from `lean_kernel_nostd::KC::ctor_info`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_ctor_info_core<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    nm: u32,
    is_delta: bool,
    pin_nest: bool,
) -> Option<crate::tcb_parsers::cic_typecheck_core::CicCtorInfo> {
    let (_, te, ve, lps, dr) = match env.env_dc_meta(nm) {
        Some(m) => m,
        None => return None,
    };
    if !matches!(dr.kind, ExportDeclKind::Ctor) {
        return None;
    }
    let pn = match env.env_dc_meta(dr.induct) {
        Some((_, _, _, _, idr)) if matches!(idr.kind, ExportDeclKind::Ind) => {
            cic_env_is_pinned_nested(idr.nums[4usize], pin_nest)
        }
        _ => false,
    };
    Some(crate::tcb_parsers::cic_typecheck_core::CicCtorInfo::new(
        nm,
        te,
        dr.induct,
        dr.nums[0usize],
        dr.nums[1usize],
        dr.nums[2usize],
        lps.len(),
        ve.is_some(),
        is_delta,
        pn,
    ))
}

/// Verified `#![no_std]` CIC `CicRecInfo` builder lifted from `lean_kernel_nostd::KC::rec_info`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_rec_info_core<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    nm: u32,
    is_delta: bool,
    pin_nm: bool,
    pin_head: bool,
) -> Option<crate::tcb_parsers::cic_typecheck_core::CicRecInfo> {
    let (_, _, ve, lps, dr) = match env.env_dc_meta(nm) {
        Some(m) => m,
        None => return None,
    };
    if !matches!(dr.kind, ExportDeclKind::Rec) {
        return None;
    }
    let rlen = match env.env_dc_rec_rule_len(nm) {
        Some(n) => n,
        None => return None,
    };
    let (a0, has) = cic_env_rec_head(dr.all);
    Some(crate::tcb_parsers::cic_typecheck_core::CicRecInfo::new(
        nm,
        dr.all.len(),
        a0,
        dr.nums[0usize],
        dr.nums[1usize],
        dr.nums[2usize],
        dr.nums[3usize],
        rlen,
        lps.len(),
        dr.flags[0usize],
        ve.is_some(),
        is_delta,
        pin_nm,
        has && pin_head,
    ))
}

/// Verified `#![no_std]` CIC `CicRecRuleInfo` lookup lifted from `lean_kernel_nostd::KC::rec_rule_at`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_rec_rule_at_core<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    nm: u32,
    idx: usize,
) -> Option<crate::tcb_parsers::cic_typecheck_core::CicRecRuleInfo> {
    let r = match env.env_dc_rec_rule_at(nm, idx) {
        Some(x) => x,
        None => return None,
    };
    Some(crate::tcb_parsers::cic_typecheck_core::CicRecRuleInfo::new(
        r.ctor, r.nfields, r.rhs,
    ))
}

/// Verified `#![no_std]` CIC `CicRawExprView` projection lifted from `lean_kernel_nostd::KC::kc_raw_expr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_raw_expr_view_core(
    er: DagExprRef<'_>,
) -> crate::tcb_parsers::cic_ev_wc_core::CicRawExprView {
    use crate::tcb_parsers::cic_ev_wc_core::CicRawExprView as W;
    match er {
        DagExprRef::Bin(k, a, b) => W::Bin(k, a, b),
        DagExprRef::Let(t, v, b) => W::Let(t, v, b),
        DagExprRef::MData(i) => W::MData(i),
        DagExprRef::BVar(i) => W::BVar(i),
        DagExprRef::Sort(l) => W::Sort(l),
        DagExprRef::Const(n, us) => W::Const(n, us.len()),
        DagExprRef::Lit(false, _) => W::NatLit,
        DagExprRef::Lit(true, _) => W::StrLit,
        DagExprRef::Proj(tn, idx, s) => W::Proj(tn, idx, s),
    }
}

/// Verified `#![no_std]` CIC `rec_target_idx` lookup lifted from `lean_kernel_nostd::KC::rec_target_idx`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_rec_target_idx_core<H, S, E, O>(ops: &O, env: &E, rnm: u32) -> Option<usize>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreStrOps<S>,
{
    let rns = env.env_dp(rnm);
    let rbs = ops.s_as_str(&rns).as_bytes();
    let plen = match cic_env_rec_prefix_len(rbs) {
        Some(n) => n,
        None => return None,
    };
    if plen > rbs.len() {
        return None;
    }
    let pre = &rbs[0..plen];
    let (_, _, _, _, dr) = match env.env_dc_meta(rnm) {
        Some(m) => m,
        None => return None,
    };
    if !matches!(dr.kind, ExportDeclKind::Rec) {
        return None;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dr.all@.len(), decreases dr.all@.len() - i))]
    while i < dr.all.len() {
        let xd = env.env_dp(dr.all[i]);
        if core_bytes_eq(ops.s_as_str(&xd).as_bytes(), pre) {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Verified `#![no_std]` witness-envelope error-code classifier lifted from `witness_envelope::map_we`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_codec_err_from_code(code: &[u8]) -> WitnessEnvCoreError {
    if core_bytes_eq(code, "E_WITNESS_DUPLICATE_FIELD".as_bytes()) {
        WitnessEnvCoreError::DuplicateField
    } else if core_bytes_eq(code, "E_WITNESS_UNKNOWN_FIELD".as_bytes()) {
        WitnessEnvCoreError::UnknownField
    } else if core_bytes_eq(code, "E_WITNESS_MISSING_FIELD".as_bytes()) {
        WitnessEnvCoreError::MissingField
    } else if core_bytes_eq(code, "E_WITNESS_UNSUPPORTED_VERSION".as_bytes()) {
        WitnessEnvCoreError::UnsupportedVersion
    } else {
        WitnessEnvCoreError::InvalidValue
    }
}

/// Minimal 2-method flag provider for [`dag_audit_decl_table_ops`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreAuditFlagsHost {
    fn af_in_protected_ns(&self, did: u32) -> bool;
    fn af_is_pinned_nested(&self, nm: u32) -> bool;
}

/// Verified `#![no_std]` declaration-table row builder & auditor lifted from `ExportDag::audit_body`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_audit_decl_table_ops<H, S, E, F, O, VR, V3, S3>(
    ops: &O,
    env: &E,
    fl_host: &F,
    decl_ids: &[u32],
    auth: &S3,
) -> Result<(), OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    F: CoreAuditFlagsHost,
    O: CoreVecOps<VR, crate::tcb_parsers::optb_dag_env_core::DagDeclAuditRow>
        + CoreVecOps<V3, u32>
        + CoreSetOps<S3, u32>,
{
    let mut rows = ops.v_with_cap(decl_ids.len());
    let mut lpp = ops.v_new();
    let mut allp = ops.v_new();
    let mut cp = ops.v_new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= decl_ids@.len(), decreases decl_ids@.len() - i))]
    while i < decl_ids.len() {
        let did = decl_ids[i];
        i = i + 1usize;
        let (_, _, ve, lps, dr) = match env.env_dc_meta(did) {
            Some(m) => m,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        };
        let ls = ops.v_len(&lpp);
        let mut li: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant li <= lps@.len(), decreases lps@.len() - li))]
        while li < lps.len() {
            ops.v_push(&mut lpp, lps[li]);
            li = li + 1usize;
        }
        let ao = ops.v_len(&allp);
        let mut ai: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= dr.all@.len(), decreases dr.all@.len() - ai))]
        while ai < dr.all.len() {
            ops.v_push(&mut allp, dr.all[ai]);
            ai = ai + 1usize;
        }
        let co = ops.v_len(&cp);
        let mut ci: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= dr.ctors@.len(), decreases dr.ctors@.len() - ci))]
        while ci < dr.ctors.len() {
            ops.v_push(&mut cp, dr.ctors[ci]);
            ci = ci + 1usize;
        }
        let mut rok = true;
        if let Some(rlen) = env.env_dc_rec_rule_len(did) {
            let mut ri: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= rlen, decreases rlen - ri))]
            while ri < rlen {
                if let Some(r) = env.env_dc_rec_rule_at(did, ri) {
                    let ok = match env.env_dc_meta(r.ctor) {
                        Some((_, _, _, _, cdr)) => {
                            matches!(cdr.kind, ExportDeclKind::Ctor)
                                && r.nfields == cdr.nums[2usize]
                        }
                        None => false,
                    };
                    if !ok {
                        rok = false;
                    }
                }
                ri = ri + 1usize;
            }
        }
        let qok = match dr.quot_kind {
            Some(q) => env.env_nm(did, q.expected_name()),
            None => false,
        };
        let fl = [
            fl_host.af_in_protected_ns(did),
            ops.t_contains(auth, &did),
            ve.is_some(),
            fl_host.af_is_pinned_nested(did),
            qok,
        ];
        ops.v_push(
            &mut rows,
            crate::tcb_parsers::optb_dag_env_core::dag_row_ref(
                did,
                dr,
                fl,
                ls,
                lps.len(),
                ao,
                co,
                rok,
            ),
        );
    }
    crate::tcb_parsers::optb_dag_env_core::dag_audit_all(
        ops.v_slice(&rows),
        ops.v_slice(&lpp),
        ops.v_slice(&allp),
        ops.v_slice(&cp),
    )
}

/// Verified `#![no_std]` value-binding dependency closure check lifted from `ExportDag::audit_body`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_audit_check_closed_ops<H, S, E, O, V3, V6, S6, S3>(
    ops: &O,
    env: &E,
    evs: &[u64],
    auth: &S3,
    vb: &S3,
) -> Result<bool, OptionBDagCoreError>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    O: CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreSetOps<S6, u64>
        + CoreSetOps<S3, u32>
        + CoreSetCollectU32<S3, V3>,
{
    let mut closed = true;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= evs@.len(), decreases evs@.len() - i))]
    while i < evs.len() {
        let mut deps = ops.t_new();
        if let Err(e) = dag_cdeps_core::<H, S, E, O, V6, S6, S3>(
            ops,
            env,
            evs[i],
            false,
            &mut deps,
            10_000_000usize,
        ) {
            return Err(e);
        }
        let mut dv = ops.v_new();
        ops.t_collect_u32(&deps, &mut dv);
        let dsl = ops.v_slice(&dv);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dsl@.len(), decreases dsl@.len() - j))]
        while j < dsl.len() {
            let d = dsl[j];
            if !crate::tcb_parsers::optb_dag_env_core::dag_dep_ok(
                ops.t_contains(auth, &d),
                ops.t_contains(vb, &d),
            ) {
                closed = false;
            }
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    Ok(closed)
}
// ============================================================================
// Section 14: Direct CoreExportDag Ingest, Pinned Audit & CIC Checkpoint Engines
// ============================================================================

/// Minimal pure `#![no_std]` factory for `ExportExpr` and `RecRule` construction during NDJSON ingest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDagExprFactory<S, Ex, V6, VR> {
    fn ef_bvar(&self, v: u64) -> Ex;
    fn ef_sort(&self, l: u64) -> Ex;
    fn ef_const(&self, nm: u32, us: V6) -> Ex;
    fn ef_app(&self, f: u64, a: u64) -> Ex;
    fn ef_mdata(&self, inner: u64) -> Ex;
    fn ef_proj(&self, tn: u32, idx: u64, s: u64) -> Ex;
    fn ef_binder(
        &self,
        k: u8,
        nm: u32,
        bi: crate::tcb_parsers::option_b_dag_core::BinderInfo,
        ty: u64,
        val: u64,
        body: u64,
        nondep: bool,
    ) -> Ex;
    fn ef_lit(&self, is_str: bool, s: S) -> Ex;
    fn ef_as_ref<'a>(&self, e: &'a Ex) -> DagExprRef<'a>;
    fn ef_new_rules(&self) -> VR;
    fn ef_push_rule(&self, rs: &mut VR, ctor: u32, nfields: u64, rhs: u64);
}

/// Verified `#![no_std]` direct inductive-block membership validator against `CoreDecl` map.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_val_ind_blk_direct_ops<V3, VR, MD, VD, O>(
    ops: &O,
    decls: &MD,
    bt: &[u32],
    bm: &[u32],
) -> Result<(), OptionBDagCoreError>
where
    O: CoreVecOps<V3, u32>
        + CoreVecOps<VD, crate::dag_scc_core::IndBlockMemberDesc>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>,
{
    let mut descs = ops.v_with_cap(bm.len());
    let mut pool = ops.v_new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= bm@.len(), decreases bm@.len() - i))]
    while i < bm.len() {
        let nm = bm[i];
        let d = match ops.m_get(decls, &nm) {
            Some(x) => x,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        };
        let dr = dag_detail_as_core(ops, &d.detail);
        let ok = if matches!(dr.kind, ExportDeclKind::Ctor) {
            match ops.m_get(decls, &dr.induct) {
                Some(id) => {
                    let idr = dag_detail_as_core(ops, &id.detail);
                    matches!(idr.kind, ExportDeclKind::Ind)
                        && crate::tcb_parsers::option_b_dag_core::optb_u32_slice_contains(
                            idr.ctors, nm,
                        )
                }
                None => false,
            }
        } else {
            false
        };
        let off = ops.v_len(&pool);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dr.all@.len(), decreases dr.all@.len() - j))]
        while j < dr.all.len() {
            ops.v_push(&mut pool, dr.all[j]);
            j = j + 1usize;
        }
        ops.v_push(
            &mut descs,
            crate::tcb_parsers::optb_dag_env_core::dag_ind_mem(nm, dr, off, ok),
        );
        i = i + 1usize;
    }
    match crate::dag_scc_core::validate_ind_block_membership(
        bt,
        ops.v_slice(&descs),
        ops.v_slice(&pool),
    ) {
        Ok(()) => Ok(()),
        Err(_) => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Verified `#![no_std]` quoted JSON string span unescaper (`&[u8]` -> `S`, zero `str::from_utf8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_unesc_span_ops<S, VB, O>(
    ops: &O,
    slice: &[u8],
    qs: usize,
    qe: usize,
) -> Result<S, OptionBDagCoreError>
where
    O: CoreStrOps<S> + CoreVecOps<VB, u8>,
{
    let (a, b) = match dag_quoted_span_inner(qs, qe, slice.len()) {
        Ok(pair) => pair,
        Err(e) => return Err(e),
    };
    if a > b || b > slice.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let raw = &slice[a..b];
    if !dag_needs_json_unescape(raw) {
        return match ops.s_from_utf8(raw) {
            Some(s) => Ok(s),
            None => Err(OptionBDagCoreError::ParseInvalid),
        };
    }
    let rlen = raw.len();
    let mut buf = ops.v_with_cap(rlen);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rlen, decreases rlen - i))]
    while i < rlen {
        ops.v_push(&mut buf, 0u8);
        i = i + 1usize;
    }
    let bsl = ops.v_mut_slice(&mut buf);
    if bsl.len() < raw.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let n = match crate::tcb_parsers::option_b_dag_core::optb_unescape_json_bytes(raw, bsl) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    ops.v_truncate(&mut buf, n);
    match ops.s_from_utf8(ops.v_slice(&buf)) {
        Some(s) => Ok(s),
        None => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Verified `#![no_std]` single-record direct `ExportDag` NDJSON ingestor (`option_b_dag.rs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_ingest_direct_ops<H, S, Ex, VE, VB, MK, V3, V6, MS, ML, ME, MD, MB, S3, VR, VD, O, F>(
    ops: &O,
    fac: &F,
    ns: &mut CoreExportNameArena<S, VE, VB, MK, V3, MS>,
    lv: &mut ML,
    ex: &mut ME,
    decls: &mut MD,
    decl_order: &mut V3,
    ind_sibs: &mut MB,
    axioms: &mut S3,
    fmt_ver: &mut Option<S>,
    top_cnt: &mut usize,
    raw: &[u8],
    ln: usize,
) -> Result<bool, OptionBDagCoreError>
where
    H: CoreDagHasher,
    O: CoreStrOps<S>
        + CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry>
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
        + CoreVecOps<VD, crate::dag_scc_core::IndBlockMemberDesc>,
    F: CoreDagExprFactory<S, Ex, V6, VR>,
{
    use crate::tcb_parsers::optb_dag_env_core::{
        dag_cur_decl, dag_cur_rule, dag_decl_core, dag_decode_binder, dag_inc_cnt, dag_lvl_ingest,
        dag_req_val,
    };
    use crate::tcb_parsers::option_b_dag_core::{
        optb_parse_ndjson_line_record, verify_ind_block_header, ParsedNdjsonRecord, RawParsedExpr,
        RawParsedLevel,
    };
    let parsed = match optb_parse_ndjson_line_record(raw) {
        Ok(Some(v)) => v,
        Ok(None) => return Ok(false),
        Err(e) => return Err(e),
    };
    let (os, oe_end, rec) = parsed;
    if os > oe_end || oe_end > raw.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let slice = &raw[os..oe_end];
    match rec {
        ParsedNdjsonRecord::Meta(qs, qe) => {
            let s = match dag_unesc_span_ops::<S, VB, O>(ops, slice, qs, qe) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            *fmt_ver = Some(s);
        }
        ParsedNdjsonRecord::Name(id, pre, sp, val) => {
            let ts = match sp {
                Some((qs, qe)) => match dag_unesc_span_ops::<S, VB, O>(ops, slice, qs, qe) {
                    Ok(v) => Some(v),
                    Err(e) => return Err(e),
                },
                None => None,
            };
            if let Err(e) = ns.ingest(ops, id, pre, ts, val) {
                return Err(e);
            }
        }
        ParsedNdjsonRecord::Level(id, rl) => {
            let (ai, bd, pn) = match rl {
                RawParsedLevel::Succ(a) => (
                    match ops.m_get(lv, &a) {
                        Some(r) => Some((r.2, r.1)),
                        None => None,
                    },
                    None,
                    None,
                ),
                RawParsedLevel::Max(a, b) | RawParsedLevel::IMax(a, b) => (
                    match ops.m_get(lv, &a) {
                        Some(r) => Some((r.2, r.1)),
                        None => None,
                    },
                    match ops.m_get(lv, &b) {
                        Some(r) => Some(r.1),
                        None => None,
                    },
                    None,
                ),
                RawParsedLevel::Param(n) => (None, None, ns.get_by_export_id(ops, n)),
            };
            let (l, n, h) = match dag_lvl_ingest(
                id,
                rl,
                ai,
                bd,
                pn,
                ops.m_contains(lv, &id),
                ops.v_slice(&ns.entries),
                ops.v_slice(&ns.str_buf),
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            ops.m_insert(lv, id, (l, h, n));
        }
        ParsedNdjsonRecord::Expr(id, re) => {
            let e = match re {
                RawParsedExpr::BVar(v) => fac.ef_bvar(v),
                RawParsedExpr::Sort(l) => fac.ef_sort(l),
                RawParsedExpr::Const(n, s_i, e_i) => {
                    let nm = match ns.get_by_export_id(ops, n) {
                        Some(x) => x,
                        None => return Err(OptionBDagCoreError::ParseInvalid),
                    };
                    if s_i > e_i || e_i > slice.len() {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let mut us = ops.v_new();
                    let mut sink = CoreOpsU64Sink { ops, out: &mut us };
                    if let Err(err) = dag_parse_u64_array_core(&slice[s_i..e_i], ln, &mut sink) {
                        return Err(err);
                    }
                    fac.ef_const(nm, us)
                }
                RawParsedExpr::App(f, a) => fac.ef_app(f, a),
                RawParsedExpr::MData(inner) => fac.ef_mdata(inner),
                RawParsedExpr::Proj(tn, idx, se) => {
                    let tnm = match ns.get_by_export_id(ops, tn) {
                        Some(x) => x,
                        None => return Err(OptionBDagCoreError::ParseInvalid),
                    };
                    fac.ef_proj(tnm, idx, se)
                }
                RawParsedExpr::Binder(bk, b) => {
                    let bnm = match b.name {
                        Some(x) => ns.get_by_export_id(ops, x),
                        None => None,
                    };
                    let (k, n, bi, ty, val, body, nondep) = match dag_decode_binder(bk, &b, bnm) {
                        Ok(v) => v,
                        Err(err) => return Err(err),
                    };
                    fac.ef_binder(k, n, bi, ty, val, body, nondep)
                }
                RawParsedExpr::Lit(is_s, qs, qe) => {
                    let sv = match dag_unesc_span_ops::<S, VB, O>(ops, slice, qs, qe) {
                        Ok(v) => v,
                        Err(err) => return Err(err),
                    };
                    fac.ef_lit(is_s, sv)
                }
            };
            let dig = match dag_hash_expr_direct_ops::<H, S, Ex, VE, VB, MK, V3, MS, ML, ME, O>(
                ops,
                ns,
                lv,
                ex,
                id,
                fac.ef_as_ref(&e),
            ) {
                Ok(d) => d,
                Err(err) => return Err(err),
            };
            if !ops.m_insert_fresh(ex, id, (e, dig)) {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
        }
        ParsedNdjsonRecord::Decl(kind, obj) => {
            let nm = match dag_build_direct_decl_ops::<S, Ex, VE, VB, MK, V3, V6, MS, MD, VR, O, F>(
                ops, fac, ns, decls, decl_order, slice, ln, kind, obj,
            ) {
                Ok(n) => n,
                Err(e) => return Err(e),
            };
            if matches!(kind, ExportDeclKind::Axiom) {
                let _ = ops.t_insert(axioms, nm);
            }
            *top_cnt = match dag_inc_cnt(*top_cnt) {
                Ok(c) => c,
                Err(e) => return Err(e),
            };
        }
        ParsedNdjsonRecord::IndBlock(is_unsafe, spans) => {
            if let Err(e) = verify_ind_block_header(is_unsafe) {
                return Err(e);
            }
            let mut bt = ops.v_new();
            let mut bm = ops.v_new();
            let kinds = [
                ExportDeclKind::Ind,
                ExportDeclKind::Ctor,
                ExportDeclKind::Rec,
            ];
            let mut ki: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ki <= 3usize, decreases 3usize - ki))]
            while ki < 3usize {
                let kind = kinds[ki];
                if let Some((a, b)) = spans[ki] {
                    if a > b || b > slice.len() {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let sub = &slice[a..b];
                    let mut c = crate::tcb_parsers::option_b_dag_core::JsonCursorCore::new(sub, ln);
                    if c.pos > c.bytes.len() {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let mut st = false;
                    let mut fuel = sub.len().saturating_add(1usize);
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant c.pos <= c.bytes@.len(), decreases fuel))]
                    while fuel > 0usize {
                        fuel = fuel - 1usize;
                        match dag_cur_decl(&mut c, &mut st, 2usize) {
                            Ok(Some(obj)) => {
                                let nm = match dag_build_direct_decl_ops::<
                                    S,
                                    Ex,
                                    VE,
                                    VB,
                                    MK,
                                    V3,
                                    V6,
                                    MS,
                                    MD,
                                    VR,
                                    O,
                                    F,
                                >(
                                    ops, fac, ns, decls, decl_order, sub, ln, kind, obj
                                ) {
                                    Ok(n) => n,
                                    Err(e) => return Err(e),
                                };
                                if matches!(kind, ExportDeclKind::Ind) {
                                    ops.v_push(&mut bt, nm);
                                }
                                ops.v_push(&mut bm, nm);
                            }
                            Ok(None) => break,
                            Err(e) => return Err(e),
                        }
                    }
                }
                ki = ki + 1usize;
            }
            if let Err(e) = dag_val_ind_blk_direct_ops::<V3, VR, MD, VD, O>(
                ops,
                decls,
                ops.v_slice(&bt),
                ops.v_slice(&bm),
            ) {
                return Err(e);
            }
            let btsl = ops.v_slice(&bt);
            let mut ti: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ti <= btsl@.len(), decreases btsl@.len() - ti))]
            while ti < btsl.len() {
                ops.m_insert(ind_sibs, btsl[ti], ops.v_clone_u32(&bm));
                ti = ti + 1usize;
            }
            *top_cnt = match dag_inc_cnt(*top_cnt) {
                Ok(c) => c,
                Err(e) => return Err(e),
            };
        }
    }
    let _ = (dag_cur_rule, dag_decl_core, dag_req_val);
    Ok(true)
}

/// Verified `#![no_std]` direct expression Merkle hash during NDJSON ingest (no `Ih` wrapper!).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_hash_expr_direct_ops<H, S, Ex, VE, VB, MK, V3, MS, ML, ME, O>(
    ops: &O,
    ns: &CoreExportNameArena<S, VE, VB, MK, V3, MS>,
    lv: &ML,
    ex: &ME,
    id: u64,
    er: DagExprRef<'_>,
) -> Result<[u8; 32], OptionBDagCoreError>
where
    H: CoreDagHasher,
    O: CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry>
        + CoreVecOps<VB, u8>
        + CoreMapOps<ML, u64, (ExportLevel, [u8; 32], u32)>
        + CoreMapOps<ME, u64, (Ex, [u8; 32])>,
{
    use crate::tcb_parsers::optb_dag_env_core::{dag_expr_hash_core, dag_ref_dig};
    let d0 = match er {
        DagExprRef::Sort(l) => match dag_ref_dig(
            0u64,
            l,
            match ops.m_get(lv, &l) {
                Some(r) => Some(r.1),
                None => None,
            },
        ) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        DagExprRef::Bin(_, a, _) | DagExprRef::Let(a, _, _) | DagExprRef::MData(a) => {
            match dag_ref_dig(
                id,
                a,
                match ops.m_get(ex, &a) {
                    Some(r) => Some(r.1),
                    None => None,
                },
            ) {
                Ok(d) => d,
                Err(e) => return Err(e),
            }
        }
        _ => [0u8; 32],
    };
    let d1 = match er {
        DagExprRef::Bin(_, _, b) | DagExprRef::Let(_, b, _) => match dag_ref_dig(
            id,
            b,
            match ops.m_get(ex, &b) {
                Some(r) => Some(r.1),
                None => None,
            },
        ) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        _ => [0u8; 32],
    };
    let d2 = match er {
        DagExprRef::Let(_, _, c) => match dag_ref_dig(
            id,
            c,
            match ops.m_get(ex, &c) {
                Some(r) => Some(r.1),
                None => None,
            },
        ) {
            Ok(d) => d,
            Err(e) => return Err(e),
        },
        _ => [0u8; 32],
    };
    if let Some(d) = dag_expr_hash_core(er, &d0, &d1, &d2) {
        return Ok(d);
    }
    match er {
        DagExprRef::Const(n, us) => {
            let (tb, tn) =
                crate::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag(false);
            let mut h = H::h_raw(&tb[0..tn]);
            let nw = ns.wire_vec(ops, n);
            h.h_bytes(ops.v_slice(&nw));
            h.h_u64(us.len() as u64);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= us@.len(), decreases us@.len() - i))]
            while i < us.len() {
                let u = us[i];
                let ld = match dag_ref_dig(
                    0u64,
                    u,
                    match ops.m_get(lv, &u) {
                        Some(r) => Some(r.1),
                        None => None,
                    },
                ) {
                    Ok(d) => d,
                    Err(e) => return Err(e),
                };
                h.h_bytes(&ld);
                i = i + 1usize;
            }
            Ok(h.h_fin())
        }
        DagExprRef::Proj(tn_id, idx, sv) => {
            let (tb, tn) = crate::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag(true);
            let mut h = H::h_raw(&tb[0..tn]);
            let nw = ns.wire_vec(ops, tn_id);
            h.h_bytes(ops.v_slice(&nw));
            h.h_u64(idx);
            let sd = match dag_ref_dig(
                id,
                sv,
                match ops.m_get(ex, &sv) {
                    Some(r) => Some(r.1),
                    None => None,
                },
            ) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            h.h_bytes(&sd);
            Ok(h.h_fin())
        }
        _ => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Helper: resolve a JSON array of export name IDs directly against [`CoreExportNameArena`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_resolve_span_arena_ops<S, VE, VB, MK, V3, V6, MS, O>(
    ops: &O,
    ns: &CoreExportNameArena<S, VE, VB, MK, V3, MS>,
    tr_bytes: &[u8],
    sp: Option<(usize, usize)>,
    ln: usize,
) -> Result<V3, OptionBDagCoreError>
where
    O: CoreVecOps<V3, u32> + CoreVecOps<V6, u64> + CoreMapOps<MS, u64, u32>,
{
    let mut out = ops.v_new();
    let (s, e) = match sp {
        Some(pair) => pair,
        None => return Ok(out),
    };
    if s > e || e > tr_bytes.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut ids = ops.v_new();
    let mut sink = CoreOpsU64Sink { ops, out: &mut ids };
    if let Err(err) = dag_parse_u64_array_core(&tr_bytes[s..e], ln, &mut sink) {
        return Err(err);
    }
    let isl = ops.v_slice(&ids);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= isl@.len(), decreases isl@.len() - i))]
    while i < isl.len() {
        match ns.get_by_export_id(ops, isl[i]) {
            Some(nid) => ops.v_push(&mut out, nid),
            None => return Err(OptionBDagCoreError::ParseInvalid),
        }
        i = i + 1usize;
    }
    Ok(out)
}

/// Verified `#![no_std]` direct declaration builder constructing [`CoreDecl`] + [`CoreDeclDetail`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_build_direct_decl_ops<S, Ex, VE, VB, MK, V3, V6, MS, MD, VR, O, F>(
    ops: &O,
    fac: &F,
    ns: &CoreExportNameArena<S, VE, VB, MK, V3, MS>,
    decls: &mut MD,
    decl_order: &mut V3,
    tr_bytes: &[u8],
    ln: usize,
    kind: ExportDeclKind,
    obj: crate::tcb_parsers::option_b_dag_core::ParsedDeclObj,
) -> Result<u32, OptionBDagCoreError>
where
    O: CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreMapOps<MS, u64, u32>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR>>>,
    F: CoreDagExprFactory<S, Ex, V6, VR>,
{
    let lp_sp = match obj.lp_span {
        Some(x) => x,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    let level_params = match dag_resolve_span_arena_ops::<S, VE, VB, MK, V3, V6, MS, O>(
        ops,
        ns,
        tr_bytes,
        Some(lp_sp),
        ln,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let sc = obj.scalars;
    let value_expr = if crate::tcb_parsers::optb_dag_env_core::dag_req_val(kind) {
        sc.ids[2]
    } else {
        None
    };
    let nm = match sc.ids[0] {
        Some(id) => match ns.get_by_export_id(ops, id) {
            Some(n) => Some(n),
            None => return Err(OptionBDagCoreError::ParseInvalid),
        },
        None => None,
    };
    let dup = match nm {
        Some(n) => ops.m_contains(decls, &n),
        None => false,
    };
    let (name, type_expr, hints, quot_kind, ind_id) =
        match crate::tcb_parsers::optb_dag_env_core::dag_decl_core(
            kind,
            &sc,
            nm,
            value_expr.is_some(),
            dup,
            ops.v_slice(&level_params),
        ) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let mut rules = fac.ef_new_rules();
    if let Some((rs, re)) = obj.rules_span {
        if rs > re || re > tr_bytes.len() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
        let rsl = &tr_bytes[rs..re];
        let mut c = crate::tcb_parsers::option_b_dag_core::JsonCursorCore::new(rsl, ln);
        if c.pos > c.bytes.len() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
        let mut st = false;
        let mut fuel = rsl.len().saturating_add(1usize);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant c.pos <= c.bytes@.len(), decreases fuel))]
        while fuel > 0usize {
            fuel = fuel - 1usize;
            match crate::tcb_parsers::optb_dag_env_core::dag_cur_rule(&mut c, &mut st, 2usize) {
                Ok(Some((r1, nfields, rhs))) => match ns.get_by_export_id(ops, r1) {
                    Some(cn) => fac.ef_push_rule(&mut rules, cn, nfields, rhs),
                    None => return Err(OptionBDagCoreError::ParseInvalid),
                },
                Ok(None) => break,
                Err(e) => return Err(e),
            }
        }
    }
    let all = match dag_resolve_span_arena_ops::<S, VE, VB, MK, V3, V6, MS, O>(
        ops,
        ns,
        tr_bytes,
        obj.all_span,
        ln,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let detail = match kind {
        ExportDeclKind::Axiom => CoreDeclDetail::Axiom,
        ExportDeclKind::Def => CoreDeclDetail::Def { hints },
        ExportDeclKind::Thm => CoreDeclDetail::Thm,
        ExportDeclKind::Opaque => CoreDeclDetail::Opaque,
        ExportDeclKind::Quot => CoreDeclDetail::Quot { quot_kind },
        ExportDeclKind::Ind => {
            let ctors = match dag_resolve_span_arena_ops::<S, VE, VB, MK, V3, V6, MS, O>(
                ops,
                ns,
                tr_bytes,
                obj.ctors_span,
                ln,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            CoreDeclDetail::Ind {
                num_params: sc.nums[0usize],
                num_indices: sc.nums[1usize],
                all,
                ctors,
                is_rec: sc.bools[1usize],
                is_reflexive: sc.bools[2usize],
                num_nested: sc.nums[5usize],
            }
        }
        ExportDeclKind::Ctor => {
            let induct = match ns.get_by_export_id(ops, ind_id) {
                Some(n) => n,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            CoreDeclDetail::Ctor {
                induct,
                cidx: sc.nums[6usize],
                num_params: sc.nums[0usize],
                num_fields: sc.nums[2usize],
            }
        }
        ExportDeclKind::Rec => CoreDeclDetail::Rec {
            all,
            num_params: sc.nums[0usize],
            num_indices: sc.nums[1usize],
            num_motives: sc.nums[3usize],
            num_minors: sc.nums[4usize],
            rules,
            k: sc.bools[3usize],
        },
    };
    ops.m_insert(
        decls,
        name,
        CoreDecl {
            name,
            kind,
            level_params,
            type_expr,
            value_expr,
            detail,
        },
    );
    ops.v_push(decl_order, name);
    Ok(name)
}

/// Verified `#![no_std]` full direct NDJSON parser minting [`VerifiedDagBuilderWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_parse_ndjson_direct_ops<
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
    ops: &O,
    fac: &F,
    ns: &mut CoreExportNameArena<S, VE, VB, MK, V3, MS>,
    lv: &mut ML,
    ex: &mut ME,
    decls: &mut MD,
    decl_order: &mut V3,
    ind_sibs: &mut MB,
    axioms: &mut S3,
    fmt_ver: &mut Option<S>,
    top_cnt: &mut usize,
    raw: &[u8],
    max_bytes: usize,
) -> Result<VerifiedDagBuilderWitness, OptionBDagCoreError>
where
    H: CoreDagHasher,
    O: CoreStrOps<S>
        + CoreVecOps<VE, crate::tcb_parsers::optb_dag_env_core::DagNameEntry>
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
        + CoreVecOps<VD, crate::dag_scc_core::IndBlockMemberDesc>,
    F: CoreDagExprFactory<S, Ex, V6, VR>,
{
    if let Err(e) =
        crate::tcb_parsers::option_b_dag_core::check_export_raw_len(raw.len(), max_bytes)
    {
        return Err(e);
    }
    let mut n: usize = 0usize;
    let mut pos: usize = 0usize;
    let mut ln: usize = 1usize;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos <= raw@.len(),
        decreases raw@.len() - pos + (if done { 0usize } else { 1usize }),
    ))]
    while !done {
        let mut end = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant pos <= end && end <= raw@.len(),
            decreases raw@.len() - end,
        ))]
        while end < raw.len() && raw[end] != 0x0au8 {
            end = end + 1usize;
        }
        match dag_ingest_direct_ops::<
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
            ops,
            fac,
            ns,
            lv,
            ex,
            decls,
            decl_order,
            ind_sibs,
            axioms,
            fmt_ver,
            top_cnt,
            &raw[pos..end],
            ln,
        ) {
            Ok(true) => n = n.saturating_add(1usize),
            Ok(false) => {}
            Err(e) => return Err(e),
        }
        ln = ln.saturating_add(1usize);
        if end < raw.len() {
            pos = end + 1usize;
        } else {
            done = true;
        }
    }
    let counts = [
        ops.v_len(&ns.entries),
        ops.m_len(lv),
        ops.m_len(ex),
        ops.m_len(decls),
        *top_cnt,
    ];
    let dig = crate::blake3_core::blake3_hash_256(raw);
    dag_verify_builder_final(n > 0usize, counts, raw.len(), max_bytes, dig, n, true)
}

/// Verified `#![no_std]` CIC `unfold_hint` lookup lifted from `lean_kernel_nostd::KC::unfold_hint`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_unfold_hint_lookup_ops<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    node_tag: CicExprTag,
    const_nm: u32,
) -> Option<crate::lean_kernel_whnf_core::CoreReducibilityHint> {
    let h_opt = match env.env_dc_meta(const_nm) {
        Some((_, _, _, _, dr)) if matches!(dr.kind, ExportDeclKind::Def) => dr.hints,
        _ => None,
    };
    cic_env_unfold_hint_for_node(node_tag, h_opt)
}

/// Host trait for verified base-checkpoint declaration checking loop (`checkpoint_base_dag_with_mode`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBaseCheckHost<Err> {
    fn bc_check_decl(&mut self, nm: u32) -> Result<u8, Err>;
    fn bc_map_exec_err(&self, e: CicExecCoreError) -> Err;
}

/// Single-line alias for `cic_env_checkpoint_decls_ops` summary counts `(bmask, ct, cd)`.
pub type CoreBaseDeclTotals = (u8, usize, usize);

/// Verified `#![no_std]` base-checkpoint declaration loop lifted from `checkpoint_base_dag_with_mode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cic_env_checkpoint_decls_ops<H, S, E, Ch, O, VO, V3, S3, SS, MX, MB, Err>(
    ops: &O,
    env: &E,
    ch: &mut Ch,
    topo: &VO,
    vids: &mut S3,
    bn: &mut SS,
    xnm: &mut MX,
    bam: &mut MB,
) -> Result<CoreBaseDeclTotals, Err>
where
    H: CoreDagHasher,
    E: CoreDagEnvHost<H, S>,
    Ch: CoreBaseCheckHost<Err>,
    O: CoreStrOps<S>
        + CoreVecOps<VO, V3>
        + CoreVecOps<V3, u32>
        + CoreSetOps<S3, u32>
        + CoreSetOps<SS, S>
        + CoreMapOps<MX, S, u32>
        + CoreMapOps<MB, u32, u8>,
{
    let mut bmask: u8 = 0u8;
    let mut ct: usize = 0usize;
    let mut cd: usize = 0usize;
    let tsl = ops.v_slice(topo);
    let mut bi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant bi <= tsl@.len(), decreases tsl@.len() - bi))]
    while bi < tsl.len() {
        let blk = ops.v_slice(&tsl[bi]);
        let mut di: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= blk@.len(), decreases blk@.len() - di))]
        while di < blk.len() {
            let nm = blk[di];
            let (kind, te, ve, lps, _) = match env.env_dc_meta(nm) {
                Some(m) => m,
                None => return Err(ch.bc_map_exec_err(CicExecCoreError::UnknownConst)),
            };
            let (nct, ncd) = match cic_env_check_base_decl_step(nm, lps, te, ve, kind, ct, cd) {
                Ok(pair) => pair,
                Err(e) => return Err(ch.bc_map_exec_err(e)),
            };
            ct = nct;
            cd = ncd;
            let ab = match ch.bc_check_decl(nm) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            bmask = bmask | ab;
            ops.m_insert(bam, nm, ab);
            let _ = ops.t_insert(vids, nm);
            let s0 = env.env_dp(nm);
            if env.env_lk(ops.s_as_str(&s0)).is_none() {
                ops.m_insert(xnm, ops.s_clone(&s0), nm);
            }
            let _ = ops.t_insert(bn, s0);
            let mut li: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant li <= lps@.len(), decreases lps@.len() - li))]
            while li < lps.len() {
                let id = lps[li];
                let ls = env.env_dp(id);
                if env.env_lk(ops.s_as_str(&ls)).is_none() {
                    ops.m_insert(xnm, ls, id);
                }
                li = li + 1usize;
            }
            di = di + 1usize;
        }
        bi = bi + 1usize;
    }
    Ok((bmask, ct, cd))
}

/// Single-line alias for `dag_resolve_mono_env_ops`.
pub type CoreMonoDeclRef = (u32, u64, u64);

/// Verified `#![no_std]` monomorphic declaration resolver lifted from `option_b_dag::res_mono`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_resolve_mono_env_ops<H: CoreDagHasher, S, E: CoreDagEnvHost<H, S>>(
    env: &E,
    nm: &str,
    expected_kind: ExportDeclKind,
) -> Option<CoreMonoDeclRef> {
    let key = match env.env_lk(nm) {
        Some(k) => k,
        None => return None,
    };
    let (kind, te, ve, lps, _) = match env.env_dc_meta(key) {
        Some(m) => m,
        None => return None,
    };
    match dag_resolve_mono_val(kind, expected_kind, lps, ve) {
        Ok(v) => Some((key, te, v)),
        Err(_) => None,
    }
}
