//! Verus-verified Pure `#![no_std]` Zero-Dependency Option B DAG Table/Shape
//! Admission & Witness Envelope Framing/Custody Core (`optb_dag_env_core`).
//!
//! Shifts remaining pure invariants from `noble-verify-core::option_b_dag` and
//! `noble-verify-core::witness_envelope` into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses:
//!   - [`VerifiedDagExprTableWitness`] (minted ONLY by [`dag_verify_expr_table_final`])
//!   - [`VerifiedDagTheoremShapeWitness`] (minted ONLY by
//!     [`dag_verify_theorem_shape_and_closure`], requiring `&VerifiedDagExprTableWitness`)
//!   - [`VerifiedWitnessEnvelopeWitness`] (minted ONLY by
//!     [`env_verify_witness_envelope_custody`])
//! - Pure NDJSON expr/level/name/decl record decoding, table-bounds/index-acyclicity
//!   validation, inductive block member classification, and pinned-axiom classification.
//! - Structural theorem-statement AST & universe-level matching, bounded `MData`
//!   unwrapping, expression child packing, declaration Merkle/detail encoding, and
//!   monomorphic declaration resolution.
//! - Witness-envelope v1 framing, slot-location key classification, strict RFC 8259
//!   JSON preflight/token/integer/escaping primitives, custody admission, and
//!   witness-gated BLAKE3 domain-separated digest computation.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]`, zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
use crate::blake3_core::Blake3CoreHasher;
use crate::dag_scc_core::{IndBlockMemberDesc, IndBlockMemberKind};
use crate::lean_kernel_ind_core::{verify_pinned_nested_decl_digests, PinnedNestedDeclKind};
use crate::tcb_parsers::export_dag_parse_core::{
    check_export_id_insert, check_export_json_depth, check_parent_ref_strictly_prior,
    validate_export_str_segment,
};
use crate::tcb_parsers::option_b_dag_core::{
    check_export_expr_depth, check_export_raw_len, classify_pinned_lean_syntax_decl,
    optb_be_nat_view, optb_bytes_eq, optb_classify_axiom_pin, optb_cmp_seg_elem,
    optb_digest32_nonzero, optb_encode_ctor_nums, optb_encode_detail_leaf, optb_encode_detail_tag,
    optb_encode_ind_head, optb_encode_ind_tail, optb_encode_level_param_prefix,
    optb_encode_name_seg_header, optb_encode_rec_scalars, optb_hash_expr_bin, optb_hash_expr_bvar,
    optb_hash_expr_let, optb_hash_expr_lit, optb_hash_expr_sort, optb_hash_level_binary,
    optb_hash_level_succ, optb_hash_level_zero, optb_ind_member_desc, optb_u32_slice_contains,
    optb_u64_le_bytes, verify_base_closure_audit, verify_ctor_parent_cross,
    verify_decl_audit_header, verify_decl_checked, verify_decl_scalars_admission,
    verify_decoded_artifact_bytes_match, verify_export_dag_meta_record,
    verify_export_dag_ref_acyclic, verify_ind_ctor_cross, verify_ind_sib_cross,
    verify_pinned_base_decl_digest, verify_rec_parent_cross, BeNodeView, BinderInfo, DeclHashMode,
    ExportDeclKind, ExportLevel, JsonCursorCore, OptionBDagCoreError, ParsedBinderObj,
    ParsedDeclObj, ParsedDeclScalars, QuotKind, RawParsedLevel, ReducibilityHint,
    VerifiedBaseClosureAuditWitness, MAX_OPTB_MDATA_HOPS,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::option_b_dag_core::{
    spec_audit_witness_axiom_mask, spec_audit_witness_base_decls, spec_audit_witness_closure,
    spec_audit_witness_decl_count, spec_audit_witness_top_decls, spec_audit_witness_val_defs,
    spec_digest32_nonzero, spec_export_decl_kind_requires_value, spec_export_decl_kind_tag,
    MAX_NOSTD_EXPR_DEPTH, OPTB_PERMITTED_AXIOM_MASK_MAX,
};
use crate::tcb_parsers::strict_json_core::{
    check_json_depth, parse_strict_u64_decimal, validate_strict_json_document, StrictJsonCoreError,
};

// ============================================================================
// Section 1: Constants, Error Codes & Core POD Types
// ============================================================================

/// Schema version tag for Noble Witness Envelope v1.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_ENVELOPE_SCHEMA_V1: &'static str = "noble-witness-envelope/v1";

/// Schema version tag bytes for Noble Witness Envelope v1.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_ENVELOPE_SCHEMA_V1_BYTES: [u8; 25] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x77u8, 0x69u8, 0x74u8, 0x6eu8, 0x65u8, 0x73u8,
    0x73u8, 0x2du8, 0x65u8, 0x6eu8, 0x76u8, 0x65u8, 0x6cu8, 0x6fu8, 0x70u8, 0x65u8, 0x2fu8, 0x76u8,
    0x31u8,
];

/// Domain separator for Noble Witness Envelope v1 BLAKE3 digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_ENVELOPE_DIGEST_DOMAIN: &'static str = "noble-witness-envelope-digest/v1";

/// Domain separator bytes for Noble Witness Envelope v1 BLAKE3 digests (`NUL`-terminated).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_ENVELOPE_DIGEST_DOMAIN_NUL: [u8; 33] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x77u8, 0x69u8, 0x74u8, 0x6eu8, 0x65u8, 0x73u8,
    0x73u8, 0x2du8, 0x65u8, 0x6eu8, 0x76u8, 0x65u8, 0x6cu8, 0x6fu8, 0x70u8, 0x65u8, 0x2du8, 0x64u8,
    0x69u8, 0x67u8, 0x65u8, 0x73u8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8,
];

/// Maximum container nesting depth for strict JSON documents (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_STRICT_JSON_DEPTH: usize = 32usize;

/// Required hex character length for callee artifact BLAKE3 hex strings (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_CALLEE_HEX_LEN: usize = 64usize;

/// Error code for unsupported witness envelope schema version.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WITNESS_UNSUPPORTED_VERSION: &'static str = "E_WITNESS_UNSUPPORTED_VERSION";

/// Error code for duplicate JSON key in witness envelope.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WITNESS_DUPLICATE_FIELD: &'static str = "E_WITNESS_DUPLICATE_FIELD";

/// Error code for unknown JSON field in witness envelope.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WITNESS_UNKNOWN_FIELD: &'static str = "E_WITNESS_UNKNOWN_FIELD";

/// Error code for missing required JSON field in witness envelope.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WITNESS_MISSING_FIELD: &'static str = "E_WITNESS_MISSING_FIELD";

/// Error code for invalid field value in witness envelope.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WITNESS_INVALID_VALUE: &'static str = "E_WITNESS_INVALID_VALUE";

/// Allowed keys for `SlotLocationKind::Reg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_SLOT_KEYS_REG: [&'static str; 3] = ["slot", "kind", "reg"];

/// Allowed keys for `SlotLocationKind::Stack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_SLOT_KEYS_STACK: [&'static str; 3] = ["slot", "kind", "rbp_offset"];

/// Allowed keys for `SlotLocationKind::Const`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_SLOT_KEYS_CONST: [&'static str; 3] = ["slot", "kind", "value"];

/// Allowed keys for `SlotLocationKind::Folded` and `SlotLocationKind::Dead`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WITNESS_SLOT_KEYS_UNIT: [&'static str; 2] = ["slot", "kind"];

/// Prefix marker for duplicate-key diagnostics emitted by `NdjsonCursor`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DUP_KEY_PREFIX: [u8; 33] = [
    0x44u8, 0x75u8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x61u8, 0x74u8, 0x65u8, 0x4bu8, 0x65u8, 0x79u8,
    0x3au8, 0x20u8, 0x64u8, 0x75u8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x61u8, 0x74u8, 0x65u8, 0x20u8,
    0x4au8, 0x53u8, 0x4fu8, 0x4eu8, 0x20u8, 0x6bu8, 0x65u8, 0x79u8, 0x20u8,
];

/// Domain prefix bytes for inductive sibling hashing (`"ind-sib:"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_IND_SIB_PREFIX: [u8; 8] = [
    0x69u8, 0x6eu8, 0x64u8, 0x2du8, 0x73u8, 0x69u8, 0x62u8, 0x3au8,
];

/// Minimum name count in an initialized `ExportDag` table (root anonymous name `0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_MIN_NAME_COUNT: usize = 1usize;

/// Minimum level count in an initialized `ExportDag` table (level `0 = Zero`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_MIN_LEVEL_COUNT: usize = 1usize;

/// Minimum slack before growing the byte-list evaluator task stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BE_TASK_SLACK: usize = 8usize;

/// Minimum slack before growing the byte-list evaluator let-env stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BE_LET_SLACK: usize = 4usize;

/// Incremental growth chunk for byte-list evaluator stacks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BE_STACK_GROW: usize = 64usize;

/// Closed fail-closed error enum for witness envelope validation & framing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessEnvCoreError {
    UnsupportedVersion,
    DuplicateField,
    UnknownField,
    MissingField,
    InvalidValue,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WitnessEnvCoreError {
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            match self {
                WitnessEnvCoreError::UnsupportedVersion => res == E_WITNESS_UNSUPPORTED_VERSION,
                WitnessEnvCoreError::DuplicateField => res == E_WITNESS_DUPLICATE_FIELD,
                WitnessEnvCoreError::UnknownField => res == E_WITNESS_UNKNOWN_FIELD,
                WitnessEnvCoreError::MissingField => res == E_WITNESS_MISSING_FIELD,
                WitnessEnvCoreError::InvalidValue => res == E_WITNESS_INVALID_VALUE,
            }
    ))]
    pub const fn error_code(self) -> &'static str {
        match self {
            WitnessEnvCoreError::UnsupportedVersion => E_WITNESS_UNSUPPORTED_VERSION,
            WitnessEnvCoreError::DuplicateField => E_WITNESS_DUPLICATE_FIELD,
            WitnessEnvCoreError::UnknownField => E_WITNESS_UNKNOWN_FIELD,
            WitnessEnvCoreError::MissingField => E_WITNESS_MISSING_FIELD,
            WitnessEnvCoreError::InvalidValue => E_WITNESS_INVALID_VALUE,
        }
    }
}

/// Closed tag enum for `SlotLocationKind` wire discriminants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotLocationTag {
    Reg,
    Stack,
    Const,
    Folded,
    Dead,
}

/// Closed error class for strict JSON parsing in `mini_json`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrictJsonErrClass {
    Syntax,
    Overflow,
    Depth,
    Duplicate,
}

/// Closed start-token class for strict JSON value dispatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrictJsonStartTag {
    Object,
    Array,
    Str,
    Bool,
    Null,
    Int,
}

/// Closed action for name insertion into `ExportNameArena`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagNameInsertAction {
    PushDense,
    InsertSparse,
}

/// Closed ingestion plan for a single `RawParsedLevel` record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagLevelIngestPlan {
    Ready {
        level: ExportLevel,
        nat_val: u32,
        digest: [u8; 32],
    },
    NeedParamHash {
        name_id: u32,
    },
}

/// Closed tag enum for `ExportExpr` variants (zero-alloc POD mirror).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagExprTag {
    BVar,
    Sort,
    Const,
    App,
    Lam,
    ForallE,
    LetE,
    NatVal,
    StrVal,
    Proj,
    MData,
}

/// Closed tag enum for `OptionBNoStdExprAst` variants (zero-alloc POD mirror).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAstTag {
    BVar,
    Sort,
    Const,
    ConstLevels,
    App,
    Lam,
    ForallE,
    LetE,
    Proj,
    NatVal,
    StrVal,
}

/// Closed tag enum for `OptionBNoStdLevelAst` variants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagLevelAstTag {
    Zero,
    Succ,
    Max,
    IMax,
    Param,
}

/// Closed structural matching step result for universe levels.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagLevelMatchAction {
    Matched,
    RecurseOne(u64, usize),
    RecurseTwo(u64, u64, usize),
    Mismatch,
}

/// Closed structural matching step result for `ExportExpr` vs `OptionBNoStdExprAst`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAstMatchAction {
    Matched,
    CheckOne(u64, usize),
    CheckPair(u64, u64, usize),
    CheckTriple(u64, u64, u64, usize),
    CheckConstLevels,
    Mismatch,
}

/// Closed 3-way classification for pinned-axiom checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAxiomCheckOutcome {
    Admitted(u8),
    Forbidden,
    ForgedDigest,
}

/// Pure `#![no_std]` recursor rule POD entry shared by `ExportRecRule` and `DeltaRecRule`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecRule<E> {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: E,
}

/// Flattened POD row for batch Verus declaration + inductive/ctor/rec cross-checking.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagDeclAuditRow {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub in_protected_ns: bool,
    pub is_authorized: bool,
    pub has_value: bool,
    pub is_pinned_nested: bool,
    pub quot_kind: Option<QuotKind>,
    pub quot_name_ok: bool,
    pub lp_start: usize,
    pub lp_len: usize,
    pub num_params: u64,
    pub num_nested: u64,
    pub num_fields: u64,
    pub cidx: u64,
    pub induct_name: u32,
    pub all_start: usize,
    pub all_len: usize,
    pub ctors_start: usize,
    pub ctors_len: usize,
    pub rules_ok: bool,
}

/// Flat `#![no_std]` name-arena entry pointing into a shared UTF-8 byte pool.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagNameEntry {
    pub parent: u32,
    pub is_str: bool,
    pub str_off: usize,
    pub str_len: usize,
    pub num: u64,
}

/// Combined head + tail detail byte buffer produced by [`dag_encode_detail_bytes`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagDetailBytes {
    pub head: [u8; 48],
    pub head_len: usize,
    pub tail: [u8; 33],
    pub tail_len: usize,
    pub names_first: bool,
}

/// Closed decoded token emitted by [`StrictJsonScanner::next_tok`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrictJsonTok {
    Obj(usize),
    Arr(usize),
    Str(usize, usize),
    Int(usize, usize),
    Bool(bool),
    Null,
}

/// Pure `#![no_std]` Verus-verified strict RFC 8259 JSON scanner backing `mini_json`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct StrictJsonScanner<'a> {
    pub cur: JsonCursorCore<'a>,
    pub max_depth: usize,
    pub preflight_dup: bool,
}

impl<'a> StrictJsonScanner<'a> {
    /// Validate strict RFC 8259 JSON preflight and initialize scanner at byte 0.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(bytes: &'a [u8], max_depth: usize) -> Result<Self, StrictJsonErrClass> {
        if max_depth > MAX_STRICT_JSON_DEPTH {
            return Err(StrictJsonErrClass::Depth);
        }
        let preflight_dup = match env_validate_strict_json_preflight(bytes, max_depth) {
            Ok(d) => d,
            Err(e) => return Err(e),
        };
        Ok(Self {
            cur: JsonCursorCore::new(bytes, 1usize),
            max_depth,
            preflight_dup,
        })
    }

    /// Skip whitespace, classify next value start token, and check container depth.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
            old(self).max_depth <= MAX_STRICT_JSON_DEPTH,
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn start_value(
        &mut self,
        depth: usize,
    ) -> Result<(StrictJsonStartTag, usize), StrictJsonErrClass> {
        self.cur.skip_ws();
        env_classify_json_start(self.cur.peek(), depth, self.max_depth)
    }

    /// Open `{` or `[` container; returns `Ok(true)` if immediately closed (`{}` or `[]`).
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn open_delim(&mut self, op: u8, cl: u8, depth: usize) -> Result<bool, StrictJsonErrClass> {
        match dag_cursor_open_delim(&mut self.cur, op, cl, depth) {
            Ok(v) => Ok(v),
            Err(OptionBDagCoreError::DepthExceeded) => Err(StrictJsonErrClass::Depth),
            Err(_) => Err(StrictJsonErrClass::Syntax),
        }
    }

    /// Advance past `,` or closing delimiter `}` / `]`; returns `Ok(true)` if another item follows.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn next_delim(&mut self, cl: u8) -> Result<bool, StrictJsonErrClass> {
        match self.cur.next_container(cl) {
            Ok(v) => Ok(v),
            Err(_) => Err(StrictJsonErrClass::Syntax),
        }
    }

    /// Scan an object key string, check duplicate hash against `seen`, and consume `:`.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
            match res {
                Ok(((s, e), _, _)) => s <= e && e <= final(self).cur.bytes@.len(),
                Err(_) => true,
            }
    ))]
    pub fn scan_key(
        &mut self,
        seen: &[[u8; 32]],
    ) -> Result<((usize, usize), [u8; 32], bool), StrictJsonErrClass> {
        match self.cur.scan_object_key_and_colon(seen) {
            Ok(v) => Ok(v),
            Err(OptionBDagCoreError::DuplicateKey) => Err(StrictJsonErrClass::Duplicate),
            Err(_) => Err(StrictJsonErrClass::Syntax),
        }
    }

    /// Scan a JSON string literal inner byte span `(start, end)`.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
            match res {
                Ok((s, e)) => s <= e && e <= final(self).cur.bytes@.len(),
                Err(_) => true,
            }
    ))]
    pub fn scan_str(&mut self) -> Result<(usize, usize), StrictJsonErrClass> {
        match self.cur.scan_string_inner() {
            Ok(v) => Ok(v),
            Err(_) => Err(StrictJsonErrClass::Syntax),
        }
    }

    /// Scan a JSON boolean literal.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn scan_bool(&mut self) -> Result<bool, StrictJsonErrClass> {
        match self.cur.parse_bool() {
            Ok(v) => Ok(v),
            Err(_) => Err(StrictJsonErrClass::Syntax),
        }
    }

    /// Scan a JSON `null` literal.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn scan_null(&mut self) -> Result<(), StrictJsonErrClass> {
        match self.cur.parse_null() {
            Ok(()) => Ok(()),
            Err(_) => Err(StrictJsonErrClass::Syntax),
        }
    }

    /// Scan a strict JSON integer token byte span `(start, end)`.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
            match res {
                Ok((s, e)) => s <= e && e <= final(self).cur.bytes@.len(),
                Err(_) => true,
            }
    ))]
    pub fn scan_int(&mut self) -> Result<(usize, usize), StrictJsonErrClass> {
        match self.cur.parse_int_span() {
            Ok(v) => Ok(v),
            Err(e) => Err(env_map_strict_json_err_class(e)),
        }
    }

    /// Advance into or across a JSON container (`{..}` or `[..]`): returns `Ok(true)` while more
    /// elements remain, `Ok(false)` once the closing delimiter has been consumed.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn step_delim(
        &mut self,
        started: &mut bool,
        op: u8,
        cl: u8,
        depth: usize,
    ) -> Result<bool, StrictJsonErrClass> {
        if !*started {
            *started = true;
            match self.open_delim(op, cl, depth) {
                Ok(empty) => Ok(!empty),
                Err(e) => Err(e),
            }
        } else {
            self.next_delim(cl)
        }
    }

    /// Scan and decode the next strict JSON value header or scalar token in one call.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
            old(self).max_depth <= MAX_STRICT_JSON_DEPTH,
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
            match res {
                Ok(StrictJsonTok::Str(a, b)) | Ok(StrictJsonTok::Int(a, b)) => {
                    a <= b && b <= final(self).cur.bytes@.len()
                },
                _ => true,
            }
    ))]
    pub fn next_tok(&mut self, depth: usize) -> Result<StrictJsonTok, StrictJsonErrClass> {
        let (t, nd) = match self.start_value(depth) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        match t {
            StrictJsonStartTag::Object => Ok(StrictJsonTok::Obj(nd)),
            StrictJsonStartTag::Array => Ok(StrictJsonTok::Arr(nd)),
            StrictJsonStartTag::Str => match self.scan_str() {
                Ok((a, b)) => Ok(StrictJsonTok::Str(a, b)),
                Err(e) => Err(e),
            },
            StrictJsonStartTag::Int => match self.scan_int() {
                Ok((a, b)) => Ok(StrictJsonTok::Int(a, b)),
                Err(e) => Err(e),
            },
            StrictJsonStartTag::Bool => match self.scan_bool() {
                Ok(v) => Ok(StrictJsonTok::Bool(v)),
                Err(e) => Err(e),
            },
            StrictJsonStartTag::Null => match self.scan_null() {
                Ok(()) => Ok(StrictJsonTok::Null),
                Err(e) => Err(e),
            },
        }
    }

    /// Verify EOF with no trailing tokens and enforce preflight duplicate-key rejection.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
            old(self).preflight_dup ==> res.is_err(),
    ))]
    pub fn finish(&mut self) -> Result<(), StrictJsonErrClass> {
        if self.cur.expect_eof().is_err() {
            return Err(StrictJsonErrClass::Syntax);
        }
        if self.preflight_dup {
            return Err(StrictJsonErrClass::Duplicate);
        }
        Ok(())
    }

    /// Advance one object key-value entry, returning `None` on `}` or `Some(((a, b), hash, dup))`.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
            match res {
                Ok(Some(((a, b), _, _))) => a <= b && b <= final(self).cur.bytes@.len(),
                Ok(None) | Err(_) => true,
            },
    ))]
    pub fn next_obj_kv(
        &mut self,
        started: &mut bool,
        nd: usize,
        seen: &[[u8; 32]],
    ) -> Result<Option<((usize, usize), [u8; 32], bool)>, StrictJsonErrClass> {
        let more = match self.step_delim(started, 0x7bu8, 0x7du8, nd) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if !more {
            return Ok(None);
        }
        match self.scan_key(seen) {
            Ok(k) => Ok(Some(k)),
            Err(e) => Err(e),
        }
    }

    /// Advance one array element delimiter (`[` / `,` / `]`), returning `true` if another element follows.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).cur.pos <= old(self).cur.bytes@.len(),
        ensures
            final(self).cur.pos <= final(self).cur.bytes@.len(),
            final(self).cur.bytes@ == old(self).cur.bytes@,
            final(self).max_depth == old(self).max_depth,
            final(self).preflight_dup == old(self).preflight_dup,
    ))]
    pub fn next_arr_elem(
        &mut self,
        started: &mut bool,
        nd: usize,
    ) -> Result<bool, StrictJsonErrClass> {
        self.step_delim(started, 0x5bu8, 0x5du8, nd)
    }
}

/// Verified unpacked scalar plan for `build_decl`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagDeclBuildPlan {
    pub type_expr: u64,
    pub hints: ReducibilityHint,
    pub quot_kind: Option<QuotKind>,
    pub induct_export_id: Option<u64>,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_fields: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub num_nested: u64,
    pub cidx: u64,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub k: bool,
}

/// Verified unpacked binder plan for `RawParsedExpr::Binder`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagBinderPlan {
    pub kind_tag: u8,
    pub binder_name: u32,
    pub binder_info: BinderInfo,
    pub ty: u64,
    pub val: Option<u64>,
    pub body: u64,
    pub nondep: bool,
}

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by [`dag_verify_expr_table_final`].
///
/// Proves that an `ExportDag` table completed non-empty NDJSON ingestion within
/// byte bounds (`1 <= raw_len <= max_bytes`), preserves initialized root name (`>= 1`)
/// and zero level (`>= 1`) tables, maintains `top_level_decl_count <= decl_count`,
/// and carries a non-zero 32-byte raw export BLAKE3 digest.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness;
/// let _forged = VerifiedDagExprTableWitness {
///     name_count: 1,
///     level_count: 1,
///     expr_count: 1,
///     decl_count: 1,
///     top_level_decl_count: 1,
///     raw_len: 64,
///     max_bytes: 1024,
///     raw_blake3: [1u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness;
/// fn steal_counts(w: &VerifiedDagExprTableWitness) -> usize {
///     let VerifiedDagExprTableWitness { decl_count, .. } = *w;
///     decl_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDagExprTableWitness {
    name_count: usize,
    level_count: usize,
    expr_count: usize,
    decl_count: usize,
    top_level_decl_count: usize,
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDagExprTableWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_names(*self)))]
    pub const fn name_count(&self) -> usize {
        self.name_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_levels(*self)))]
    pub const fn level_count(&self) -> usize {
        self.level_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_exprs(*self)))]
    pub const fn expr_count(&self) -> usize {
        self.expr_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_decls(*self)))]
    pub const fn decl_count(&self) -> usize {
        self.decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_top_decls(*self)))]
    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_raw_len(*self)))]
    pub const fn raw_len(&self) -> usize {
        self.raw_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_table_witness_max_bytes(*self)))]
    pub const fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_table_witness_raw_b3(*self)))]
    pub const fn raw_blake3(&self) -> [u8; 32] {
        self.raw_blake3
    }
}

/// Non-forgeable private-field witness minted ONLY by
/// [`dag_verify_theorem_shape_and_closure`].
///
/// Proves that against a [`VerifiedDagExprTableWitness`], the target declaration is
/// a monomorphic `Thm` with proof value, structurally matches the consumer-owned
/// statement AST, carries a non-zero theorem-type Merkle digest, verified every
/// expected definition value binding, and achieved complete base-closure.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness;
/// let _forged = VerifiedDagTheoremShapeWitness {
///     thm_name_id: 1,
///     thm_type_expr: 0,
///     thm_type_blake3: [2u8; 32],
///     value_bound_defs: 0,
///     closure_complete: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness;
/// fn steal_closure(w: &VerifiedDagTheoremShapeWitness) -> bool {
///     let VerifiedDagTheoremShapeWitness { closure_complete, .. } = *w;
///     closure_complete
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDagTheoremShapeWitness {
    thm_name_id: u32,
    thm_type_expr: u64,
    thm_type_blake3: [u8; 32],
    value_bound_defs: usize,
    closure_complete: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDagTheoremShapeWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_thm_witness_name(*self)))]
    pub const fn thm_name_id(&self) -> u32 {
        self.thm_name_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_thm_witness_type_expr(*self)))]
    pub const fn thm_type_expr(&self) -> u64 {
        self.thm_type_expr
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == spec_thm_witness_type_b3(*self)))]
    pub const fn thm_type_blake3(&self) -> [u8; 32] {
        self.thm_type_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_thm_witness_val_defs(*self)))]
    pub const fn value_bound_defs(&self) -> usize {
        self.value_bound_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_thm_witness_closure(*self)))]
    pub const fn closure_complete(&self) -> bool {
        self.closure_complete
    }
}

/// Non-forgeable private-field witness minted ONLY by
/// [`env_verify_witness_envelope_custody`].
///
/// Proves that a `WitnessEnvelopeV1` matches the frozen `noble-witness-envelope/v1`
/// schema tag and passed all section custody checks (non-empty registers, pass names,
/// rule IDs, callee symbols, 64-char callee BLAKE3 hex strings, and non-zero layout
/// fragment lengths). Required live to compute the envelope BLAKE3 digest via
/// [`env_digest`].
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness;
/// let _forged = VerifiedWitnessEnvelopeWitness {
///     has_allocation: true,
///     has_rewrite: false,
///     has_dependency: false,
///     has_layout: false,
///     validated_sections: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness;
/// fn steal_sections(w: &VerifiedWitnessEnvelopeWitness) -> usize {
///     let VerifiedWitnessEnvelopeWitness { validated_sections, .. } = *w;
///     validated_sections
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWitnessEnvelopeWitness {
    has_allocation: bool,
    has_rewrite: bool,
    has_dependency: bool,
    has_layout: bool,
    validated_sections: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWitnessEnvelopeWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_witness_alloc(*self)))]
    pub const fn has_allocation(&self) -> bool {
        self.has_allocation
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_witness_rewrite(*self)))]
    pub const fn has_rewrite(&self) -> bool {
        self.has_rewrite
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_witness_dep(*self)))]
    pub const fn has_dependency(&self) -> bool {
        self.has_dependency
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_witness_layout(*self)))]
    pub const fn has_layout(&self) -> bool {
        self.has_layout
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_env_witness_sections(*self)))]
    pub const fn validated_sections(&self) -> usize {
        self.validated_sections
    }
}

// ============================================================================
// Section 3: Ghost Specifications (Verus-only)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_table_witness_names(w: VerifiedDagExprTableWitness) -> usize {
    w.name_count
}

pub closed spec fn spec_table_witness_levels(w: VerifiedDagExprTableWitness) -> usize {
    w.level_count
}

pub closed spec fn spec_table_witness_exprs(w: VerifiedDagExprTableWitness) -> usize {
    w.expr_count
}

pub closed spec fn spec_table_witness_decls(w: VerifiedDagExprTableWitness) -> usize {
    w.decl_count
}

pub closed spec fn spec_table_witness_top_decls(w: VerifiedDagExprTableWitness) -> usize {
    w.top_level_decl_count
}

pub closed spec fn spec_table_witness_raw_len(w: VerifiedDagExprTableWitness) -> usize {
    w.raw_len
}

pub closed spec fn spec_table_witness_max_bytes(w: VerifiedDagExprTableWitness) -> usize {
    w.max_bytes
}

pub closed spec fn spec_table_witness_raw_b3(w: VerifiedDagExprTableWitness) -> Seq<u8> {
    w.raw_blake3@
}

pub open spec fn spec_table_witness_valid(w: VerifiedDagExprTableWitness) -> bool {
    spec_table_witness_names(w) >= OPTB_MIN_NAME_COUNT
        && spec_table_witness_levels(w) >= OPTB_MIN_LEVEL_COUNT
        && spec_table_witness_top_decls(w) <= spec_table_witness_decls(w)
        && spec_table_witness_raw_len(w) >= 1usize
        && spec_table_witness_raw_len(w) <= spec_table_witness_max_bytes(w)
        && spec_digest32_nonzero(spec_table_witness_raw_b3(w))
}

pub closed spec fn spec_thm_witness_name(w: VerifiedDagTheoremShapeWitness) -> u32 {
    w.thm_name_id
}

pub closed spec fn spec_thm_witness_type_expr(w: VerifiedDagTheoremShapeWitness) -> u64 {
    w.thm_type_expr
}

pub closed spec fn spec_thm_witness_type_b3(w: VerifiedDagTheoremShapeWitness) -> Seq<u8> {
    w.thm_type_blake3@
}

pub closed spec fn spec_thm_witness_val_defs(w: VerifiedDagTheoremShapeWitness) -> usize {
    w.value_bound_defs
}

pub closed spec fn spec_thm_witness_closure(w: VerifiedDagTheoremShapeWitness) -> bool {
    w.closure_complete
}

pub open spec fn spec_thm_witness_valid(w: VerifiedDagTheoremShapeWitness) -> bool {
    spec_thm_witness_closure(w) && spec_digest32_nonzero(spec_thm_witness_type_b3(w))
}

pub closed spec fn spec_env_witness_alloc(w: VerifiedWitnessEnvelopeWitness) -> bool {
    w.has_allocation
}

pub closed spec fn spec_env_witness_rewrite(w: VerifiedWitnessEnvelopeWitness) -> bool {
    w.has_rewrite
}

pub closed spec fn spec_env_witness_dep(w: VerifiedWitnessEnvelopeWitness) -> bool {
    w.has_dependency
}

pub closed spec fn spec_env_witness_layout(w: VerifiedWitnessEnvelopeWitness) -> bool {
    w.has_layout
}

pub closed spec fn spec_env_witness_sections(w: VerifiedWitnessEnvelopeWitness) -> usize {
    w.validated_sections
}

pub open spec fn spec_bool_to_usize(b: bool) -> usize {
    if b { 1usize } else { 0usize }
}

pub open spec fn spec_env_section_count(
    has_alloc: bool,
    has_rewrite: bool,
    has_dep: bool,
    has_layout: bool,
) -> usize {
    (spec_bool_to_usize(has_alloc)
        + spec_bool_to_usize(has_rewrite)
        + spec_bool_to_usize(has_dep)
        + spec_bool_to_usize(has_layout)) as usize
}

pub open spec fn spec_env_witness_valid(w: VerifiedWitnessEnvelopeWitness) -> bool {
    spec_env_witness_sections(w) <= 4usize
        && spec_env_witness_sections(w)
            == spec_env_section_count(
                spec_env_witness_alloc(w),
                spec_env_witness_rewrite(w),
                spec_env_witness_dep(w),
                spec_env_witness_layout(w),
            )
}

pub open spec fn spec_is_schema_v1(s: Seq<u8>) -> bool {
    s == WITNESS_ENVELOPE_SCHEMA_V1_BYTES@
}

pub open spec fn spec_env_custody_admitted(
    schema: Seq<u8>,
    has_alloc: bool,
    alloc_ok: bool,
    has_rewrite: bool,
    rewrite_ok: bool,
    has_dep: bool,
    dep_ok: bool,
    has_layout: bool,
    layout_ok: bool,
) -> bool {
    spec_is_schema_v1(schema)
        && (!has_alloc || alloc_ok)
        && (!has_rewrite || rewrite_ok)
        && (!has_dep || dep_ok)
        && (!has_layout || layout_ok)
}

pub open spec fn spec_slot_tag_ord(t: SlotLocationTag) -> u8 {
    match t {
        SlotLocationTag::Reg => 0u8,
        SlotLocationTag::Stack => 1u8,
        SlotLocationTag::Const => 2u8,
        SlotLocationTag::Folded => 3u8,
        SlotLocationTag::Dead => 4u8,
    }
}

pub open spec fn spec_slot_is_unit(t: SlotLocationTag) -> bool {
    match t {
        SlotLocationTag::Folded | SlotLocationTag::Dead => true,
        SlotLocationTag::Reg | SlotLocationTag::Stack | SlotLocationTag::Const => false,
    }
}

pub open spec fn spec_slot_allowed_key_count(t: SlotLocationTag) -> usize {
    if spec_slot_is_unit(t) { 2usize } else { 3usize }
}

pub open spec fn spec_is_lower_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

pub open spec fn spec_is_ascii_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x61u8 <= b && b <= 0x66u8)
        || (0x41u8 <= b && b <= 0x46u8)
}

pub open spec fn spec_json_byte_escape_len(b: u8) -> usize {
    if b == 0x22u8 || b == 0x5cu8 || b == 0x0au8 || b == 0x0du8 || b == 0x09u8 {
        2usize
    } else if b < 0x20u8 {
        6usize
    } else {
        1usize
    }
}

pub open spec fn spec_expr_tag_arity(t: DagExprTag) -> usize {
    match t {
        DagExprTag::App | DagExprTag::Lam | DagExprTag::ForallE => 2usize,
        DagExprTag::LetE => 3usize,
        DagExprTag::Proj | DagExprTag::MData => 1usize,
        DagExprTag::BVar
        | DagExprTag::Sort
        | DagExprTag::Const
        | DagExprTag::NatVal
        | DagExprTag::StrVal => 0usize,
    }
}

pub open spec fn spec_expr_ast_tags_compatible(a: DagExprTag, e: DagAstTag) -> bool {
    match (a, e) {
        (DagExprTag::BVar, DagAstTag::BVar)
        | (DagExprTag::Sort, DagAstTag::Sort)
        | (DagExprTag::Const, DagAstTag::Const)
        | (DagExprTag::Const, DagAstTag::ConstLevels)
        | (DagExprTag::App, DagAstTag::App)
        | (DagExprTag::Lam, DagAstTag::Lam)
        | (DagExprTag::ForallE, DagAstTag::ForallE)
        | (DagExprTag::LetE, DagAstTag::LetE)
        | (DagExprTag::Proj, DagAstTag::Proj)
        | (DagExprTag::NatVal, DagAstTag::NatVal)
        | (DagExprTag::StrVal, DagAstTag::StrVal) => true,
        _ => false,
    }
}

pub open spec fn spec_is_nested_detail_kind(k: ExportDeclKind) -> bool {
    match k {
        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot => false,
    }
}

pub open spec fn spec_be_next_cap(len: usize, cur_cap: usize, slack: usize, grow: usize) -> usize {
    if len <= usize::MAX - slack && len <= usize::MAX - grow && len + slack > cur_cap {
        (len + grow) as usize
    } else {
        cur_cap
    }
}

} // verus!

// ============================================================================
// Section 4: Witness Envelope Framing, Validation, Escaping & Custody Core
// ============================================================================

/// Count active optional sections in a `WitnessEnvelopeV1` (`0..=4`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= 4usize,
        res == spec_env_section_count(has_alloc, has_rewrite, has_dep, has_layout),
))]
pub const fn env_section_count(
    has_alloc: bool,
    has_rewrite: bool,
    has_dep: bool,
    has_layout: bool,
) -> usize {
    let a: usize = if has_alloc { 1usize } else { 0usize };
    let r: usize = if has_rewrite { 1usize } else { 0usize };
    let d: usize = if has_dep { 1usize } else { 0usize };
    let l: usize = if has_layout { 1usize } else { 0usize };
    a + r + d + l
}

/// Return `true` iff `schema` equals the frozen `"noble-witness-envelope/v1"` bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_schema_v1(schema@),
))]
pub fn env_is_schema_v1(schema: &[u8]) -> bool {
    optb_bytes_eq(schema, &WITNESS_ENVELOPE_SCHEMA_V1_BYTES)
}

/// Fail-closed check for `WitnessEnvelopeV1::schema`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_schema_v1(schema@),
        match res {
            Ok(()) => spec_is_schema_v1(schema@),
            Err(WitnessEnvCoreError::UnsupportedVersion) => !spec_is_schema_v1(schema@),
            Err(_) => false,
        }
))]
pub fn env_verify_schema_v1(schema: &[u8]) -> Result<(), WitnessEnvCoreError> {
    if !env_is_schema_v1(schema) {
        return Err(WitnessEnvCoreError::UnsupportedVersion);
    }
    Ok(())
}

/// Fail-closed non-empty identifier check (`reg`, `pass_name`, `rule_id`, `symbol`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> bytes@.len() > 0,
        match res {
            Ok(()) => bytes@.len() > 0,
            Err(WitnessEnvCoreError::InvalidValue) => bytes@.len() == 0,
            Err(_) => false,
        }
))]
pub const fn env_id_ok(bytes: &[u8]) -> Result<(), WitnessEnvCoreError> {
    if bytes.len() == 0usize {
        return Err(WitnessEnvCoreError::InvalidValue);
    }
    Ok(())
}

/// Check whether a byte is a valid ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_ascii_hex_digit(b),
))]
pub const fn env_is_ascii_hex_byte(b: u8) -> bool {
    (b >= 0x30u8 && b <= 0x39u8) || (b >= 0x61u8 && b <= 0x66u8) || (b >= 0x41u8 && b <= 0x46u8)
}

/// Check whether a byte slice has exact length 64 and consists solely of ASCII hex digits.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res ==> bytes@.len() == WITNESS_CALLEE_HEX_LEN,
        res <==> (
            bytes@.len() == WITNESS_CALLEE_HEX_LEN
                && forall|k: int| 0 <= k < bytes@.len() ==> spec_is_ascii_hex_digit(#[trigger] bytes@[k])
        ),
))]
pub fn env_is_hex64(bytes: &[u8]) -> bool {
    if bytes.len() != WITNESS_CALLEE_HEX_LEN {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= WITNESS_CALLEE_HEX_LEN,
            bytes@.len() == WITNESS_CALLEE_HEX_LEN,
            forall|k: int| 0 <= k < i as int ==> spec_is_ascii_hex_digit(#[trigger] bytes@[k]),
        decreases WITNESS_CALLEE_HEX_LEN - i,
    ))]
    while i < WITNESS_CALLEE_HEX_LEN {
        if !env_is_ascii_hex_byte(bytes[i]) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Fail-closed check for `CalleeDependencyEntry` (`!symbol.is_empty() && hex.len() == 64`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (symbol@.len() > 0 && blake3_hex@.len() == WITNESS_CALLEE_HEX_LEN),
))]
pub const fn env_callee_ok(symbol: &[u8], blake3_hex: &[u8]) -> Result<(), WitnessEnvCoreError> {
    if symbol.len() == 0usize || blake3_hex.len() != WITNESS_CALLEE_HEX_LEN {
        return Err(WitnessEnvCoreError::InvalidValue);
    }
    Ok(())
}

/// Fail-closed check for `FragmentLayoutEntry` (`len != 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> len != 0u64,
))]
pub const fn env_frag_ok(len: u64) -> Result<(), WitnessEnvCoreError> {
    if len == 0u64 {
        return Err(WitnessEnvCoreError::InvalidValue);
    }
    Ok(())
}

/// Classify a `SlotWitnessEntry` `"kind"` tag into a closed [`SlotLocationTag`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(SlotLocationTag::Reg) => kind@ == seq![0x72u8, 0x65u8, 0x67u8],
            Ok(SlotLocationTag::Stack) => kind@ == seq![0x73u8, 0x74u8, 0x61u8, 0x63u8, 0x6bu8],
            Ok(SlotLocationTag::Const) => kind@ == seq![0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8],
            Ok(SlotLocationTag::Folded) => kind@ == seq![0x66u8, 0x6fu8, 0x6cu8, 0x64u8, 0x65u8, 0x64u8],
            Ok(SlotLocationTag::Dead) => kind@ == seq![0x64u8, 0x65u8, 0x61u8, 0x64u8],
            Err(WitnessEnvCoreError::InvalidValue) => true,
            Err(_) => false,
        }
))]
pub fn env_classify_slot_location_kind(
    kind: &[u8],
) -> Result<SlotLocationTag, WitnessEnvCoreError> {
    if optb_bytes_eq(kind, &[0x72u8, 0x65u8, 0x67u8]) {
        Ok(SlotLocationTag::Reg)
    } else if optb_bytes_eq(kind, &[0x73u8, 0x74u8, 0x61u8, 0x63u8, 0x6bu8]) {
        Ok(SlotLocationTag::Stack)
    } else if optb_bytes_eq(kind, &[0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        Ok(SlotLocationTag::Const)
    } else if optb_bytes_eq(kind, &[0x66u8, 0x6fu8, 0x6cu8, 0x64u8, 0x65u8, 0x64u8]) {
        Ok(SlotLocationTag::Folded)
    } else if optb_bytes_eq(kind, &[0x64u8, 0x65u8, 0x61u8, 0x64u8]) {
        Ok(SlotLocationTag::Dead)
    } else {
        Err(WitnessEnvCoreError::InvalidValue)
    }
}

/// Return the exact allowed JSON key set for a [`SlotLocationTag`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res@.len() == spec_slot_allowed_key_count(tag),
))]
pub const fn env_slot_allowed_keys(tag: SlotLocationTag) -> &'static [&'static str] {
    match tag {
        SlotLocationTag::Reg => &WITNESS_SLOT_KEYS_REG,
        SlotLocationTag::Stack => &WITNESS_SLOT_KEYS_STACK,
        SlotLocationTag::Const => &WITNESS_SLOT_KEYS_CONST,
        SlotLocationTag::Folded | SlotLocationTag::Dead => &WITNESS_SLOT_KEYS_UNIT,
    }
}

/// Return the canonical JSON `"kind"` string for a [`SlotLocationTag`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_slot_kind_str(tag: SlotLocationTag) -> &'static str {
    match tag {
        SlotLocationTag::Reg => "reg",
        SlotLocationTag::Stack => "stack",
        SlotLocationTag::Const => "const",
        SlotLocationTag::Folded => "folded",
        SlotLocationTag::Dead => "dead",
    }
}

/// Return `true` iff a [`SlotLocationTag`] carries no payload field (`Folded` or `Dead`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_slot_is_unit(tag),
))]
pub const fn env_slot_is_unit(tag: SlotLocationTag) -> bool {
    match tag {
        SlotLocationTag::Folded | SlotLocationTag::Dead => true,
        SlotLocationTag::Reg | SlotLocationTag::Stack | SlotLocationTag::Const => false,
    }
}

/// Sole authorized constructor for [`VerifiedWitnessEnvelopeWitness`].
///
/// Verifies schema version equality (`noble-witness-envelope/v1`) and that every
/// present optional section passed its custody predicates.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_env_custody_admitted(
            schema@,
            has_alloc,
            alloc_ok,
            has_rewrite,
            rewrite_ok,
            has_dep,
            dep_ok,
            has_layout,
            layout_ok,
        ),
        match res {
            Ok(w) => {
                spec_env_witness_valid(w)
                    && spec_env_witness_alloc(w) == has_alloc
                    && spec_env_witness_rewrite(w) == has_rewrite
                    && spec_env_witness_dep(w) == has_dep
                    && spec_env_witness_layout(w) == has_layout
            },
            Err(WitnessEnvCoreError::UnsupportedVersion) => !spec_is_schema_v1(schema@),
            Err(WitnessEnvCoreError::InvalidValue) => {
                spec_is_schema_v1(schema@)
                    && !spec_env_custody_admitted(
                        schema@,
                        has_alloc,
                        alloc_ok,
                        has_rewrite,
                        rewrite_ok,
                        has_dep,
                        dep_ok,
                        has_layout,
                        layout_ok,
                    )
            },
            Err(_) => false,
        }
))]
pub fn env_verify_witness_envelope_custody(
    schema: &[u8],
    has_alloc: bool,
    alloc_ok: bool,
    has_rewrite: bool,
    rewrite_ok: bool,
    has_dep: bool,
    dep_ok: bool,
    has_layout: bool,
    layout_ok: bool,
) -> Result<VerifiedWitnessEnvelopeWitness, WitnessEnvCoreError> {
    if !env_is_schema_v1(schema) {
        return Err(WitnessEnvCoreError::UnsupportedVersion);
    }
    if (has_alloc && !alloc_ok)
        || (has_rewrite && !rewrite_ok)
        || (has_dep && !dep_ok)
        || (has_layout && !layout_ok)
    {
        return Err(WitnessEnvCoreError::InvalidValue);
    }
    let validated_sections = env_section_count(has_alloc, has_rewrite, has_dep, has_layout);
    Ok(VerifiedWitnessEnvelopeWitness {
        has_allocation: has_alloc,
        has_rewrite,
        has_dependency: has_dep,
        has_layout,
        validated_sections,
    })
}

/// Witness-gated BLAKE3 digest for a custody-verified `WitnessEnvelopeV1`.
///
/// Computes `BLAKE3(WITNESS_ENVELOPE_DIGEST_DOMAIN || 0x00 || len_le64 || canonical_json)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_env_witness_valid(*witness),
    ensures
        res@.len() == 32,
))]
pub fn env_digest(witness: &VerifiedWitnessEnvelopeWitness, canonical_json: &[u8]) -> [u8; 32] {
    let _sections = witness.validated_sections();
    let mut h = Blake3CoreHasher::new();
    h.update(&WITNESS_ENVELOPE_DIGEST_DOMAIN_NUL);
    let len_le = optb_u64_le_bytes(canonical_json.len() as u64);
    h.update(&len_le);
    h.update(canonical_json);
    h.finalize()
}

/// Encode a 4-bit nibble (`0..=15`) as a lowercase ASCII hex byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        n < 16u8,
    ensures
        spec_is_lower_hex_digit(res),
))]
pub const fn env_lower_hex_nibble(n: u8) -> u8 {
    if n < 10u8 {
        0x30u8 + n
    } else {
        0x61u8 + (n - 10u8)
    }
}

/// Encode a single UTF-8 byte for RFC 8259 JSON string escaping.
///
/// Multi-byte UTF-8 bytes (`>= 0x80`) pass through verbatim; ASCII quotes, backslash,
/// newline, carriage return, tab, and control bytes `< 0x20` are escaped.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 == spec_json_byte_escape_len(b),
        res.1 >= 1usize && res.1 <= 6usize,
        (b >= 0x20u8 && b != 0x22u8 && b != 0x5cu8) ==> (res.1 == 1usize && res.0@[0] == b),
))]
pub const fn env_escape_json_byte(b: u8) -> ([u8; 6], usize) {
    if b == 0x22u8 {
        ([0x5cu8, 0x22u8, 0u8, 0u8, 0u8, 0u8], 2usize)
    } else if b == 0x5cu8 {
        ([0x5cu8, 0x5cu8, 0u8, 0u8, 0u8, 0u8], 2usize)
    } else if b == 0x0au8 {
        ([0x5cu8, 0x6eu8, 0u8, 0u8, 0u8, 0u8], 2usize)
    } else if b == 0x0du8 {
        ([0x5cu8, 0x72u8, 0u8, 0u8, 0u8, 0u8], 2usize)
    } else if b == 0x09u8 {
        ([0x5cu8, 0x74u8, 0u8, 0u8, 0u8, 0u8], 2usize)
    } else if b < 0x20u8 {
        let hi = env_lower_hex_nibble(b / 16u8);
        let lo = env_lower_hex_nibble(b % 16u8);
        ([0x5cu8, 0x75u8, 0x30u8, 0x30u8, hi, lo], 6usize)
    } else {
        ([b, 0u8, 0u8, 0u8, 0u8, 0u8], 1usize)
    }
}

/// Map a [`StrictJsonCoreError`] into the closed [`StrictJsonErrClass`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match err {
            StrictJsonCoreError::DepthExceeded => res == StrictJsonErrClass::Depth,
            StrictJsonCoreError::DuplicateKey => res == StrictJsonErrClass::Duplicate,
            StrictJsonCoreError::NegativeInteger | StrictJsonCoreError::IntegerOverflow => {
                res == StrictJsonErrClass::Overflow
            },
            _ => res == StrictJsonErrClass::Syntax,
        }
))]
pub const fn env_map_strict_json_err_class(err: StrictJsonCoreError) -> StrictJsonErrClass {
    match err {
        StrictJsonCoreError::DepthExceeded => StrictJsonErrClass::Depth,
        StrictJsonCoreError::DuplicateKey => StrictJsonErrClass::Duplicate,
        StrictJsonCoreError::NegativeInteger | StrictJsonCoreError::IntegerOverflow => {
            StrictJsonErrClass::Overflow
        }
        StrictJsonCoreError::UnexpectedEof
        | StrictJsonCoreError::TrailingGarbage
        | StrictJsonCoreError::LeadingZeroNumber
        | StrictJsonCoreError::FloatForbidden
        | StrictJsonCoreError::InvalidEscape
        | StrictJsonCoreError::UnescapedControlChar
        | StrictJsonCoreError::InvalidUtf8
        | StrictJsonCoreError::InvalidLiteral
        | StrictJsonCoreError::UnexpectedByte
        | StrictJsonCoreError::EmptyNumber
        | StrictJsonCoreError::InvalidHexDigit
        | StrictJsonCoreError::InvalidSurrogate
        | StrictJsonCoreError::KeyCapacityExceeded => StrictJsonErrClass::Syntax,
    }
}

/// Run strict RFC 8259 JSON preflight validation.
///
/// Returns `Ok(false)` when valid, `Ok(true)` when duplicate keys were detected
/// (so the DOM parser can surface the exact duplicate key name), or `Err(class)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        max_depth <= MAX_STRICT_JSON_DEPTH,
    ensures
        match res {
            Ok(_) => true,
            Err(StrictJsonErrClass::Duplicate) => false,
            Err(_) => true,
        }
))]
pub fn env_validate_strict_json_preflight(
    raw: &[u8],
    max_depth: usize,
) -> Result<bool, StrictJsonErrClass> {
    match validate_strict_json_document(raw, max_depth) {
        Ok(()) => Ok(false),
        Err(StrictJsonCoreError::DuplicateKey) => Ok(true),
        Err(e) => Err(env_map_strict_json_err_class(e)),
    }
}

/// Parse an unsigned 64-bit decimal integer and classify any error into [`StrictJsonErrClass`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => raw@.len() > 0,
            Err(StrictJsonErrClass::Depth) | Err(StrictJsonErrClass::Duplicate) => false,
            Err(_) => true,
        }
))]
pub fn env_u64_cls(raw: &[u8]) -> Result<u64, StrictJsonErrClass> {
    match parse_strict_u64_decimal(raw) {
        Ok(v) => Ok(v),
        Err(StrictJsonCoreError::NegativeInteger) | Err(StrictJsonCoreError::IntegerOverflow) => {
            Err(StrictJsonErrClass::Overflow)
        }
        Err(_) => Err(StrictJsonErrClass::Syntax),
    }
}

/// Parse an unsigned 32-bit decimal integer with overflow classification.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => raw@.len() > 0,
            Err(StrictJsonErrClass::Depth) | Err(StrictJsonErrClass::Duplicate) => false,
            Err(_) => true,
        }
))]
pub fn env_parse_strict_u32_classify(raw: &[u8]) -> Result<u32, StrictJsonErrClass> {
    let v = match env_u64_cls(raw) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if v > (u32::MAX as u64) {
        return Err(StrictJsonErrClass::Overflow);
    }
    Ok(v as u32)
}

/// Classify the next JSON value start byte and enforce `depth < max_depth` for containers.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        max_depth <= MAX_STRICT_JSON_DEPTH,
    ensures
        match res {
            Ok((StrictJsonStartTag::Object, nd)) | Ok((StrictJsonStartTag::Array, nd)) => {
                depth < max_depth && nd == depth + 1usize
            },
            Ok((_, nd)) => nd == depth,
            Err(StrictJsonErrClass::Depth) => depth >= max_depth,
            Err(StrictJsonErrClass::Syntax) => true,
            Err(_) => false,
        }
))]
pub fn env_classify_json_start(
    peeked: Option<u8>,
    depth: usize,
    max_depth: usize,
) -> Result<(StrictJsonStartTag, usize), StrictJsonErrClass> {
    let b = match peeked {
        Some(x) => x,
        None => return Err(StrictJsonErrClass::Syntax),
    };
    if b == 0x7bu8 {
        match check_json_depth(depth, max_depth) {
            Ok(nd) => Ok((StrictJsonStartTag::Object, nd)),
            Err(_) => Err(StrictJsonErrClass::Depth),
        }
    } else if b == 0x5bu8 {
        match check_json_depth(depth, max_depth) {
            Ok(nd) => Ok((StrictJsonStartTag::Array, nd)),
            Err(_) => Err(StrictJsonErrClass::Depth),
        }
    } else if b == 0x22u8 {
        Ok((StrictJsonStartTag::Str, depth))
    } else if b == 0x74u8 || b == 0x66u8 {
        Ok((StrictJsonStartTag::Bool, depth))
    } else if b == 0x6eu8 {
        Ok((StrictJsonStartTag::Null, depth))
    } else if b == 0x2du8 || (b >= 0x30u8 && b <= 0x39u8) {
        Ok((StrictJsonStartTag::Int, depth))
    } else {
        Err(StrictJsonErrClass::Syntax)
    }
}

/// Locate the backtick-delimited key span in a `"DuplicateKey: duplicate JSON key `<k>`"`
/// error message without heap allocation.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((s, e)) => s <= e && e < msg@.len() && msg@[e as int] == 0x60u8,
            None => true,
        }
))]
pub fn env_extract_dup_key_span(msg: &[u8]) -> Option<(usize, usize)> {
    let plen: usize = 33usize;
    let mlen: usize = msg.len();
    if mlen < 35usize {
        return None;
    }
    if msg[mlen - 1usize] != 0x60u8 {
        return None;
    }
    let limit: usize = mlen - 34usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            plen == 33usize,
            mlen == msg@.len(),
            mlen >= 35usize,
            limit == mlen - 34usize,
            msg@[(mlen - 1usize) as int] == 0x60u8,
            0usize <= i <= limit,
        decreases limit - i,
    ))]
    while i < limit {
        let mut j: usize = 0usize;
        let mut ok = true;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                plen == 33usize,
                mlen == msg@.len(),
                mlen >= 35usize,
                0usize <= i < limit,
                limit == mlen - 34usize,
                0usize <= j <= 33usize,
            decreases 33usize - j,
        ))]
        while j < plen {
            if msg[i + j] != OPTB_DUP_KEY_PREFIX[j] {
                ok = false;
                break;
            }
            j = j + 1usize;
        }
        if ok && msg[i + plen] == 0x60u8 {
            let start = i + 34usize;
            let end = mlen - 1usize;
            if start <= end {
                return Some((start, end));
            }
        }
        i = i + 1usize;
    }
    None
}

// ============================================================================
// Section 5: Option B NDJSON Cursor, Table Ingestion & Acyclicity Core
// ============================================================================

/// Open a delimited JSON container (`{..}` or `[..]`) with checked export nesting depth.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(cur).pos <= old(cur).bytes@.len(),
    ensures
        final(cur).pos <= final(cur).bytes@.len(),
        final(cur).bytes@ == old(cur).bytes@,
))]
pub fn dag_cursor_open_delim(
    cur: &mut JsonCursorCore<'_>,
    op: u8,
    cl: u8,
    depth: usize,
) -> Result<bool, OptionBDagCoreError> {
    if check_export_json_depth(depth).is_err() {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    cur.open_container(op, cl, depth)
}

/// Advance to the next element or close delimiter of a JSON container.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(cur).pos <= old(cur).bytes@.len(),
    ensures
        final(cur).pos <= final(cur).bytes@.len(),
        final(cur).bytes@ == old(cur).bytes@,
))]
pub fn dag_cursor_next_delim(
    cur: &mut JsonCursorCore<'_>,
    cl: u8,
) -> Result<bool, OptionBDagCoreError> {
    cur.next_container(cl)
}

/// Unified open/next step for a JSON array `[...]` inside `JsonCursorCore`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(cur).pos <= old(cur).bytes@.len(),
    ensures
        final(cur).pos <= final(cur).bytes@.len(),
        final(cur).bytes@ == old(cur).bytes@,
))]
pub fn dag_cur_array_step(
    cur: &mut JsonCursorCore<'_>,
    started: &mut bool,
    depth: usize,
) -> Result<bool, OptionBDagCoreError> {
    if !*started {
        *started = true;
        match dag_cursor_open_delim(cur, 0x5bu8, 0x5du8, depth) {
            Ok(empty) => Ok(!empty),
            Err(e) => Err(e),
        }
    } else {
        cur.next_container(0x5du8)
    }
}

/// Pull the next `u64` element from a JSON `[u64, ...]` array (returning `Ok(None)` at `]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(cur).pos <= old(cur).bytes@.len(),
    ensures
        final(cur).pos <= final(cur).bytes@.len(),
        final(cur).bytes@ == old(cur).bytes@,
))]
pub fn dag_cur_u64(
    cur: &mut JsonCursorCore<'_>,
    started: &mut bool,
    depth: usize,
) -> Result<Option<u64>, OptionBDagCoreError> {
    match dag_cur_array_step(cur, started, depth) {
        Ok(false) => Ok(None),
        Ok(true) => match cur.parse_u64() {
            Ok(v) => Ok(Some(v)),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// Pull the next `(ctor_id, nfields, rhs)` element from a JSON `rules` array.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(cur).pos <= old(cur).bytes@.len(),
    ensures
        final(cur).pos <= final(cur).bytes@.len(),
        final(cur).bytes@ == old(cur).bytes@,
))]
pub fn dag_cur_rule(
    cur: &mut JsonCursorCore<'_>,
    started: &mut bool,
    depth: usize,
) -> Result<Option<(u64, u64, u64)>, OptionBDagCoreError> {
    match dag_cur_array_step(cur, started, depth) {
        Ok(false) => Ok(None),
        Ok(true) => {
            if depth >= usize::MAX {
                return Err(OptionBDagCoreError::DepthExceeded);
            }
            match cur.parse_rec_rule_obj(depth + 1usize) {
                Ok(v) => Ok(Some(v)),
                Err(e) => Err(e),
            }
        }
        Err(e) => Err(e),
    }
}

/// Pull the next `ParsedDeclObj` element from an `inductive` block array.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(cur).pos <= old(cur).bytes@.len(),
    ensures
        final(cur).pos <= final(cur).bytes@.len(),
        final(cur).bytes@ == old(cur).bytes@,
))]
pub fn dag_cur_decl(
    cur: &mut JsonCursorCore<'_>,
    started: &mut bool,
    depth: usize,
) -> Result<Option<ParsedDeclObj>, OptionBDagCoreError> {
    match dag_cur_array_step(cur, started, depth) {
        Ok(false) => Ok(None),
        Ok(true) => {
            if depth >= usize::MAX {
                return Err(OptionBDagCoreError::DepthExceeded);
            }
            match cur.parse_decl_obj(depth + 1usize) {
                Ok(v) => Ok(Some(v)),
                Err(e) => Err(e),
            }
        }
        Err(e) => Err(e),
    }
}

/// Return the canonical error message for a cursor-level [`OptionBDagCoreError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_cursor_err_detail(err: OptionBDagCoreError) -> &'static str {
    match err {
        OptionBDagCoreError::DuplicateKey => "DuplicateKey: duplicate JSON key",
        OptionBDagCoreError::LineTooLong => "byte limit",
        _ => "",
    }
}

/// Convert a dense `ExportNameArena` export ID to a `usize` index if in bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(i) => i < dense_len && (i as u64) == id,
            None => true,
        }
))]
pub const fn dag_dense_idx(id: u64, dense_len: usize) -> Option<usize> {
    if id <= (usize::MAX as u64) {
        let idx = id as usize;
        if idx < dense_len {
            return Some(idx);
        }
    }
    None
}

/// Extract the byte slice of a `DagNameEntry` from `str_buf` if valid.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_name_entry_bytes<'a>(entry: DagNameEntry, str_buf: &'a [u8]) -> &'a [u8] {
    if !entry.is_str
        || entry.str_off > str_buf.len()
        || entry.str_len > str_buf.len() - entry.str_off
    {
        return &str_buf[0usize..0usize];
    }
    &str_buf[entry.str_off..(entry.str_off + entry.str_len)]
}

/// Collect the root-to-leaf ancestor chain of `c` into `out` (bounded by `out.len()`),
/// returning the chain length.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= old(out)@.len(),
        final(out)@.len() == old(out)@.len(),
))]
pub fn dag_name_chain_into(entries: &[DagNameEntry], start: u32, out: &mut [u32]) -> usize {
    let mut c: u32 = start;
    let mut n: usize = 0usize;
    let cap: usize = out.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cap == out@.len(),
            0usize <= n <= cap,
        decreases cap - n,
    ))]
    while c != 0u32 && n < cap {
        let idx = c as usize;
        if idx >= entries.len() {
            break;
        }
        out[n] = c;
        n = n + 1usize;
        c = entries[idx].parent;
    }
    let mut lo: usize = 0usize;
    let mut hi: usize = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cap == out@.len(),
            0usize <= lo <= hi <= n <= cap,
        decreases hi - lo,
    ))]
    while hi - lo > 1usize {
        let tmp = out[lo];
        out[lo] = out[hi - 1usize];
        out[hi - 1usize] = tmp;
        lo = lo + 1usize;
        hi = hi - 1usize;
    }
    n
}

/// Exact Verus-verified check of whether `ExportNameArena` node `c` equals dotted `expected`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_match_dot(
    entries: &[DagNameEntry],
    str_buf: &[u8],
    start: u32,
    expected: &[u8],
) -> bool {
    if expected.len() == 0usize {
        return start == 0u32;
    }
    let mut c: u32 = start;
    let mut end: usize = expected.len();
    let mut more = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= end <= expected@.len(),
        decreases end + if more { 1usize } else { 0usize },
    ))]
    while more {
        let idx = c as usize;
        if c == 0u32 || idx >= entries.len() {
            return false;
        }
        let ent = entries[idx];
        if !ent.is_str {
            return false;
        }
        let mut dot = end;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= dot <= end <= expected@.len(),
            decreases dot,
        ))]
        while dot > 0usize && expected[dot - 1usize] != 0x2eu8 {
            dot = dot - 1usize;
        }
        let seg = &expected[dot..end];
        let eb = dag_name_entry_bytes(ent, str_buf);
        if !optb_bytes_eq(eb, seg) {
            return false;
        }
        c = ent.parent;
        if dot == 0usize {
            more = false;
        } else {
            end = dot - 1usize;
        }
    }
    c == 0u32
}

/// Exact Verus-verified check of whether `ExportNameArena` node `c` falls under protected
/// dotted namespace prefix `prefix` (ignoring trailing dots).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_prot_ns(entries: &[DagNameEntry], str_buf: &[u8], c: u32, prefix: &[u8]) -> bool {
    let tlen = dag_trim_trailing_dots_len(prefix);
    if tlen == 0usize {
        return false;
    }
    let mut chain = [0u32; 64];
    let clen = dag_name_chain_into(entries, c, &mut chain);
    let mut ci: usize = 0usize;
    let mut pos: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            tlen <= prefix@.len(),
            clen <= 64usize,
            0usize <= ci <= clen,
            0usize <= pos <= tlen,
        decreases tlen - pos + 1usize,
    ))]
    while pos <= tlen {
        let mut dot = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                tlen <= prefix@.len(),
                pos <= dot <= tlen,
            decreases tlen - dot,
        ))]
        while dot < tlen && prefix[dot] != 0x2eu8 {
            dot = dot + 1usize;
        }
        if ci >= clen {
            return false;
        }
        let id = chain[ci] as usize;
        if id >= entries.len() || !entries[id].is_str {
            return false;
        }
        let eb = dag_name_entry_bytes(entries[id], str_buf);
        if !optb_bytes_eq(eb, &prefix[pos..dot]) {
            return false;
        }
        ci = ci + 1usize;
        if dot == tlen {
            return true;
        }
        pos = dot + 1usize;
    }
    true
}

/// Lexicographic comparison of two `ExportNameArena` nodes (`-1`, `0`, `+1`) without allocation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_cmp_nm(entries: &[DagNameEntry], str_buf: &[u8], x: u32, y: u32) -> i8 {
    if x == y {
        return 0i8;
    }
    let mut cx = [0u32; 64];
    let mut cy = [0u32; 64];
    let lx = dag_name_chain_into(entries, x, &mut cx);
    let ly = dag_name_chain_into(entries, y, &mut cy);
    let min_l = if lx < ly { lx } else { ly };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lx <= 64usize,
            ly <= 64usize,
            min_l <= lx && min_l <= ly,
            0usize <= i <= min_l,
        decreases min_l - i,
    ))]
    while i < min_l {
        let ix = cx[i] as usize;
        let iy = cy[i] as usize;
        if ix >= entries.len() || iy >= entries.len() {
            break;
        }
        let ex = entries[ix];
        let ey = entries[iy];
        let kx = if ex.is_str { 1u8 } else { 2u8 };
        let ky = if ey.is_str { 1u8 } else { 2u8 };
        let bx = dag_name_entry_bytes(ex, str_buf);
        let by = dag_name_entry_bytes(ey, str_buf);
        let c = optb_cmp_seg_elem(kx, bx, ex.num, ky, by, ey.num);
        if c != 0i8 {
            return c;
        }
        i = i + 1usize;
    }
    if lx < ly {
        -1i8
    } else if lx > ly {
        1i8
    } else {
        0i8
    }
}

/// Compute the byte length of `bytes` after stripping all trailing `'.'` bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= bytes@.len(),
        res > 0 ==> bytes@[(res - 1usize) as int] != 0x2eu8,
        forall|k: int| res as int <= k < bytes@.len() ==> bytes@[k] == 0x2eu8,
))]
pub fn dag_trim_trailing_dots_len(bytes: &[u8]) -> usize {
    let mut n: usize = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= n <= bytes@.len(),
            forall|k: int| n as int <= k < bytes@.len() ==> bytes@[k] == 0x2eu8,
        decreases n,
    ))]
    while n > 0usize && bytes[n - 1usize] == 0x2eu8 {
        n = n - 1usize;
    }
    n
}

/// Checked conversion of an `ExportNameArena` length into a `u32` canonical ID.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => (v as usize) == arena_len,
            Err(OptionBDagCoreError::ParseInvalid) => arena_len > (u32::MAX as usize),
            Err(_) => false,
        }
))]
pub const fn dag_check_name_intern_index(arena_len: usize) -> Result<u32, OptionBDagCoreError> {
    if arena_len > (u32::MAX as usize) {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(arena_len as u32)
}

/// Unified Verus gate for inserting a name record into `ExportNameArena`.
///
/// Enforces strictly prior parent references (for string segments), valid export
/// string segment characters, parent existence, non-duplicate export ID, and returns
/// whether to append to the dense vector or insert into the sparse map.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (parent_found && !dup_id),
        match res {
            Ok(DagNameInsertAction::PushDense) => {
                !sparse_nonempty && (dense_len as u64) == id
            },
            Ok(DagNameInsertAction::InsertSparse) => true,
            Err(_) => true,
        }
))]
pub fn dag_check_name_insert(
    id: u64,
    pre: u64,
    parent_found: bool,
    has_str: bool,
    str_bytes: &[u8],
    dense_len: usize,
    sparse_nonempty: bool,
    dup_id: bool,
) -> Result<DagNameInsertAction, OptionBDagCoreError> {
    if has_str {
        if check_parent_ref_strictly_prior(id, pre, parent_found).is_err() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
        if validate_export_str_segment(str_bytes).is_err() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    }
    if !parent_found {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    match check_export_id_insert(id, dense_len, sparse_nonempty, dup_id) {
        Ok(true) => Ok(DagNameInsertAction::PushDense),
        Ok(false) => Ok(DagNameInsertAction::InsertSparse),
        Err(_) => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Decode a level's cached `u32` natural value (`u32::MAX` sentinel -> `None`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(v) => raw_nat != u32::MAX && v == (raw_nat as u64),
            None => raw_nat == u32::MAX,
        }
))]
pub const fn dag_lvl_nat(raw_nat: u32) -> Option<u64> {
    if raw_nat == u32::MAX {
        None
    } else {
        Some(raw_nat as u64)
    }
}

/// Compute `Succ` saturated natural level depth (`u32::MAX` stays `u32::MAX`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        prev == u32::MAX ==> res == u32::MAX,
        prev < u32::MAX ==> res == prev + 1u32,
))]
pub const fn dag_level_nat_succ(prev: u32) -> u32 {
    if prev == u32::MAX {
        u32::MAX
    } else {
        prev + 1u32
    }
}

/// Verify acyclicity, compute canonical `ExportLevel` + `nat_val` + BLAKE3 digest for
/// non-`Param` levels, and reject duplicate level IDs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> !dup_id,
        match res {
            Ok(DagLevelIngestPlan::Ready { level, nat_val: _, digest }) => {
                digest@.len() == 32 && match level { ExportLevel::Param(_) => false, _ => true }
            },
            Ok(DagLevelIngestPlan::NeedParamHash { name_id: _ }) => {
                match rl { RawParsedLevel::Param(_) => true, _ => false }
            },
            Err(_) => true,
        }
))]
pub fn dag_ingest_level_record(
    id: u64,
    rl: RawParsedLevel,
    a_info: Option<(u32, [u8; 32])>,
    b_digest: Option<[u8; 32]>,
    param_name: Option<u32>,
    dup_id: bool,
) -> Result<DagLevelIngestPlan, OptionBDagCoreError> {
    if dup_id {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    match rl {
        RawParsedLevel::Succ(a) => {
            if verify_export_dag_ref_acyclic(id, a, a_info.is_some()).is_err() {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let (a_nat, a_dig) = match a_info {
                Some(pair) => pair,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let dig = optb_hash_level_succ(&a_dig);
            Ok(DagLevelIngestPlan::Ready {
                level: ExportLevel::Succ(a),
                nat_val: dag_level_nat_succ(a_nat),
                digest: dig,
            })
        }
        RawParsedLevel::Max(a, b) => {
            if verify_export_dag_ref_acyclic(id, a, a_info.is_some()).is_err()
                || verify_export_dag_ref_acyclic(id, b, b_digest.is_some()).is_err()
            {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let (_, a_dig) = match a_info {
                Some(pair) => pair,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let b_dig = match b_digest {
                Some(d) => d,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let dig = optb_hash_level_binary(false, &a_dig, &b_dig);
            Ok(DagLevelIngestPlan::Ready {
                level: ExportLevel::Max(a, b),
                nat_val: u32::MAX,
                digest: dig,
            })
        }
        RawParsedLevel::IMax(a, b) => {
            if verify_export_dag_ref_acyclic(id, a, a_info.is_some()).is_err()
                || verify_export_dag_ref_acyclic(id, b, b_digest.is_some()).is_err()
            {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let (_, a_dig) = match a_info {
                Some(pair) => pair,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let b_dig = match b_digest {
                Some(d) => d,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let dig = optb_hash_level_binary(true, &a_dig, &b_dig);
            Ok(DagLevelIngestPlan::Ready {
                level: ExportLevel::IMax(a, b),
                nat_val: u32::MAX,
                digest: dig,
            })
        }
        RawParsedLevel::Param(_) => match param_name {
            Some(name_id) => Ok(DagLevelIngestPlan::NeedParamHash { name_id }),
            None => Err(OptionBDagCoreError::ParseInvalid),
        },
    }
}

/// Unpack and validate a `RawParsedExpr::Binder` into a [`DagBinderPlan`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(plan) => {
                (plan.kind_tag >= 2u8 ==> plan.val.is_some())
                    && plan.ty == b.ty
                    && plan.body == b.body
                    && plan.nondep == b.nondep
            },
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn dag_check_binder_fields(
    bk: u8,
    b: &ParsedBinderObj,
    resolved_name: Option<u32>,
) -> Result<DagBinderPlan, OptionBDagCoreError> {
    let binder_name = if b.name.is_some() {
        match resolved_name {
            Some(n) => n,
            None => return Err(OptionBDagCoreError::ParseInvalid),
        }
    } else {
        0u32
    };
    let binder_info = BinderInfo::from_tag(b.binder_info_tag);
    if bk >= 2u8 && b.val.is_none() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(DagBinderPlan {
        kind_tag: bk,
        binder_name,
        binder_info,
        ty: b.ty,
        val: b.val,
        body: b.body,
        nondep: b.nondep,
    })
}

/// Verify acyclicity for an expression child reference (`ref_id < expr_id` and exists).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (exists && (expr_id == 0u64 || ref_id < expr_id)),
))]
pub const fn dag_check_expr_ref_acyclic(
    expr_id: u64,
    ref_id: u64,
    exists: bool,
) -> Result<(), OptionBDagCoreError> {
    if !exists {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if expr_id != 0u64 && ref_id >= expr_id {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(())
}

/// Compute BLAKE3 Merkle digest for any non-`Const`, non-`Proj` `ExportExpr`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(d)) => d@.len() == 32,
            Ok(None) => {
                match tag {
                    DagExprTag::Const | DagExprTag::Proj => true,
                    _ => false,
                }
            },
            Err(_) => true,
        }
))]
pub fn dag_hash_expr_simple(
    tag: DagExprTag,
    bvar_val: u64,
    d0: Option<[u8; 32]>,
    d1: Option<[u8; 32]>,
    d2: Option<[u8; 32]>,
    lit_bytes: &[u8],
) -> Result<Option<[u8; 32]>, OptionBDagCoreError> {
    match tag {
        DagExprTag::BVar => Ok(Some(optb_hash_expr_bvar(bvar_val))),
        DagExprTag::Sort => match d0 {
            Some(ld) => Ok(Some(optb_hash_expr_sort(&ld))),
            None => Err(OptionBDagCoreError::ParseInvalid),
        },
        DagExprTag::App => match (d0, d1) {
            (Some(a), Some(b)) => Ok(Some(optb_hash_expr_bin(0u8, &a, &b))),
            _ => Err(OptionBDagCoreError::ParseInvalid),
        },
        DagExprTag::Lam => match (d0, d1) {
            (Some(a), Some(b)) => Ok(Some(optb_hash_expr_bin(1u8, &a, &b))),
            _ => Err(OptionBDagCoreError::ParseInvalid),
        },
        DagExprTag::ForallE => match (d0, d1) {
            (Some(a), Some(b)) => Ok(Some(optb_hash_expr_bin(2u8, &a, &b))),
            _ => Err(OptionBDagCoreError::ParseInvalid),
        },
        DagExprTag::LetE => match (d0, d1, d2) {
            (Some(t), Some(v), Some(b)) => Ok(Some(optb_hash_expr_let(&t, &v, &b))),
            _ => Err(OptionBDagCoreError::ParseInvalid),
        },
        DagExprTag::MData => match d0 {
            Some(inner) => Ok(Some(inner)),
            None => Err(OptionBDagCoreError::ParseInvalid),
        },
        DagExprTag::NatVal => Ok(Some(optb_hash_expr_lit(false, lit_bytes))),
        DagExprTag::StrVal => Ok(Some(optb_hash_expr_lit(true, lit_bytes))),
        DagExprTag::Const | DagExprTag::Proj => Ok(None),
    }
}

/// Compute BLAKE3 Merkle digest for any non-`Param` `ExportLevel`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(d)) => d@.len() == 32,
            Ok(None) => match lvl { ExportLevel::Param(_) => true, _ => false },
            Err(_) => true,
        }
))]
pub fn dag_hash_level_nonparam(
    lvl: ExportLevel,
    d0: Option<[u8; 32]>,
    d1: Option<[u8; 32]>,
) -> Result<Option<[u8; 32]>, OptionBDagCoreError> {
    match lvl {
        ExportLevel::Zero => Ok(Some(optb_hash_level_zero())),
        ExportLevel::Succ(_) => match d0 {
            Some(a) => Ok(Some(optb_hash_level_succ(&a))),
            None => Err(OptionBDagCoreError::ParseInvalid),
        },
        ExportLevel::Max(_, _) => match (d0, d1) {
            (Some(a), Some(b)) => Ok(Some(optb_hash_level_binary(false, &a, &b))),
            _ => Err(OptionBDagCoreError::ParseInvalid),
        },
        ExportLevel::IMax(_, _) => match (d0, d1) {
            (Some(a), Some(b)) => Ok(Some(optb_hash_level_binary(true, &a, &b))),
            _ => Err(OptionBDagCoreError::ParseInvalid),
        },
        ExportLevel::Param(_) => Ok(None),
    }
}

/// Verify and unpack declaration scalars for `build_decl`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(plan) => {
                !dup_decl
                    && has_name
                    && has_val == spec_export_decl_kind_requires_value(kind)
                    && (spec_export_decl_kind_tag(kind) == 4u8 ==> plan.quot_kind.is_some())
                    && (spec_export_decl_kind_tag(kind) == 6u8 ==> plan.induct_export_id.is_some())
            },
            Err(_) => true,
        }
))]
pub fn dag_verify_decl_build_scalars(
    kind: ExportDeclKind,
    sc: &ParsedDeclScalars,
    has_name: bool,
    has_val: bool,
    dup_decl: bool,
    lps: &[u32],
) -> Result<DagDeclBuildPlan, OptionBDagCoreError> {
    match verify_decl_scalars_admission(kind, sc, has_name, has_val, dup_decl, lps) {
        Ok(_w) => {}
        Err(e) => return Err(e),
    }
    let type_expr = match sc.ids[1] {
        Some(te) => te,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    let hints = match sc.hints {
        Some(h) => h,
        None => ReducibilityHint::Regular(0u32),
    };
    if let ExportDeclKind::Quot = kind {
        if sc.quot_kind.is_none() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    }
    if let ExportDeclKind::Ctor = kind {
        if sc.ids[3].is_none() {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    }
    Ok(DagDeclBuildPlan {
        type_expr,
        hints,
        quot_kind: sc.quot_kind,
        induct_export_id: sc.ids[3],
        num_params: sc.nums[0],
        num_indices: sc.nums[1],
        num_fields: sc.nums[2],
        num_motives: sc.nums[3],
        num_minors: sc.nums[4],
        num_nested: sc.nums[5],
        cidx: sc.nums[6],
        is_rec: sc.bools[1],
        is_reflexive: sc.bools[2],
        k: sc.bools[3],
    })
}

/// Classify a declaration detail shape into [`IndBlockMemberKind`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        is_ind ==> res == IndBlockMemberKind::Ind,
        (!is_ind && is_rec) ==> res == IndBlockMemberKind::Rec,
        (!is_ind && !is_rec && is_ctor) ==> res == IndBlockMemberKind::Ctor,
        (!is_ind && !is_rec && !is_ctor) ==> res == IndBlockMemberKind::NonInductive,
))]
pub const fn dag_classify_ind_block_member(
    is_ind: bool,
    is_rec: bool,
    is_ctor: bool,
) -> IndBlockMemberKind {
    if is_ind {
        IndBlockMemberKind::Ind
    } else if is_rec {
        IndBlockMemberKind::Rec
    } else if is_ctor {
        IndBlockMemberKind::Ctor
    } else {
        IndBlockMemberKind::NonInductive
    }
}

/// Sole authorized constructor for [`VerifiedDagExprTableWitness`].
///
/// Validates non-empty ingestion, raw payload bounds, root table invariants
/// (`name_count >= 1`, `level_count >= 1`, `top_level_decl_count <= decl_count`),
/// and non-zero export BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_table_witness_valid(w)
                    && any_record
                    && spec_table_witness_names(w) == name_count
                    && spec_table_witness_levels(w) == level_count
                    && spec_table_witness_exprs(w) == expr_count
                    && spec_table_witness_decls(w) == decl_count
                    && spec_table_witness_top_decls(w) == top_level_decl_count
                    && spec_table_witness_raw_len(w) == raw_len
                    && spec_table_witness_max_bytes(w) == max_bytes
                    && spec_digest_eq(spec_table_witness_raw_b3(w), raw_blake3@)
            },
            Err(_) => {
                !any_record
                    || raw_len == 0usize
                    || raw_len > max_bytes
                    || name_count < OPTB_MIN_NAME_COUNT
                    || level_count < OPTB_MIN_LEVEL_COUNT
                    || top_level_decl_count > decl_count
                    || !spec_digest32_nonzero(raw_blake3@)
            }
        }
))]
pub fn dag_verify_expr_table_final(
    any_record: bool,
    name_count: usize,
    level_count: usize,
    expr_count: usize,
    decl_count: usize,
    top_level_decl_count: usize,
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
) -> Result<VerifiedDagExprTableWitness, OptionBDagCoreError> {
    if !any_record {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    match check_export_raw_len(raw_len, max_bytes) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if name_count < OPTB_MIN_NAME_COUNT
        || level_count < OPTB_MIN_LEVEL_COUNT
        || top_level_decl_count > decl_count
    {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if !optb_digest32_nonzero(&raw_blake3) {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(VerifiedDagExprTableWitness {
        name_count,
        level_count,
        expr_count,
        decl_count,
        top_level_decl_count,
        raw_len,
        max_bytes,
        raw_blake3,
    })
}

/// Verify table invariants AND `meta.format.version` in one call, minting
/// [`VerifiedDagExprTableWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_table_witness_valid(w)
                    && spec_table_witness_names(w) == name_count
                    && spec_table_witness_levels(w) == level_count
                    && spec_table_witness_exprs(w) == expr_count
                    && spec_table_witness_decls(w) == decl_count
                    && spec_table_witness_top_decls(w) == top_level_decl_count
                    && spec_table_witness_raw_len(w) == raw_len
                    && spec_table_witness_max_bytes(w) == max_bytes
                    && spec_digest_eq(spec_table_witness_raw_b3(w), raw_blake3@)
            },
            Err(_) => true,
        }
))]
pub fn dag_verify_table_and_meta(
    format_version: &[u8],
    name_count: usize,
    level_count: usize,
    expr_count: usize,
    decl_count: usize,
    top_level_decl_count: usize,
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
) -> Result<VerifiedDagExprTableWitness, OptionBDagCoreError> {
    match verify_export_dag_meta_record(format_version, raw_len, max_bytes) {
        Ok(_mw) => {}
        Err(e) => return Err(e),
    }
    dag_verify_expr_table_final(
        true,
        name_count,
        level_count,
        expr_count,
        decl_count,
        top_level_decl_count,
        raw_len,
        max_bytes,
        raw_blake3,
    )
}

/// Test whether permitted-axiom bit `idx` (`0..3`) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        idx < 3usize,
    ensures
        res <==> ((mask & (1u8 << (idx as u8))) != 0u8),
))]
pub const fn dag_ax_bit(mask: u8, idx: usize) -> bool {
    (mask & (1u8 << (idx as u8))) != 0u8
}

/// Classify a pinned-axiom verification check into `Admitted(bit)`, `Forbidden`, or `ForgedDigest`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            DagAxiomCheckOutcome::Admitted(bit) => bit <= OPTB_PERMITTED_AXIOM_MASK_MAX,
            DagAxiomCheckOutcome::Forbidden | DagAxiomCheckOutcome::ForgedDigest => true,
        }
))]
pub fn dag_ax_cls(
    name: &[u8],
    actual: &[u8; 32],
    expected: Option<&[u8; 32]>,
) -> DagAxiomCheckOutcome {
    let (ok_n, ok_p, bit) = optb_classify_axiom_pin(name, actual, expected);
    if !ok_n {
        DagAxiomCheckOutcome::Forbidden
    } else if !ok_p {
        DagAxiomCheckOutcome::ForgedDigest
    } else if bit <= 0x07u8 {
        DagAxiomCheckOutcome::Admitted(bit)
    } else {
        DagAxiomCheckOutcome::Forbidden
    }
}

// ============================================================================
// Section 6: Structural AST/Level Matching, Deps, Merkle/Detail & Audit Core
// ============================================================================

/// Bounded single step of `MData` stripping (`hop < MAX_OPTB_MDATA_HOPS`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (hop < MAX_OPTB_MDATA_HOPS && is_mdata) ==> (res.0 == inner && res.1),
        (hop >= MAX_OPTB_MDATA_HOPS || !is_mdata) ==> (res.0 == cur && !res.1),
))]
pub const fn dag_mdata_unwrap_step(
    hop: usize,
    is_mdata: bool,
    cur: u64,
    inner: u64,
) -> (u64, bool) {
    if hop < MAX_OPTB_MDATA_HOPS && is_mdata {
        (inner, true)
    } else {
        (cur, false)
    }
}

/// Pack the child expression IDs of any `ExportExpr` into a fixed 3-slot stack array.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 == spec_expr_tag_arity(tag),
        res.1 <= 3usize,
))]
pub const fn dag_expr_kids_pack(tag: DagExprTag, a: u64, b: u64, c: u64) -> ([u64; 3], usize) {
    match tag {
        DagExprTag::App | DagExprTag::Lam | DagExprTag::ForallE => ([a, b, 0u64], 2usize),
        DagExprTag::LetE => ([a, b, c], 3usize),
        DagExprTag::Proj | DagExprTag::MData => ([a, 0u64, 0u64], 1usize),
        DagExprTag::BVar
        | DagExprTag::Sort
        | DagExprTag::Const
        | DagExprTag::NatVal
        | DagExprTag::StrVal => ([0u64, 0u64, 0u64], 0usize),
    }
}

/// Return the canonical Lean constant name for an `ExportLit` dependency (`"Nat"` or `"String"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_lit_nm(is_str: bool) -> &'static str {
    if is_str {
        "String"
    } else {
        "Nat"
    }
}

/// Bounded AST constant-visitor node counter step.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => next <= max_nodes && next >= visited,
            Err(OptionBDagCoreError::DepthExceeded) => true,
            Err(_) => false,
        }
))]
pub const fn dag_ast_step(visited: usize, max_nodes: usize) -> Result<usize, OptionBDagCoreError> {
    let next = if visited == usize::MAX {
        usize::MAX
    } else {
        visited + 1usize
    };
    if next > max_nodes {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    Ok(next)
}

/// Verified structural universe-level match step with recursion depth enforcement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        depth > MAX_NOSTD_EXPR_DEPTH ==> res == DagLevelMatchAction::Mismatch,
        match res {
            DagLevelMatchAction::RecurseOne(_, nd) | DagLevelMatchAction::RecurseTwo(_, _, nd) => {
                depth <= MAX_NOSTD_EXPR_DEPTH && nd == depth + 1usize
            },
            DagLevelMatchAction::Matched => depth <= MAX_NOSTD_EXPR_DEPTH,
            DagLevelMatchAction::Mismatch => true,
        }
))]
pub fn dag_match_level_step(
    depth: usize,
    act: Option<ExportLevel>,
    exp_tag: DagLevelAstTag,
    param_name_matches: bool,
) -> DagLevelMatchAction {
    let nd = match check_export_expr_depth(depth) {
        Ok(x) => x,
        Err(_) => return DagLevelMatchAction::Mismatch,
    };
    match (act, exp_tag) {
        (Some(ExportLevel::Zero), DagLevelAstTag::Zero) => DagLevelMatchAction::Matched,
        (Some(ExportLevel::Succ(a)), DagLevelAstTag::Succ) => {
            DagLevelMatchAction::RecurseOne(a, nd)
        }
        (Some(ExportLevel::Max(a1, a2)), DagLevelAstTag::Max) => {
            DagLevelMatchAction::RecurseTwo(a1, a2, nd)
        }
        (Some(ExportLevel::IMax(a1, a2)), DagLevelAstTag::IMax) => {
            DagLevelMatchAction::RecurseTwo(a1, a2, nd)
        }
        (Some(ExportLevel::Param(_)), DagLevelAstTag::Param) => {
            if param_name_matches {
                DagLevelMatchAction::Matched
            } else {
                DagLevelMatchAction::Mismatch
            }
        }
        _ => DagLevelMatchAction::Mismatch,
    }
}

/// Verified structural expression AST match step with recursion depth enforcement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        depth > MAX_NOSTD_EXPR_DEPTH ==> res == DagAstMatchAction::Mismatch,
        !spec_expr_ast_tags_compatible(act_tag, exp_tag) ==> res == DagAstMatchAction::Mismatch,
        match res {
            DagAstMatchAction::CheckOne(_, nd)
            | DagAstMatchAction::CheckPair(_, _, nd)
            | DagAstMatchAction::CheckTriple(_, _, _, nd) => {
                depth <= MAX_NOSTD_EXPR_DEPTH && nd == depth + 1usize
            },
            DagAstMatchAction::Matched | DagAstMatchAction::CheckConstLevels => {
                depth <= MAX_NOSTD_EXPR_DEPTH && spec_expr_ast_tags_compatible(act_tag, exp_tag)
            },
            DagAstMatchAction::Mismatch => true,
        }
))]
pub fn dag_match_ast_step(
    depth: usize,
    act_tag: DagExprTag,
    act_a: u64,
    act_b: u64,
    act_c: u64,
    exp_tag: DagAstTag,
    exp_u64: u64,
    name_eq: bool,
    str_eq: bool,
    sort_nat_eq: bool,
    lvl_len_eq: bool,
) -> DagAstMatchAction {
    let nd = match check_export_expr_depth(depth) {
        Ok(x) => x,
        Err(_) => return DagAstMatchAction::Mismatch,
    };
    match (act_tag, exp_tag) {
        (DagExprTag::App, DagAstTag::App)
        | (DagExprTag::Lam, DagAstTag::Lam)
        | (DagExprTag::ForallE, DagAstTag::ForallE) => {
            DagAstMatchAction::CheckPair(act_a, act_b, nd)
        }
        (DagExprTag::LetE, DagAstTag::LetE) => {
            DagAstMatchAction::CheckTriple(act_a, act_b, act_c, nd)
        }
        (DagExprTag::Proj, DagAstTag::Proj) => {
            if name_eq && act_b == exp_u64 {
                DagAstMatchAction::CheckOne(act_a, nd)
            } else {
                DagAstMatchAction::Mismatch
            }
        }
        (DagExprTag::BVar, DagAstTag::BVar) => {
            if act_a == exp_u64 {
                DagAstMatchAction::Matched
            } else {
                DagAstMatchAction::Mismatch
            }
        }
        (DagExprTag::Sort, DagAstTag::Sort) => {
            if sort_nat_eq {
                DagAstMatchAction::Matched
            } else {
                DagAstMatchAction::Mismatch
            }
        }
        (DagExprTag::NatVal, DagAstTag::NatVal) | (DagExprTag::StrVal, DagAstTag::StrVal) => {
            if str_eq {
                DagAstMatchAction::Matched
            } else {
                DagAstMatchAction::Mismatch
            }
        }
        (DagExprTag::Const, DagAstTag::Const) => {
            if name_eq {
                DagAstMatchAction::Matched
            } else {
                DagAstMatchAction::Mismatch
            }
        }
        (DagExprTag::Const, DagAstTag::ConstLevels) => {
            if name_eq && lvl_len_eq {
                DagAstMatchAction::CheckConstLevels
            } else {
                DagAstMatchAction::Mismatch
            }
        }
        _ => DagAstMatchAction::Mismatch,
    }
}

/// Verify monomorphic declaration resolution (`actual_kind == expected_kind`, `lps == []`, has value).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            spec_export_decl_kind_tag(actual_kind) == spec_export_decl_kind_tag(expected_kind)
                && lps@.len() == 0
                && has_val
        ),
))]
pub fn dag_mono_ok(
    actual_kind: ExportDeclKind,
    expected_kind: ExportDeclKind,
    lps: &[u32],
    has_val: bool,
) -> Result<(), OptionBDagCoreError> {
    if actual_kind.tag() != expected_kind.tag() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if !has_val {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    match verify_decl_checked(actual_kind, lps, has_val, true) {
        Ok(_) => Ok(()),
        Err(e) => Err(e),
    }
}

/// Compute next capacity for byte-list evaluator task/let stacks without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        grow >= slack,
    ensures
        res == spec_be_next_cap(len, cur_cap, slack, grow),
        res >= cur_cap,
))]
pub const fn dag_be_next_buf_cap(len: usize, cur_cap: usize, slack: usize, grow: usize) -> usize {
    if len <= usize::MAX - slack && len <= usize::MAX - grow && len + slack > cur_cap {
        len + grow
    } else {
        cur_cap
    }
}

/// Determine whether a `Const` node in the byte-list evaluator may unfold its definition value.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> (
            !strict_no_unfold
                && is_def
                && lp_len == 0usize
                && val_expr.is_some()
        ),
))]
pub const fn dag_be_unfold(
    strict_no_unfold: bool,
    is_def: bool,
    lp_len: usize,
    val_expr: Option<u64>,
) -> Option<u64> {
    if !strict_no_unfold && is_def && lp_len == 0usize {
        val_expr
    } else {
        None
    }
}

/// Compute next capacity for the byte-list evaluator task stack.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= cur_cap,
))]
pub const fn dag_be_grow_task(len: usize, cur_cap: usize) -> usize {
    dag_be_next_buf_cap(len, cur_cap, OPTB_BE_TASK_SLACK, OPTB_BE_STACK_GROW)
}

/// Compute next capacity for the byte-list evaluator let-env stack.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= cur_cap,
))]
pub const fn dag_be_grow_let(len: usize, cur_cap: usize) -> usize {
    dag_be_next_buf_cap(len, cur_cap, OPTB_BE_LET_SLACK, OPTB_BE_STACK_GROW)
}

/// Encode both head and tail byte slices for any `DeclDetail` variant in one call.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.head_len <= 48usize,
        res.tail_len <= 33usize,
))]
pub fn dag_encode_detail_bytes(
    kind: ExportDeclKind,
    mode: DeclHashMode,
    hints: Option<ReducibilityHint>,
    qk: Option<QuotKind>,
    nums: [u64; 5],
    flags: [bool; 2],
) -> DagDetailBytes {
    let (head, head_len) = dag_encode_decl_detail_head(kind, mode, hints, qk, nums[0], nums[1]);
    let (tail, tail_len) = match kind {
        ExportDeclKind::Ind => {
            dag_encode_decl_detail_tail(kind, nums[4], 0u64, 0u64, 0u64, flags[0], flags[1])
        }
        ExportDeclKind::Ctor => {
            dag_encode_decl_detail_tail(kind, nums[0], nums[1], nums[2], 0u64, false, false)
        }
        ExportDeclKind::Rec => {
            dag_encode_decl_detail_tail(kind, nums[0], nums[1], nums[2], nums[3], flags[0], false)
        }
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot => ([0u8; 33], 0usize),
    };
    DagDetailBytes {
        head,
        head_len,
        tail,
        tail_len,
        names_first: dag_detail_names_before_scalars(mode),
    }
}

/// Compact tuple constructor for [`DagDeclAuditRow`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_audit_row(
    name: u32,
    kind: ExportDeclKind,
    flags: [bool; 5],
    quot_kind: Option<QuotKind>,
    spans: [usize; 6],
    nums: [u64; 4],
    induct_name: u32,
    rules_ok: bool,
) -> DagDeclAuditRow {
    DagDeclAuditRow {
        name,
        kind,
        in_protected_ns: flags[0],
        is_authorized: flags[1],
        has_value: flags[2],
        is_pinned_nested: flags[3],
        quot_kind,
        quot_name_ok: flags[4],
        lp_start: spans[0],
        lp_len: spans[1],
        num_params: nums[0],
        num_nested: nums[1],
        num_fields: nums[2],
        cidx: nums[3],
        induct_name,
        all_start: spans[2],
        all_len: spans[3],
        ctors_start: spans[4],
        ctors_len: spans[5],
        rules_ok,
    }
}

/// Compact binder decoder returning `(kind_tag, binder_name, binder_info, ty, val_or_0, body, nondep)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_decode_binder(
    bk: u8,
    b: &ParsedBinderObj,
    resolved_name: Option<u32>,
) -> Result<(u8, u32, BinderInfo, u64, u64, u64, bool), OptionBDagCoreError> {
    let bp = match dag_check_binder_fields(bk, b, resolved_name) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let val = match bp.val {
        Some(v) => v,
        None => 0u64,
    };
    Ok((
        bp.kind_tag,
        bp.binder_name,
        bp.binder_info,
        bp.ty,
        val,
        bp.body,
        bp.nondep,
    ))
}

/// Compact declaration scalar admission returning `(type_expr, hints, quot_kind, induct_id)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_check_decl_and_unpack(
    kind: ExportDeclKind,
    sc: &ParsedDeclScalars,
    has_name: bool,
    has_val: bool,
    dup_decl: bool,
    lps: &[u32],
) -> Result<(u64, ReducibilityHint, QuotKind, u64), OptionBDagCoreError> {
    let pl = match dag_verify_decl_build_scalars(kind, sc, has_name, has_val, dup_decl, lps) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let qk = match pl.quot_kind {
        Some(q) => q,
        None => QuotKind::Type,
    };
    let ind = match pl.induct_export_id {
        Some(x) => x,
        None => 0u64,
    };
    Ok((pl.type_expr, pl.hints, qk, ind))
}

/// Linear lookup of a declaration audit row by canonical `name` ID.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(idx) => idx < rows@.len() && rows@[idx as int].name == target_name,
            None => true,
        }
))]
pub fn dag_find_audit_row(rows: &[DagDeclAuditRow], target_name: u32) -> Option<usize> {
    let n = rows.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == rows@.len(),
            0usize <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        if rows[i].name == target_name {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Checked slice range helper for audit pools (`start + len <= pool.len()`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e)) => s == start && e == start + len && e <= pool_len,
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub const fn dag_checked_pool_range(
    start: usize,
    len: usize,
    pool_len: usize,
) -> Result<(usize, usize), OptionBDagCoreError> {
    if start > pool_len || len > pool_len - start {
        Err(OptionBDagCoreError::ParseInvalid)
    } else {
        Ok((start, start + len))
    }
}

/// Batch Verus audit of EVERY declaration header and EVERY `Ind`/`Ctor`/`Rec`
/// cross-declaration invariant over flattened POD tables.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_audit_all(
    rows: &[DagDeclAuditRow],
    lp_pool: &[u32],
    all_pool: &[u32],
    ctors_pool: &[u32],
) -> Result<(), OptionBDagCoreError> {
    let n = rows.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == rows@.len(),
            0usize <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        let r = rows[i];
        let (ls, le) = match dag_checked_pool_range(r.lp_start, r.lp_len, lp_pool.len()) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let lps = &lp_pool[ls..le];
        let (as_, ae) = match dag_checked_pool_range(r.all_start, r.all_len, all_pool.len()) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let all = &all_pool[as_..ae];
        let (cs, ce) = match dag_checked_pool_range(r.ctors_start, r.ctors_len, ctors_pool.len()) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let ctors = &ctors_pool[cs..ce];
        let ind_s = if dag_kind_is_ind(r.kind) {
            Some((
                r.num_nested,
                r.is_pinned_nested,
                optb_u32_slice_contains(all, r.name),
            ))
        } else {
            None
        };
        match verify_decl_audit_header(
            r.in_protected_ns,
            r.is_authorized,
            r.kind,
            lps,
            r.has_value,
            r.quot_kind,
            r.quot_name_ok,
            ind_s,
        ) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        if dag_kind_is_ind(r.kind) {
            let mut si: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= si <= all@.len(),
                decreases all@.len() - si,
            ))]
            while si < all.len() {
                let sib_idx = match dag_find_audit_row(rows, all[si]) {
                    Some(x) => x,
                    None => return Err(OptionBDagCoreError::ParseInvalid),
                };
                let sd = rows[sib_idx];
                if !dag_kind_is_ind(sd.kind) {
                    return Err(OptionBDagCoreError::ParseInvalid);
                }
                let (sls, sle) = match dag_checked_pool_range(sd.lp_start, sd.lp_len, lp_pool.len())
                {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (sas, sae) =
                    match dag_checked_pool_range(sd.all_start, sd.all_len, all_pool.len()) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                match verify_ind_sib_cross(
                    lps,
                    r.num_params,
                    all,
                    r.num_nested,
                    &lp_pool[sls..sle],
                    sd.num_params,
                    &all_pool[sas..sae],
                    sd.num_nested,
                    sd.is_pinned_nested,
                ) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                si = si + 1usize;
            }
            let mut ci: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= ci <= ctors@.len(),
                decreases ctors@.len() - ci,
            ))]
            while ci < ctors.len() {
                let c_idx = match dag_find_audit_row(rows, ctors[ci]) {
                    Some(x) => x,
                    None => return Err(OptionBDagCoreError::ParseInvalid),
                };
                let cd = rows[c_idx];
                if !dag_kind_is_ctor(cd.kind) {
                    return Err(OptionBDagCoreError::ParseInvalid);
                }
                let (cls, cle) = match dag_checked_pool_range(cd.lp_start, cd.lp_len, lp_pool.len())
                {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                match verify_ind_ctor_cross(
                    r.name,
                    lps,
                    r.num_params,
                    ci,
                    &lp_pool[cls..cle],
                    cd.induct_name,
                    cd.cidx,
                    cd.num_params,
                ) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                ci = ci + 1usize;
            }
        } else if dag_kind_is_ctor(r.kind) {
            let p_idx = match dag_find_audit_row(rows, r.induct_name) {
                Some(x) => x,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let pd = rows[p_idx];
            if !dag_kind_is_ind(pd.kind) {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let (pls, ple) = match dag_checked_pool_range(pd.lp_start, pd.lp_len, lp_pool.len()) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (pcs, pce) =
                match dag_checked_pool_range(pd.ctors_start, pd.ctors_len, ctors_pool.len()) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
            match verify_ctor_parent_cross(
                r.has_value,
                r.name,
                lps,
                r.num_params,
                r.cidx,
                &lp_pool[pls..ple],
                pd.num_params,
                &ctors_pool[pcs..pce],
            ) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        } else if dag_kind_has_rec_rules(r.kind) {
            if all.len() == 0usize {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let p_idx = match dag_find_audit_row(rows, all[0usize]) {
                Some(x) => x,
                None => return Err(OptionBDagCoreError::ParseInvalid),
            };
            let pd = rows[p_idx];
            if !dag_kind_is_ind(pd.kind) {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let (pas, pae) = match dag_checked_pool_range(pd.all_start, pd.all_len, all_pool.len())
            {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            match verify_rec_parent_cross(
                r.has_value,
                r.num_params,
                all,
                pd.num_params,
                &all_pool[pas..pae],
                pd.num_nested,
                r.is_pinned_nested,
                pd.is_pinned_nested,
                r.rules_ok,
            ) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Return `true` iff `DeclHashMode` orders name slices before scalar payloads (`MeaningClosure`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> match mode {
            DeclHashMode::MeaningClosure => true,
            DeclHashMode::OptB | DeclHashMode::Nld1Closure => false,
        },
))]
pub const fn dag_detail_names_before_scalars(mode: DeclHashMode) -> bool {
    match mode {
        DeclHashMode::MeaningClosure => true,
        DeclHashMode::OptB | DeclHashMode::Nld1Closure => false,
    }
}

/// Encode the leading tag/scalar bytes for any `DeclDetail` variant into a fixed stack buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 48usize,
))]
pub fn dag_encode_decl_detail_head(
    kind: ExportDeclKind,
    mode: DeclHashMode,
    hints: Option<ReducibilityHint>,
    qk: Option<QuotKind>,
    np: u64,
    ni: u64,
) -> ([u8; 48], usize) {
    let mut out = [0u8; 48];
    match kind {
        ExportDeclKind::Axiom
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Def
        | ExportDeclKind::Quot => optb_encode_detail_leaf(kind, mode, hints, qk),
        ExportDeclKind::Ind => {
            let (buf, n) = optb_encode_ind_head(mode, np, ni);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= 36usize,
                    0usize <= i <= n,
                decreases n - i,
            ))]
            while i < n {
                out[i] = buf[i];
                i = i + 1usize;
            }
            (out, n)
        }
        ExportDeclKind::Ctor | ExportDeclKind::Rec => {
            let (buf, n) = optb_encode_detail_tag(kind, mode);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= 20usize,
                    0usize <= i <= n,
                decreases n - i,
            ))]
            while i < n {
                out[i] = buf[i];
                i = i + 1usize;
            }
            (out, n)
        }
    }
}

/// Encode the scalar tail bytes for `Ind` (10B), `Ctor` (24B), or `Rec` (33B).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 33usize,
))]
pub fn dag_encode_decl_detail_tail(
    kind: ExportDeclKind,
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    f0: bool,
    f1: bool,
) -> ([u8; 33], usize) {
    let mut out = [0u8; 33];
    match kind {
        ExportDeclKind::Ind => {
            let buf = optb_encode_ind_tail(f0, f1, a);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= 10usize,
                decreases 10usize - i,
            ))]
            while i < 10usize {
                out[i] = buf[i];
                i = i + 1usize;
            }
            (out, 10usize)
        }
        ExportDeclKind::Ctor => {
            let buf = optb_encode_ctor_nums(a, b, c);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= 24usize,
                decreases 24usize - i,
            ))]
            while i < 24usize {
                out[i] = buf[i];
                i = i + 1usize;
            }
            (out, 24usize)
        }
        ExportDeclKind::Rec => {
            let buf = optb_encode_rec_scalars(a, b, c, d, f0);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= i <= 33usize,
                decreases 33usize - i,
            ))]
            while i < 33usize {
                out[i] = buf[i];
                i = i + 1usize;
            }
            (out, 33usize)
        }
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot => (out, 0usize),
    }
}

/// Fail-closed kind check for computing `PINNED_NESTED_DETAIL_DOMAIN` digest (`Ind`/`Ctor`/`Rec`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_nested_detail_kind(kind),
))]
pub const fn dag_nest_kind(kind: ExportDeclKind) -> Result<(), OptionBDagCoreError> {
    match kind {
        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec => Ok(()),
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Verify whether a declaration matches a pinned Lean 4.35 nested `Lean.Syntax` digest pair.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_nest_pin(name: &[u8], merkle_and_detail: Option<([u8; 32], [u8; 32])>) -> bool {
    let kind: PinnedNestedDeclKind = match classify_pinned_lean_syntax_decl(name) {
        Some(k) => k,
        None => return false,
    };
    match merkle_and_detail {
        Some((m, d)) => verify_pinned_nested_decl_digests(kind, &m, &d),
        None => false,
    }
}

/// Return `true` iff a dependency constant is authorized by base pins or value-bound defs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (in_auth || in_vb),
))]
pub const fn dag_dep_ok(in_auth: bool, in_vb: bool) -> bool {
    in_auth || in_vb
}

/// Format an unsigned 64-bit integer into canonical base-10 ASCII digits inside a 20-byte buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        1usize <= res <= 20usize,
))]
pub fn env_u64_to_dec(val: u64, out: &mut [u8; 20]) -> usize {
    if val == 0u64 {
        out[0usize] = 0x30u8;
        return 1usize;
    }
    let mut rev = [0u8; 20];
    let mut n: usize = 0usize;
    let mut v = val;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= n <= 20usize,
            n == 0usize ==> v > 0u64,
        decreases v,
    ))]
    while v > 0u64 && n < 20usize {
        let d = (v % 10u64) as u8;
        rev[n] = 0x30u8 + d;
        n = n + 1usize;
        v = v / 10u64;
    }
    if n == 0usize {
        out[0usize] = 0x30u8;
        return 1usize;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1usize <= n <= 20usize,
            0usize <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        out[i] = rev[n - 1usize - i];
        i = i + 1usize;
    }
    n
}

/// Compute the exact byte length of the JSON-escaped, double-quoted encoding of a UTF-8 byte slice.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= 2usize,
))]
pub fn env_esc_len(src: &[u8]) -> usize {
    let mut total: usize = 2usize;
    let n = src.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            0usize <= i <= n,
            total >= 2usize,
        decreases n - i,
    ))]
    while i < n {
        let b = src[i];
        let add: usize = if b < 0x80u8 {
            let (_, k) = env_escape_json_byte(b);
            k
        } else {
            1usize
        };
        if total <= usize::MAX - add {
            total = total + add;
        } else {
            total = usize::MAX;
        }
        i = i + 1usize;
    }
    total
}

/// Write the JSON-escaped, double-quoted encoding of a UTF-8 byte slice into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= old(out)@.len(),
        final(out)@.len() == old(out)@.len(),
))]
pub fn env_esc_into(src: &[u8], out: &mut [u8]) -> usize {
    let cap = out.len();
    if cap < 2usize {
        return 0usize;
    }
    out[0usize] = 0x22u8;
    let mut pos: usize = 1usize;
    let n = src.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            cap == out@.len(),
            cap >= 2usize,
            0usize <= i <= n,
            1usize <= pos <= cap - 1usize,
        decreases n - i,
    ))]
    while i < n {
        let b = src[i];
        if b < 0x80u8 {
            let (eb, en) = env_escape_json_byte(b);
            if en <= (cap - 1usize) - pos {
                let mut j: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        cap == out@.len(),
                        cap >= 2usize,
                        en <= 6usize,
                        0usize <= j <= en,
                        1usize <= pos,
                        pos + (en - j) <= cap - 1usize,
                    decreases en - j,
                ))]
                while j < en {
                    out[pos] = eb[j];
                    pos = pos + 1usize;
                    j = j + 1usize;
                }
            }
        } else if pos < cap - 1usize {
            out[pos] = b;
            pos = pos + 1usize;
        }
        i = i + 1usize;
    }
    out[pos] = 0x22u8;
    pos + 1usize
}

/// Copy the first `count` bytes of `src` into `dst` at `pos` when space permits.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= old(dst)@.len(),
        count <= src@.len(),
    ensures
        pos <= res <= old(dst)@.len(),
        final(dst)@.len() == old(dst)@.len(),
))]
pub fn env_copy_n_into_buf(dst: &mut [u8], pos: usize, src: &[u8], count: usize) -> usize {
    let cap = dst.len();
    if count > cap - pos {
        return pos;
    }
    let mut p = pos;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cap == dst@.len(),
            count <= src@.len(),
            0usize <= i <= count,
            pos <= p,
            p + (count - i) <= cap,
        decreases count - i,
    ))]
    while i < count {
        dst[p] = src[i];
        p = p + 1usize;
        i = i + 1usize;
    }
    p
}

/// Copy a byte slice into `dst` at `pos` when space permits, returning the updated cursor.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= old(dst)@.len(),
    ensures
        pos <= res <= old(dst)@.len(),
        final(dst)@.len() == old(dst)@.len(),
))]
pub fn env_copy_into_buf(dst: &mut [u8], pos: usize, src: &[u8]) -> usize {
    env_copy_n_into_buf(dst, pos, src, src.len())
}

/// Format the canonical JSON encoding of a `SlotWitnessEntry` into a 96-byte stack buffer.
///
/// For `Stack`, `Const`, `Folded`, and `Dead`, the buffer contains the complete JSON object
/// including closing `}`. For `Reg`, the buffer ends immediately after `"reg":` so the caller
/// appends the JSON-escaped register string and `}`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 96usize,
))]
pub fn env_format_slot_prefix(slot: u32, tag: SlotLocationTag, num: u64) -> ([u8; 96], usize) {
    let mut out = [0u8; 96];
    let mut pos: usize = 0usize;
    pos = env_copy_into_buf(&mut out, pos, "{\"slot\":".as_bytes());
    let mut dbuf = [0u8; 20];
    let dn = env_u64_to_dec(slot as u64, &mut dbuf);
    pos = env_copy_n_into_buf(&mut out, pos, &dbuf, dn);
    pos = env_copy_into_buf(&mut out, pos, ",\"kind\":".as_bytes());
    match tag {
        SlotLocationTag::Reg => {
            pos = env_copy_into_buf(&mut out, pos, "\"reg\",\"reg\":".as_bytes());
        }
        SlotLocationTag::Stack => {
            pos = env_copy_into_buf(&mut out, pos, "\"stack\",\"rbp_offset\":".as_bytes());
            let nn = env_u64_to_dec(num, &mut dbuf);
            pos = env_copy_n_into_buf(&mut out, pos, &dbuf, nn);
            pos = env_copy_into_buf(&mut out, pos, "}".as_bytes());
        }
        SlotLocationTag::Const => {
            pos = env_copy_into_buf(&mut out, pos, "\"const\",\"value\":".as_bytes());
            let nn = env_u64_to_dec(num, &mut dbuf);
            pos = env_copy_n_into_buf(&mut out, pos, &dbuf, nn);
            pos = env_copy_into_buf(&mut out, pos, "}".as_bytes());
        }
        SlotLocationTag::Folded => {
            pos = env_copy_into_buf(&mut out, pos, "\"folded\"}".as_bytes());
        }
        SlotLocationTag::Dead => {
            pos = env_copy_into_buf(&mut out, pos, "\"dead\"}".as_bytes());
        }
    }
    (out, pos)
}

/// Classify a slot `"kind"` tag and return both its [`SlotLocationTag`] and allowed key slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_slot_tag(
    kind_bytes: &[u8],
) -> Result<(SlotLocationTag, &'static [&'static str]), WitnessEnvCoreError> {
    let tag = match env_classify_slot_location_kind(kind_bytes) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    Ok((tag, env_slot_allowed_keys(tag)))
}

/// Canonical diagnostic detail string for any [`OptionBDagCoreError`], preserving
/// `"duplicate declaration"` and `"unsafe safety"` diagnostics across all parse paths.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_err_str(err: OptionBDagCoreError) -> &'static str {
    match err {
        OptionBDagCoreError::DuplicateDecl => "duplicate declaration",
        OptionBDagCoreError::UnsafeDecl => "unsafe safety",
        _ => dag_cursor_err_detail(err),
    }
}

/// Construct the canonical root (anonymous) [`DagNameEntry`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_root_nm() -> DagNameEntry {
    DagNameEntry {
        parent: 0u32,
        is_str: false,
        str_off: 0usize,
        str_len: 0usize,
        num: 0u64,
    }
}

/// Construct a [`DagNameEntry`] from validated interning fields.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_name_entry(
    parent: u32,
    is_str: bool,
    str_off: usize,
    str_len: usize,
    num: u64,
) -> DagNameEntry {
    DagNameEntry {
        parent,
        is_str,
        str_off,
        str_len,
        num,
    }
}

/// Stream a canonical `ExportNameArena` name's BLAKE3 hash wire encoding directly into `h`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_hash_name_core(
    entries: &[DagNameEntry],
    str_buf: &[u8],
    id: u32,
    h: &mut Blake3CoreHasher,
) {
    let mut chain = [0u32; 64];
    let n = dag_name_chain_into(entries, id, &mut chain);
    let len_le = optb_u64_le_bytes(n as u64);
    h.update(&len_le);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 64usize,
            0usize <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        let eid = chain[i] as usize;
        if eid < entries.len() {
            let e = entries[eid];
            if e.is_str {
                let sb = dag_name_entry_bytes(e, str_buf);
                let hdr = optb_encode_name_seg_header(1u8, sb.len(), 0u64);
                h.update(&hdr);
                h.update(sb);
            } else {
                let hdr = optb_encode_name_seg_header(2u8, 0usize, e.num);
                h.update(&hdr);
            }
        }
        i = i + 1usize;
    }
}

/// Compute the exact byte length of the canonical name-hash wire encoding (`u64_len || segs*`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_wire_len(entries: &[DagNameEntry], str_buf: &[u8], id: u32) -> usize {
    let mut chain = [0u32; 64];
    let n = dag_name_chain_into(entries, id, &mut chain);
    let mut total: usize = 8usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 64usize,
            0usize <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        let eid = chain[i] as usize;
        if eid < entries.len() {
            let e = entries[eid];
            let add: usize = if e.is_str {
                let sb = dag_name_entry_bytes(e, str_buf);
                if sb.len() <= usize::MAX - 9usize {
                    9usize + sb.len()
                } else {
                    usize::MAX
                }
            } else {
                9usize
            };
            if total <= usize::MAX - add {
                total = total + add;
            } else {
                total = usize::MAX;
            }
        }
        i = i + 1usize;
    }
    total
}

/// Encode a name's canonical hash wire bytes (`u64_len || (seg_hdr || str_bytes)*`) into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= old(out)@.len(),
        final(out)@.len() == old(out)@.len(),
))]
pub fn dag_wire_into(entries: &[DagNameEntry], str_buf: &[u8], id: u32, out: &mut [u8]) -> usize {
    let mut chain = [0u32; 64];
    let n = dag_name_chain_into(entries, id, &mut chain);
    let len_le = optb_u64_le_bytes(n as u64);
    let mut pos = env_copy_into_buf(out, 0usize, &len_le);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 64usize,
            0usize <= i <= n,
            pos <= out@.len(),
            out@.len() == old(out)@.len(),
        decreases n - i,
    ))]
    while i < n {
        let eid = chain[i] as usize;
        if eid < entries.len() {
            let e = entries[eid];
            if e.is_str {
                let sb = dag_name_entry_bytes(e, str_buf);
                let hdr = optb_encode_name_seg_header(1u8, sb.len(), 0u64);
                pos = env_copy_into_buf(out, pos, &hdr);
                pos = env_copy_into_buf(out, pos, sb);
            } else {
                let hdr = optb_encode_name_seg_header(2u8, 0usize, e.num);
                pos = env_copy_into_buf(out, pos, &hdr);
            }
        }
        i = i + 1usize;
    }
    pos
}

/// Compute the exact byte length of the canonical dotted display string (`a.b.#3`) of `id`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_fmt_len(entries: &[DagNameEntry], str_buf: &[u8], id: u32) -> usize {
    let mut chain = [0u32; 64];
    let n = dag_name_chain_into(entries, id, &mut chain);
    let mut total: usize = 0usize;
    let mut dbuf = [0u8; 20];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 64usize,
            0usize <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        if i > 0usize && total < usize::MAX {
            total = total + 1usize;
        }
        let eid = chain[i] as usize;
        if eid < entries.len() {
            let e = entries[eid];
            let add: usize = if e.is_str {
                dag_name_entry_bytes(e, str_buf).len()
            } else {
                1usize + env_u64_to_dec(e.num, &mut dbuf)
            };
            if total <= usize::MAX - add {
                total = total + add;
            } else {
                total = usize::MAX;
            }
        }
        i = i + 1usize;
    }
    total
}

/// Format the canonical dotted display string (`a.b.#3`) of `id` into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= old(out)@.len(),
        final(out)@.len() == old(out)@.len(),
))]
pub fn dag_fmt_into(entries: &[DagNameEntry], str_buf: &[u8], id: u32, out: &mut [u8]) -> usize {
    let mut chain = [0u32; 64];
    let n = dag_name_chain_into(entries, id, &mut chain);
    let mut pos: usize = 0usize;
    let mut dbuf = [0u8; 20];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 64usize,
            0usize <= i <= n,
            pos <= out@.len(),
            out@.len() == old(out)@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i > 0usize {
            pos = env_copy_into_buf(out, pos, ".".as_bytes());
        }
        let eid = chain[i] as usize;
        if eid < entries.len() {
            let e = entries[eid];
            if e.is_str {
                let sb = dag_name_entry_bytes(e, str_buf);
                pos = env_copy_into_buf(out, pos, sb);
            } else {
                pos = env_copy_into_buf(out, pos, "#".as_bytes());
                let dn = env_u64_to_dec(e.num, &mut dbuf);
                pos = env_copy_n_into_buf(out, pos, &dbuf, dn);
            }
        }
        i = i + 1usize;
    }
    pos
}

/// Complete `Pr::Level` ingestion including Verus-verified `El::Param` BLAKE3 hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_lvl_ingest(
    id: u64,
    rl: RawParsedLevel,
    parent_a: Option<(u32, [u8; 32])>,
    parent_b: Option<[u8; 32]>,
    param_name: Option<u32>,
    dup_id: bool,
    entries: &[DagNameEntry],
    str_buf: &[u8],
) -> Result<(ExportLevel, u32, [u8; 32]), OptionBDagCoreError> {
    let plan = match dag_ingest_level_record(id, rl, parent_a, parent_b, param_name, dup_id) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    match plan {
        DagLevelIngestPlan::Ready {
            level,
            nat_val,
            digest,
        } => Ok((level, nat_val, digest)),
        DagLevelIngestPlan::NeedParamHash { name_id } => {
            let mut h = Blake3CoreHasher::new();
            let pref = optb_encode_level_param_prefix();
            h.update(&pref);
            dag_hash_name_core(entries, str_buf, name_id, &mut h);
            Ok((ExportLevel::Param(name_id), u32::MAX, h.finalize()))
        }
    }
}

/// Verify child reference acyclicity and unwrap its precomputed 32-byte Merkle digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (opt_digest.is_some() && (parent_id == 0u64 || child_id < parent_id)),
))]
pub const fn dag_ref_dig(
    parent_id: u64,
    child_id: u64,
    opt_digest: Option<[u8; 32]>,
) -> Result<[u8; 32], OptionBDagCoreError> {
    match opt_digest {
        Some(d) => {
            if parent_id != 0u64 && child_id >= parent_id {
                Err(OptionBDagCoreError::ParseInvalid)
            } else {
                Ok(d)
            }
        }
        None => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Compute combined next `(task_cap, let_cap)` for `BeEvalMachine` stack growth.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 >= tcap,
        res.1 >= lcap,
))]
pub const fn dag_be_caps(tl: usize, tcap: usize, ll: usize, lcap: usize) -> (usize, usize) {
    (dag_be_grow_task(tl, tcap), dag_be_grow_let(ll, lcap))
}

/// Entry decision for `tdig_env`: cycle sentinel, memoized digest, or descend at `next_depth`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagTdigEnter {
    Cycle,
    Cached([u8; 32]),
    Visit(usize),
}

/// Check recursion depth, cycle membership, and memoization cache on `tdig_env` entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_tdig_enter(
    depth: usize,
    visiting: bool,
    cached: Option<[u8; 32]>,
) -> Result<DagTdigEnter, OptionBDagCoreError> {
    let nd = match check_export_expr_depth(depth) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if visiting {
        return Ok(DagTdigEnter::Cycle);
    }
    match cached {
        Some(d) => Ok(DagTdigEnter::Cached(d)),
        None => Ok(DagTdigEnter::Visit(nd)),
    }
}

/// Borrowed `#![no_std]` zero-alloc projection of an Option B `ExportExpr` node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagExprRef<'a> {
    BVar(u64),
    Sort(u64),
    Const(u32, &'a [u64]),
    Bin(u8, u64, u64),
    Let(u64, u64, u64),
    Lit(bool, &'a [u8]),
    Proj(u32, u64, u64),
    MData(u64),
}

/// Borrowed `#![no_std]` zero-alloc projection of a consumer-owned `OptionBNoStdExprAst` node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagAstRef<'a> {
    BVar(u64),
    Sort(u64),
    Const(&'a [u8], bool),
    Bin(u8),
    Let,
    Lit(bool, &'a [u8]),
    Proj(&'a [u8], u64),
}

/// Single structural matching step returned by [`dag_expr_vast_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagVastStep {
    Match,
    Fail,
    Check1(u64),
    Check2(u64, u64),
    Check3(u64, u64, u64),
}

/// Extract child expression IDs `(kids, count)` from any [`DagExprRef`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 3usize,
))]
pub const fn dag_expr_kids(e: DagExprRef<'_>) -> ([u64; 3], usize) {
    match e {
        DagExprRef::Bin(_, a, b) => ([a, b, 0u64], 2usize),
        DagExprRef::Let(t, v, b) => ([t, v, b], 3usize),
        DagExprRef::Proj(_, _, s) | DagExprRef::MData(s) => ([s, 0u64, 0u64], 1usize),
        DagExprRef::BVar(_)
        | DagExprRef::Sort(_)
        | DagExprRef::Const(_, _)
        | DagExprRef::Lit(_, _) => ([0u64; 3], 0usize),
    }
}

/// Compute one `cdeps` traversal step: `(direct_const, lit_const_name, kids, nkids)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.3 <= 3usize,
))]
pub const fn dag_expr_cdeps_step(
    e: DagExprRef<'_>,
    lit_t: bool,
) -> (Option<u32>, Option<&'static str>, [u64; 3], usize) {
    let (kids, n) = dag_expr_kids(e);
    match e {
        DagExprRef::Const(nm, _) | DagExprRef::Proj(nm, _, _) => (Some(nm), None, kids, n),
        DagExprRef::Lit(is_str, _) => {
            if lit_t {
                (None, Some(dag_lit_nm(is_str)), kids, n)
            } else {
                (None, None, kids, n)
            }
        }
        DagExprRef::BVar(_)
        | DagExprRef::Sort(_)
        | DagExprRef::Bin(_, _, _)
        | DagExprRef::Let(_, _, _)
        | DagExprRef::MData(_) => (None, None, kids, n),
    }
}

/// Hash any non-named [`DagExprRef`] variant (`BVar`, `Sort`, `Bin`, `Let`, `Lit`, `MData`)
/// directly inside Verus, returning `None` only for `Const`/`Proj` which require name hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_expr_hash_core(
    e: DagExprRef<'_>,
    d0: &[u8; 32],
    d1: &[u8; 32],
    d2: &[u8; 32],
) -> Option<[u8; 32]> {
    match e {
        DagExprRef::BVar(v) => Some(optb_hash_expr_bvar(v)),
        DagExprRef::Sort(_) => Some(optb_hash_expr_sort(d0)),
        DagExprRef::Bin(k, _, _) => {
            if k <= 2u8 {
                Some(optb_hash_expr_bin(k, d0, d1))
            } else {
                None
            }
        }
        DagExprRef::Let(_, _, _) => Some(optb_hash_expr_let(d0, d1, d2)),
        DagExprRef::Lit(is_str, sb) => Some(optb_hash_expr_lit(is_str, sb)),
        DagExprRef::MData(_) => Some(*d0),
        DagExprRef::Const(_, _) | DagExprRef::Proj(_, _, _) => None,
    }
}

/// Hash any non-`Param` [`ExportLevel`] variant directly inside Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_hash_level_el(lv: ExportLevel, d0: &[u8; 32], d1: &[u8; 32]) -> Option<[u8; 32]> {
    match lv {
        ExportLevel::Zero => Some(optb_hash_level_zero()),
        ExportLevel::Succ(_) => Some(optb_hash_level_succ(d0)),
        ExportLevel::Max(_, _) => Some(optb_hash_level_binary(false, d0, d1)),
        ExportLevel::IMax(_, _) => Some(optb_hash_level_binary(true, d0, d1)),
        ExportLevel::Param(_) => None,
    }
}

/// Convert a [`DagExprRef`] plus resolved const metadata into a [`BeNodeView`] inside Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_expr_be_view(
    e: Option<DagExprRef<'_>>,
    const_name: &[u8],
    first_u_zero: bool,
    unfold_val: Option<u64>,
) -> BeNodeView {
    match e {
        Some(DagExprRef::MData(i)) => BeNodeView::MData(i),
        Some(DagExprRef::BVar(x)) => BeNodeView::BVar(x),
        Some(DagExprRef::Bin(0u8, f, a)) => BeNodeView::App(f, a),
        Some(DagExprRef::Const(n, us)) => {
            BeNodeView::const_node(n, const_name, us.len(), first_u_zero, unfold_val)
        }
        Some(DagExprRef::Lit(false, vb)) => optb_be_nat_view(vb),
        Some(DagExprRef::Let(t, v, b)) => BeNodeView::Let(t, v, b),
        _ => BeNodeView::Other,
    }
}

/// Execute one structural AST matching step (`vast`) over `DagExprRef` and `DagAstRef`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_expr_vast_step(
    e: DagExprRef<'_>,
    a: DagAstRef<'_>,
    name_ok: bool,
    sort_ok: bool,
    lvls_ok: bool,
) -> DagVastStep {
    match (e, a) {
        (DagExprRef::Bin(k1, x, y), DagAstRef::Bin(k2)) => {
            if k1 == k2 {
                DagVastStep::Check2(x, y)
            } else {
                DagVastStep::Fail
            }
        }
        (DagExprRef::Let(x, y, z), DagAstRef::Let) => DagVastStep::Check3(x, y, z),
        (DagExprRef::Proj(_, i, s), DagAstRef::Proj(_, j)) => {
            if name_ok && i == j {
                DagVastStep::Check1(s)
            } else {
                DagVastStep::Fail
            }
        }
        (DagExprRef::BVar(x), DagAstRef::BVar(y)) => {
            if x == y {
                DagVastStep::Match
            } else {
                DagVastStep::Fail
            }
        }
        (DagExprRef::Sort(_), DagAstRef::Sort(_)) => {
            if sort_ok {
                DagVastStep::Match
            } else {
                DagVastStep::Fail
            }
        }
        (DagExprRef::Lit(k1, b1), DagAstRef::Lit(k2, b2)) => {
            if k1 == k2 && optb_bytes_eq(b1, b2) {
                DagVastStep::Match
            } else {
                DagVastStep::Fail
            }
        }
        (DagExprRef::Const(_, _), DagAstRef::Const(_, has_lvls)) => {
            if name_ok && (!has_lvls || lvls_ok) {
                DagVastStep::Match
            } else {
                DagVastStep::Fail
            }
        }
        _ => DagVastStep::Fail,
    }
}

/// Borrowed `#![no_std]` zero-alloc projection of any `DeclDetail<u64>` variant.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct DagDetailRef<'a> {
    pub kind: ExportDeclKind,
    pub hints: Option<ReducibilityHint>,
    pub quot_kind: Option<QuotKind>,
    pub induct: u32,
    pub nums: [u64; 5],
    pub flags: [bool; 2],
    pub all: &'a [u32],
    pub ctors: &'a [u32],
}

/// Construct a leaf [`DagDetailRef`] (`Axiom`, `Def`, `Thm`, `Opaque`, `Quot`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_dr_leaf(
    kind: ExportDeclKind,
    hints: Option<ReducibilityHint>,
    quot_kind: Option<QuotKind>,
) -> DagDetailRef<'static> {
    DagDetailRef {
        kind,
        hints,
        quot_kind,
        induct: 0u32,
        nums: [0u64; 5],
        flags: [false; 2],
        all: &[],
        ctors: &[],
    }
}

/// Construct an inductive [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_dr_ind<'a>(
    np: u64,
    ni: u64,
    nn: u64,
    is_rec: bool,
    is_ref: bool,
    all: &'a [u32],
    ctors: &'a [u32],
) -> DagDetailRef<'a> {
    DagDetailRef {
        kind: ExportDeclKind::Ind,
        hints: None,
        quot_kind: None,
        induct: 0u32,
        nums: [np, ni, 0u64, 0u64, nn],
        flags: [is_rec, is_ref],
        all,
        ctors,
    }
}

/// Construct a constructor [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_dr_ctor(induct: u32, cidx: u64, np: u64, nf: u64) -> DagDetailRef<'static> {
    DagDetailRef {
        kind: ExportDeclKind::Ctor,
        hints: None,
        quot_kind: None,
        induct,
        nums: [cidx, np, nf, 0u64, 0u64],
        flags: [false; 2],
        all: &[],
        ctors: &[],
    }
}

/// Construct a recursor [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_dr_rec<'a>(
    np: u64,
    ni: u64,
    nm: u64,
    nmin: u64,
    k: bool,
    all: &'a [u32],
) -> DagDetailRef<'a> {
    DagDetailRef {
        kind: ExportDeclKind::Rec,
        hints: None,
        quot_kind: None,
        induct: 0u32,
        nums: [np, ni, nm, nmin, 0u64],
        flags: [k, false],
        all,
        ctors: &[],
    }
}

/// Encode both head and tail byte slices directly from a [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.head_len <= 48usize,
        res.tail_len <= 33usize,
))]
pub fn dag_det_bytes(d: DagDetailRef<'_>, mode: DeclHashMode) -> DagDetailBytes {
    dag_encode_detail_bytes(d.kind, mode, d.hints, d.quot_kind, d.nums, d.flags)
}

/// Build an [`IndBlockMemberDesc`] directly from a [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_ind_mem(
    nm: u32,
    d: DagDetailRef<'_>,
    pool_off: usize,
    ctor_ok: bool,
) -> IndBlockMemberDesc {
    let (k, ind) = match d.kind {
        ExportDeclKind::Ind => (IndBlockMemberKind::Ind, nm),
        ExportDeclKind::Rec => (IndBlockMemberKind::Rec, 0u32),
        ExportDeclKind::Ctor => (IndBlockMemberKind::Ctor, d.induct),
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot => (IndBlockMemberKind::NonInductive, 0u32),
    };
    let st = if d.all.len() == 0usize {
        0usize
    } else {
        pool_off
    };
    optb_ind_member_desc(k, nm, ind, st, d.all.len(), ctor_ok)
}

/// Build a [`DagDeclAuditRow`] directly from a [`DagDetailRef`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn dag_row_ref(
    did: u32,
    d: DagDetailRef<'_>,
    flags: [bool; 5],
    lp_start: usize,
    lp_len: usize,
    all_off: usize,
    ctors_off: usize,
    rules_ok: bool,
) -> DagDeclAuditRow {
    let (np, nn, nf, cidx) = match d.kind {
        ExportDeclKind::Ind => (d.nums[0usize], d.nums[4usize], 0u64, 0u64),
        ExportDeclKind::Ctor => (d.nums[1usize], 0u64, d.nums[2usize], d.nums[0usize]),
        ExportDeclKind::Rec => (d.nums[0usize], 0u64, 0u64, 0u64),
        _ => (0u64, 0u64, 0u64, 0u64),
    };
    dag_audit_row(
        did,
        d.kind,
        flags,
        d.quot_kind,
        [
            lp_start,
            lp_len,
            all_off,
            d.all.len(),
            ctors_off,
            d.ctors.len(),
        ],
        [np, nn, nf, cidx],
        d.induct,
        rules_ok,
    )
}

/// Compact array-packed wrapper around [`dag_verify_expr_table_final`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_tbl_ok(
    any: bool,
    counts: [usize; 5],
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
) -> Result<VerifiedDagExprTableWitness, OptionBDagCoreError> {
    dag_verify_expr_table_final(
        any,
        counts[0usize],
        counts[1usize],
        counts[2usize],
        counts[3usize],
        counts[4usize],
        raw_len,
        max_bytes,
        raw_blake3,
    )
}

/// Compact array-packed wrapper around [`dag_verify_table_and_meta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_meta_ok(
    ver: &[u8],
    counts: [usize; 5],
    raw_len: usize,
    max_bytes: usize,
    raw_blake3: [u8; 32],
) -> Result<VerifiedDagExprTableWitness, OptionBDagCoreError> {
    dag_verify_table_and_meta(
        ver,
        counts[0usize],
        counts[1usize],
        counts[2usize],
        counts[3usize],
        counts[4usize],
        raw_len,
        max_bytes,
        raw_blake3,
    )
}

/// Combined name-insert validation, parent unwrap, and next arena index check.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_name_plan(
    id: u64,
    pre: u64,
    po: Option<u32>,
    has_s: bool,
    sb: &[u8],
    dense_len: usize,
    has_sparse: bool,
    dup: bool,
    arena_len: usize,
) -> Result<(DagNameInsertAction, u32, u32), OptionBDagCoreError> {
    let act =
        match dag_check_name_insert(id, pre, po.is_some(), has_s, sb, dense_len, has_sparse, dup) {
            Ok(a) => a,
            Err(e) => return Err(e),
        };
    let parent = match po {
        Some(v) => v,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    let nid = match dag_check_name_intern_index(arena_len) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok((act, parent, nid))
}

/// Combined declaration scalar check + name unwrap returning `(name, type_expr, hints, qk, ind_id)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_decl_core(
    kind: ExportDeclKind,
    sc: &ParsedDeclScalars,
    nm: Option<u32>,
    has_val: bool,
    dup_decl: bool,
    lps: &[u32],
) -> Result<(u32, u64, ReducibilityHint, QuotKind, u64), OptionBDagCoreError> {
    let (ty, hi, qk, ind) =
        match dag_check_decl_and_unpack(kind, sc, nm.is_some(), has_val, dup_decl, lps) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
    let name = match nm {
        Some(n) => n,
        None => return Err(OptionBDagCoreError::ParseInvalid),
    };
    Ok((name, ty, hi, qk, ind))
}

/// Compact array-packed wrapper around [`env_verify_witness_envelope_custody`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn env_custody(
    schema: &[u8],
    present: [bool; 4],
    valid: [bool; 4],
) -> Result<VerifiedWitnessEnvelopeWitness, WitnessEnvCoreError> {
    env_verify_witness_envelope_custody(
        schema,
        present[0usize],
        valid[0usize],
        present[1usize],
        valid[1usize],
        present[2usize],
        valid[2usize],
        present[3usize],
        valid[3usize],
    )
}

/// Sole authorized constructor for [`VerifiedDagTheoremShapeWitness`].
///
/// Requires a [`VerifiedDagExprTableWitness`], checks target theorem kind/monomorphism/
/// proof-value presence, statement AST structural match, non-zero theorem type digest,
/// exact expected-def verification count, and complete base/value-binding closure.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_table_witness_valid(*table_w),
    ensures
        match res {
            Ok(w) => {
                spec_thm_witness_valid(w)
                    && spec_thm_witness_name(w) == thm_name_id
                    && spec_thm_witness_type_expr(w) == thm_type_expr
                    && spec_digest_eq(spec_thm_witness_type_b3(w), thm_type_blake3@)
                    && spec_thm_witness_val_defs(w) == value_bound_defs
                    && stmt_matched
                    && expected_defs_count == value_bound_defs
                    && closure_complete
            },
            Err(_) => true,
        }
))]
pub fn dag_verify_theorem_shape_and_closure(
    table_w: &VerifiedDagExprTableWitness,
    thm_name_id: u32,
    thm_kind: ExportDeclKind,
    thm_lps: &[u32],
    thm_has_value: bool,
    thm_type_expr: u64,
    stmt_matched: bool,
    thm_type_blake3: [u8; 32],
    expected_defs_count: usize,
    value_bound_defs: usize,
    closure_complete: bool,
) -> Result<VerifiedDagTheoremShapeWitness, OptionBDagCoreError> {
    if table_w.name_count() < OPTB_MIN_NAME_COUNT || table_w.level_count() < OPTB_MIN_LEVEL_COUNT {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    match dag_mono_ok(thm_kind, ExportDeclKind::Thm, thm_lps, thm_has_value) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if !stmt_matched {
        return Err(OptionBDagCoreError::StatementMismatch);
    }
    if !optb_digest32_nonzero(&thm_type_blake3) {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if expected_defs_count != value_bound_defs {
        return Err(OptionBDagCoreError::DefValueMismatch);
    }
    if !closure_complete {
        return Err(OptionBDagCoreError::UnboundConst);
    }
    Ok(VerifiedDagTheoremShapeWitness {
        thm_name_id,
        thm_type_expr,
        thm_type_blake3,
        value_bound_defs,
        closure_complete,
    })
}

/// Final witness-chained Option B audit summary gate.
///
/// Consumes references to BOTH [`VerifiedDagExprTableWitness`] and
/// [`VerifiedDagTheoremShapeWitness`] to mint [`VerifiedBaseClosureAuditWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_table_witness_valid(*table_w),
        spec_thm_witness_valid(*thm_w),
    ensures
        match res {
            Ok(aw) => {
                spec_audit_witness_axiom_mask(aw) == axiom_mask
                    && spec_audit_witness_decl_count(aw) == spec_table_witness_decls(*table_w)
                    && spec_audit_witness_top_decls(aw) == spec_table_witness_top_decls(*table_w)
                    && spec_audit_witness_base_decls(aw) == pinned_base_count
                    && spec_audit_witness_val_defs(aw) == spec_thm_witness_val_defs(*thm_w)
                    && spec_audit_witness_closure(aw)
            },
            Err(_) => true,
        }
))]
pub fn dag_finish_audit_summary(
    table_w: &VerifiedDagExprTableWitness,
    thm_w: &VerifiedDagTheoremShapeWitness,
    axiom_mask: u8,
    pinned_base_count: usize,
) -> Result<VerifiedBaseClosureAuditWitness, OptionBDagCoreError> {
    let raw_b3 = table_w.raw_blake3();
    let thm_b3 = thm_w.thm_type_blake3();
    let ok = thm_w.closure_complete();
    verify_base_closure_audit(
        axiom_mask,
        ok,
        ok,
        ok,
        ok,
        ok,
        ok,
        ok,
        &raw_b3,
        &thm_b3,
        table_w.decl_count(),
        table_w.top_level_decl_count(),
        pinned_base_count,
        thm_w.value_bound_defs(),
    )
}

/// Verified `(theorem_shape, base_closure)` witness pair returned by [`dag_thm_fin`].
pub type DagThmFinPair = (
    VerifiedDagTheoremShapeWitness,
    VerifiedBaseClosureAuditWitness,
);

/// Combined theorem-shape witness minting and final base-closure audit summary.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_table_witness_valid(*table_w),
    ensures
        match res {
            Ok((tw, _)) => spec_thm_witness_valid(tw),
            Err(_) => true,
        }
))]
pub fn dag_thm_fin(
    table_w: &VerifiedDagExprTableWitness,
    thm_name: u32,
    thm_kind: ExportDeclKind,
    thm_lps: &[u32],
    has_val: bool,
    thm_ty: u64,
    ttb: [u8; 32],
    counts: [usize; 3],
    closed: bool,
    amask: u8,
) -> Result<DagThmFinPair, OptionBDagCoreError> {
    let thw = match dag_verify_theorem_shape_and_closure(
        table_w,
        thm_name,
        thm_kind,
        thm_lps,
        has_val,
        thm_ty,
        true,
        ttb,
        counts[0usize],
        counts[1usize],
        closed,
    ) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let aw = match dag_finish_audit_summary(table_w, &thw, amask, counts[2usize]) {
        Ok(a) => a,
        Err(e) => return Err(e),
    };
    Ok((thw, aw))
}

/// Return the canonical JSON key-and-kind prefix for `SlotWitnessEntry::wr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn env_slot_json_prefix(tag: SlotLocationTag) -> &'static str {
    match tag {
        SlotLocationTag::Reg => "\"reg\",\"reg\":",
        SlotLocationTag::Stack => "\"stack\",\"rbp_offset\":",
        SlotLocationTag::Const => "\"const\",\"value\":",
        SlotLocationTag::Folded => "\"folded\"}",
        SlotLocationTag::Dead => "\"dead\"}",
    }
}

/// Return `true` iff `SlotWitnessEntry::wr` must emit a closing `'}'` after its payload.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> !spec_slot_is_unit(tag),
))]
pub const fn env_slot_needs_close_brace(tag: SlotLocationTag) -> bool {
    !env_slot_is_unit(tag)
}

/// Combine allocation custody flags (non-empty saved regs and non-empty reg-slot names).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (regs_ok && slots_ok),
))]
pub const fn env_combine_alloc_flags(regs_ok: bool, slots_ok: bool) -> bool {
    regs_ok && slots_ok
}

/// Combine rewrite custody flags (non-empty pass name and non-empty rule IDs).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (pass_ok && rules_ok),
))]
pub const fn env_combine_rewrite_flags(pass_ok: bool, rules_ok: bool) -> bool {
    pass_ok && rules_ok
}

/// Verify a single pinned base declaration (dispatching non-axiom digest pin check).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_base_pin(
    name: &[u8],
    actual: &[u8; 32],
    expected: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    verify_pinned_base_decl_digest(false, name, actual, expected)
}

/// Verify decoded byte-list artifact length and BLAKE3 digest equality.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dag_art_ok(
    actual_len: usize,
    expected_len: usize,
    actual_b3: &[u8; 32],
    expected_b3: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    verify_decoded_artifact_bytes_match(actual_len, expected_len, actual_b3, expected_b3)
}

/// Single step of bounded `EV::ln` natural universe-level matching.
///
/// Returns `(keep_going, matched, next_rem)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        rem == 0u64 ==> (!res.0 && res.1 == is_zero && res.2 == 0u64),
        (rem > 0u64 && is_succ) ==> (res.0 && !res.1 && res.2 == rem - 1u64),
        (rem > 0u64 && !is_succ) ==> (!res.0 && !res.1 && res.2 == rem),
))]
pub const fn dag_level_nat_match_step(rem: u64, is_succ: bool, is_zero: bool) -> (bool, bool, u64) {
    if rem == 0u64 {
        (false, is_zero, 0u64)
    } else if is_succ {
        (true, false, rem - 1u64)
    } else {
        (false, false, rem)
    }
}

/// Determine whether a transitive digest result may be cached in `decl_memo`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> !saw_cycle,
))]
pub const fn dag_tdig_memo(saw_cycle: bool) -> bool {
    !saw_cycle
}

/// Return `true` iff a segment kind byte denotes a string segment (`1u8`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> kind == 1u8,
))]
pub const fn dag_seg_is_str(kind: u8) -> bool {
    kind == 1u8
}

/// Return `true` iff an [`OptionBDagCoreError`] is a duplicate-key error.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> match err {
            OptionBDagCoreError::DuplicateKey => true,
            _ => false,
        },
))]
pub const fn dag_err_is_dup_key(err: OptionBDagCoreError) -> bool {
    match err {
        OptionBDagCoreError::DuplicateKey => true,
        _ => false,
    }
}

/// Return `true` iff an [`OptionBDagCoreError`] is a line-length limit error.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> match err {
            OptionBDagCoreError::LineTooLong => true,
            _ => false,
        },
))]
pub const fn dag_err_is_line_too_long(err: OptionBDagCoreError) -> bool {
    match err {
        OptionBDagCoreError::LineTooLong => true,
        _ => false,
    }
}

/// Compute `Expr` binary kind tag (`0=App, 1=Lam, 2=ForallE`, or `None`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match (tag, res) {
            (DagExprTag::App, Some(0u8)) => true,
            (DagExprTag::Lam, Some(1u8)) => true,
            (DagExprTag::ForallE, Some(2u8)) => true,
            (DagExprTag::App, _) | (DagExprTag::Lam, _) | (DagExprTag::ForallE, _) => false,
            (_, None) => true,
            (_, Some(_)) => false,
        }
))]
pub const fn dag_expr_bin_tag(tag: DagExprTag) -> Option<u8> {
    match tag {
        DagExprTag::App => Some(0u8),
        DagExprTag::Lam => Some(1u8),
        DagExprTag::ForallE => Some(2u8),
        DagExprTag::BVar
        | DagExprTag::Sort
        | DagExprTag::Const
        | DagExprTag::LetE
        | DagExprTag::NatVal
        | DagExprTag::StrVal
        | DagExprTag::Proj
        | DagExprTag::MData => None,
    }
}

/// Compute `Ast` binary kind tag (`0=App, 1=Lam, 2=ForallE`, or `None`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match (tag, res) {
            (DagAstTag::App, Some(0u8)) => true,
            (DagAstTag::Lam, Some(1u8)) => true,
            (DagAstTag::ForallE, Some(2u8)) => true,
            (DagAstTag::App, _) | (DagAstTag::Lam, _) | (DagAstTag::ForallE, _) => false,
            (_, None) => true,
            (_, Some(_)) => false,
        }
))]
pub const fn dag_ast_bin_tag(tag: DagAstTag) -> Option<u8> {
    match tag {
        DagAstTag::App => Some(0u8),
        DagAstTag::Lam => Some(1u8),
        DagAstTag::ForallE => Some(2u8),
        DagAstTag::BVar
        | DagAstTag::Sort
        | DagAstTag::Const
        | DagAstTag::ConstLevels
        | DagAstTag::LetE
        | DagAstTag::Proj
        | DagAstTag::NatVal
        | DagAstTag::StrVal => None,
    }
}

/// Return `true` iff a declaration kind represents an `ExportDeclKind::Axiom`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 0u8,
))]
pub const fn dag_kind_is_axiom(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Axiom => true,
        ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Return `true` iff a declaration kind represents an `ExportDeclKind::Def`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 1u8,
))]
pub const fn dag_kind_is_def(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Def => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Return `true` iff a declaration kind represents an `ExportDeclKind::Ind`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 5u8,
))]
pub const fn dag_kind_is_ind(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Ind => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Compute `1u8 << idx` bitmask for a validated permitted-axiom index (`0..3`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        idx < 3usize,
    ensures
        res <= OPTB_PERMITTED_AXIOM_MASK_MAX,
        res > 0u8,
))]
pub const fn dag_ax_bit_for_index(idx: usize) -> u8 {
    if idx == 0usize {
        1u8
    } else if idx == 1usize {
        2u8
    } else {
        4u8
    }
}

/// Merge a validated axiom mask bit into an accumulated mask (`<= 0x07`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        acc <= OPTB_PERMITTED_AXIOM_MASK_MAX,
        bit <= OPTB_PERMITTED_AXIOM_MASK_MAX,
    ensures
        res <= OPTB_PERMITTED_AXIOM_MASK_MAX,
))]
pub const fn dag_ax_or(acc: u8, bit: u8) -> u8 {
    let m = acc | bit;
    if m <= 0x07u8 {
        m
    } else {
        0x07u8
    }
}

/// Checked increment of a top-level declaration counter.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => cur < usize::MAX && next == cur + 1usize,
            Err(OptionBDagCoreError::ParseInvalid) => cur == usize::MAX,
            Err(_) => false,
        }
))]
pub const fn dag_inc_cnt(cur: usize) -> Result<usize, OptionBDagCoreError> {
    if cur == usize::MAX {
        Err(OptionBDagCoreError::ParseInvalid)
    } else {
        Ok(cur + 1usize)
    }
}

/// Verify whether an `ExportDeclKind` requires a value expression during `build_decl`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_export_decl_kind_requires_value(kind),
))]
pub const fn dag_req_val(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Def | ExportDeclKind::Thm | ExportDeclKind::Opaque => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Validate that a `WitnessEnvelopeV1` JSON object key count stays within `max_keys`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> count <= max_keys,
))]
pub const fn env_check_key_count_bound(
    count: usize,
    max_keys: usize,
) -> Result<(), WitnessEnvCoreError> {
    if count > max_keys {
        Err(WitnessEnvCoreError::UnknownField)
    } else {
        Ok(())
    }
}

/// Validate that a `SlotWitnessEntry` JSON key count matches its [`SlotLocationTag`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> key_count == spec_slot_allowed_key_count(tag),
))]
pub const fn env_check_slot_key_count(
    tag: SlotLocationTag,
    key_count: usize,
) -> Result<(), WitnessEnvCoreError> {
    let expected = if env_slot_is_unit(tag) {
        2usize
    } else {
        3usize
    };
    if key_count != expected {
        Err(WitnessEnvCoreError::UnknownField)
    } else {
        Ok(())
    }
}

/// Verify that `raw_len` is non-empty and within `max_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (raw_len >= 1usize && raw_len <= max_bytes),
))]
pub const fn dag_check_raw_bounds(
    raw_len: usize,
    max_bytes: usize,
) -> Result<(), OptionBDagCoreError> {
    if raw_len == 0usize || raw_len > max_bytes {
        Err(OptionBDagCoreError::ParseInvalid)
    } else {
        Ok(())
    }
}

/// Check whether an `ExportNameArena` segment kind byte is valid (`1u8` or `2u8`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (kind == 1u8 || kind == 2u8),
))]
pub const fn dag_is_valid_seg_kind(kind: u8) -> bool {
    kind == 1u8 || kind == 2u8
}

/// Check whether a `u32` binder kind tag is valid (`0=Lam, 1=ForallE, 2=LetE`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> kind <= 2u8,
))]
pub const fn dag_is_valid_binder_kind(kind: u8) -> bool {
    kind <= 2u8
}

/// Return `true` iff a `DeclDetail` requires recursive rule hashing (`ExportDeclKind::Rec`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 7u8,
))]
pub const fn dag_kind_has_rec_rules(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Rec => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor => false,
    }
}

/// Return `true` iff a `DeclDetail` carries an `induct` parent name (`ExportDeclKind::Ctor`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 6u8,
))]
pub const fn dag_kind_is_ctor(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Ctor => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Rec => false,
    }
}

/// Return `true` iff a `DeclDetail` is a quotient kind (`ExportDeclKind::Quot`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 4u8,
))]
pub const fn dag_kind_is_quot(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Quot => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Return `true` iff a `DeclDetail` is a theorem (`ExportDeclKind::Thm`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 2u8,
))]
pub const fn dag_kind_is_thm(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Thm => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

/// Return `true` iff a `DeclDetail` is an opaque definition (`ExportDeclKind::Opaque`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_export_decl_kind_tag(kind) == 3u8,
))]
pub const fn dag_kind_is_opaque(kind: ExportDeclKind) -> bool {
    match kind {
        ExportDeclKind::Opaque => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    }
}

// ============================================================================
// Section 7: Verus SMT Soundness, Completeness & Non-Forgery Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

proof fn lemma_witness_env_section_count_bounds(a: bool, r: bool, d: bool, l: bool)
    ensures
        spec_env_section_count(a, r, d, l) <= 4usize,
{
}

proof fn lemma_witness_env_section_count_zero()
    ensures
        spec_env_section_count(false, false, false, false) == 0usize,
{
}

proof fn lemma_witness_env_section_count_all()
    ensures
        spec_env_section_count(true, true, true, true) == 4usize,
{
}

proof fn lemma_witness_env_section_count_single_alloc()
    ensures
        spec_env_section_count(true, false, false, false) == 1usize,
{
}

proof fn lemma_witness_env_section_count_single_rewrite()
    ensures
        spec_env_section_count(false, true, false, false) == 1usize,
{
}

proof fn lemma_witness_env_section_count_single_dep()
    ensures
        spec_env_section_count(false, false, true, false) == 1usize,
{
}

proof fn lemma_witness_env_section_count_single_layout()
    ensures
        spec_env_section_count(false, false, false, true) == 1usize,
{
}

proof fn lemma_env_custody_rejects_wrong_schema(
    s: Seq<u8>,
    a: bool,
    ao: bool,
    r: bool,
    ro: bool,
    d: bool,
    do_: bool,
    l: bool,
    lo: bool,
)
    requires
        !spec_is_schema_v1(s),
    ensures
        !spec_env_custody_admitted(s, a, ao, r, ro, d, do_, l, lo),
{
}

proof fn lemma_env_custody_rejects_bad_alloc(s: Seq<u8>, r: bool, ro: bool, d: bool, do_: bool, l: bool, lo: bool)
    ensures
        !spec_env_custody_admitted(s, true, false, r, ro, d, do_, l, lo),
{
}

proof fn lemma_env_custody_rejects_bad_rewrite(s: Seq<u8>, a: bool, ao: bool, d: bool, do_: bool, l: bool, lo: bool)
    ensures
        !spec_env_custody_admitted(s, a, ao, true, false, d, do_, l, lo),
{
}

proof fn lemma_env_custody_rejects_bad_dep(s: Seq<u8>, a: bool, ao: bool, r: bool, ro: bool, l: bool, lo: bool)
    ensures
        !spec_env_custody_admitted(s, a, ao, r, ro, true, false, l, lo),
{
}

proof fn lemma_env_custody_rejects_bad_layout(s: Seq<u8>, a: bool, ao: bool, r: bool, ro: bool, d: bool, do_: bool)
    ensures
        !spec_env_custody_admitted(s, a, ao, r, ro, d, do_, true, false),
{
}

proof fn lemma_env_custody_accepts_empty_sections()
    ensures
        spec_env_custody_admitted(
            WITNESS_ENVELOPE_SCHEMA_V1_BYTES@,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
        ),
{
}

proof fn lemma_env_custody_accepts_all_valid_sections()
    ensures
        spec_env_custody_admitted(
            WITNESS_ENVELOPE_SCHEMA_V1_BYTES@,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
        ),
{
}

proof fn lemma_slot_tag_ord_injective(a: SlotLocationTag, b: SlotLocationTag)
    requires
        spec_slot_tag_ord(a) == spec_slot_tag_ord(b),
    ensures
        a == b,
{
}

proof fn lemma_slot_unit_keys_two(t: SlotLocationTag)
    requires
        spec_slot_is_unit(t),
    ensures
        spec_slot_allowed_key_count(t) == 2usize,
{
}

proof fn lemma_slot_payload_keys_three(t: SlotLocationTag)
    requires
        !spec_slot_is_unit(t),
    ensures
        spec_slot_allowed_key_count(t) == 3usize,
{
}

proof fn lemma_lower_hex_implies_ascii_hex(b: u8)
    requires
        spec_is_lower_hex_digit(b),
    ensures
        spec_is_ascii_hex_digit(b),
{
}

proof fn lemma_json_escape_len_bounds(b: u8)
    ensures
        1usize <= spec_json_byte_escape_len(b) <= 6usize,
{
}

proof fn lemma_json_escape_utf8_high_passthrough(b: u8)
    requires
        b >= 0x80u8,
    ensures
        spec_json_byte_escape_len(b) == 1usize,
{
}

proof fn lemma_json_escape_ctrl_len_six(b: u8)
    requires
        b < 0x20u8,
        b != 0x09u8,
        b != 0x0au8,
        b != 0x0du8,
    ensures
        spec_json_byte_escape_len(b) == 6usize,
{
}

proof fn lemma_json_escape_special_len_two(b: u8)
    requires
        b == 0x22u8 || b == 0x5cu8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8,
    ensures
        spec_json_byte_escape_len(b) == 2usize,
{
}

proof fn lemma_expr_tag_arity_bounds(t: DagExprTag)
    ensures
        spec_expr_tag_arity(t) <= 3usize,
{
}

proof fn lemma_expr_tag_binary_arity(t: DagExprTag)
    requires
        t == DagExprTag::App || t == DagExprTag::Lam || t == DagExprTag::ForallE,
    ensures
        spec_expr_tag_arity(t) == 2usize,
{
}

proof fn lemma_expr_tag_let_arity()
    ensures
        spec_expr_tag_arity(DagExprTag::LetE) == 3usize,
{
}

proof fn lemma_expr_tag_unary_arity(t: DagExprTag)
    requires
        t == DagExprTag::Proj || t == DagExprTag::MData,
    ensures
        spec_expr_tag_arity(t) == 1usize,
{
}

proof fn lemma_expr_tag_leaf_arity(t: DagExprTag)
    requires
        t == DagExprTag::BVar
            || t == DagExprTag::Sort
            || t == DagExprTag::Const
            || t == DagExprTag::NatVal
            || t == DagExprTag::StrVal,
    ensures
        spec_expr_tag_arity(t) == 0usize,
{
}

proof fn lemma_mdata_never_compatible_with_ast(e: DagAstTag)
    ensures
        !spec_expr_ast_tags_compatible(DagExprTag::MData, e),
{
}

proof fn lemma_const_compatible_only_with_const_ast(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::Const, e),
    ensures
        e == DagAstTag::Const || e == DagAstTag::ConstLevels,
{
}

proof fn lemma_bvar_compatible_only_with_bvar(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::BVar, e),
    ensures
        e == DagAstTag::BVar,
{
}

proof fn lemma_sort_compatible_only_with_sort(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::Sort, e),
    ensures
        e == DagAstTag::Sort,
{
}

proof fn lemma_app_compatible_only_with_app(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::App, e),
    ensures
        e == DagAstTag::App,
{
}

proof fn lemma_lam_compatible_only_with_lam(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::Lam, e),
    ensures
        e == DagAstTag::Lam,
{
}

proof fn lemma_foralle_compatible_only_with_foralle(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::ForallE, e),
    ensures
        e == DagAstTag::ForallE,
{
}

proof fn lemma_lete_compatible_only_with_lete(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::LetE, e),
    ensures
        e == DagAstTag::LetE,
{
}

proof fn lemma_proj_compatible_only_with_proj(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::Proj, e),
    ensures
        e == DagAstTag::Proj,
{
}

proof fn lemma_natval_compatible_only_with_natval(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::NatVal, e),
    ensures
        e == DagAstTag::NatVal,
{
}

proof fn lemma_strval_compatible_only_with_strval(e: DagAstTag)
    requires
        spec_expr_ast_tags_compatible(DagExprTag::StrVal, e),
    ensures
        e == DagAstTag::StrVal,
{
}

proof fn lemma_nested_detail_kind_partition(k: ExportDeclKind)
    ensures
        spec_is_nested_detail_kind(k)
            <==> (k == ExportDeclKind::Ind || k == ExportDeclKind::Ctor || k == ExportDeclKind::Rec),
{
}

proof fn lemma_nested_detail_rejects_thm_and_axiom(k: ExportDeclKind)
    requires
        k == ExportDeclKind::Axiom || k == ExportDeclKind::Thm || k == ExportDeclKind::Def,
    ensures
        !spec_is_nested_detail_kind(k),
{
}

proof fn lemma_nested_detail_rejects_opaque_and_quot(k: ExportDeclKind)
    requires
        k == ExportDeclKind::Opaque || k == ExportDeclKind::Quot,
    ensures
        !spec_is_nested_detail_kind(k),
{
}

proof fn lemma_table_witness_valid_implies_nonempty(w: VerifiedDagExprTableWitness)
    requires
        spec_table_witness_valid(w),
    ensures
        spec_table_witness_names(w) >= 1usize,
        spec_table_witness_levels(w) >= 1usize,
        spec_table_witness_raw_len(w) >= 1usize,
        spec_table_witness_raw_len(w) <= spec_table_witness_max_bytes(w),
        spec_table_witness_top_decls(w) <= spec_table_witness_decls(w),
{
}

proof fn lemma_thm_witness_valid_implies_closed(w: VerifiedDagTheoremShapeWitness)
    requires
        spec_thm_witness_valid(w),
    ensures
        spec_thm_witness_closure(w),
        spec_digest32_nonzero(spec_thm_witness_type_b3(w)),
{
}

proof fn lemma_env_witness_valid_bounds(w: VerifiedWitnessEnvelopeWitness)
    requires
        spec_env_witness_valid(w),
    ensures
        spec_env_witness_sections(w) <= 4usize,
{
}

proof fn lemma_be_next_cap_monotonic(len: usize, cur_cap: usize, slack: usize, grow: usize)
    requires
        grow >= slack,
    ensures
        spec_be_next_cap(len, cur_cap, slack, grow) >= cur_cap,
{
}

proof fn lemma_be_next_cap_noop_when_sufficient(len: usize, cur_cap: usize, slack: usize, grow: usize)
    requires
        len <= usize::MAX - slack,
        len + slack <= cur_cap,
    ensures
        spec_be_next_cap(len, cur_cap, slack, grow) == cur_cap,
{
}

proof fn lemma_be_next_cap_grows_when_needed(len: usize, cur_cap: usize, slack: usize, grow: usize)
    requires
        len <= usize::MAX - slack,
        len <= usize::MAX - grow,
        len + slack > cur_cap,
    ensures
        spec_be_next_cap(len, cur_cap, slack, grow) == len + grow,
{
}

proof fn lemma_schema_v1_len_is_25()
    ensures
        WITNESS_ENVELOPE_SCHEMA_V1_BYTES@.len() == 25,
{
}

proof fn lemma_digest_domain_nul_terminated()
    ensures
        WITNESS_ENVELOPE_DIGEST_DOMAIN_NUL@.len() == 33,
        WITNESS_ENVELOPE_DIGEST_DOMAIN_NUL@[32] == 0u8,
{
}

proof fn lemma_ind_sib_prefix_len_8()
    ensures
        OPTB_IND_SIB_PREFIX@.len() == 8,
        OPTB_IND_SIB_PREFIX@[7] == 0x3au8,
{
}

proof fn lemma_dup_key_prefix_len_33()
    ensures
        OPTB_DUP_KEY_PREFIX@.len() == 33,
        OPTB_DUP_KEY_PREFIX@[0] == 0x44u8,
{
}

proof fn lemma_slot_keys_reg_count()
    ensures
        WITNESS_SLOT_KEYS_REG@.len() == 3,
{
}

proof fn lemma_slot_keys_stack_count()
    ensures
        WITNESS_SLOT_KEYS_STACK@.len() == 3,
{
}

proof fn lemma_slot_keys_const_count()
    ensures
        WITNESS_SLOT_KEYS_CONST@.len() == 3,
{
}

proof fn lemma_slot_keys_unit_count()
    ensures
        WITNESS_SLOT_KEYS_UNIT@.len() == 2,
{
}

proof fn lemma_max_strict_json_depth_positive()
    ensures
        MAX_STRICT_JSON_DEPTH == 32usize,
        MAX_STRICT_JSON_DEPTH > 0usize,
{
}

proof fn lemma_callee_hex_len_is_64()
    ensures
        WITNESS_CALLEE_HEX_LEN == 64usize,
{
}

proof fn lemma_be_slack_less_than_grow()
    ensures
        OPTB_BE_TASK_SLACK < OPTB_BE_STACK_GROW,
        OPTB_BE_LET_SLACK < OPTB_BE_STACK_GROW,
{
}

proof fn lemma_env_section_count_pair_alloc_rewrite()
    ensures
        spec_env_section_count(true, true, false, false) == 2usize,
{
}

proof fn lemma_env_section_count_pair_dep_layout()
    ensures
        spec_env_section_count(false, false, true, true) == 2usize,
{
}

proof fn lemma_env_section_count_triple_no_layout()
    ensures
        spec_env_section_count(true, true, true, false) == 3usize,
{
}

proof fn lemma_env_section_count_triple_no_alloc()
    ensures
        spec_env_section_count(false, true, true, true) == 3usize,
{
}

proof fn lemma_env_section_count_monotone_alloc(r: bool, d: bool, l: bool)
    ensures
        spec_env_section_count(false, r, d, l) + 1usize == spec_env_section_count(true, r, d, l),
{
}

proof fn lemma_env_section_count_monotone_rewrite(a: bool, d: bool, l: bool)
    ensures
        spec_env_section_count(a, false, d, l) + 1usize == spec_env_section_count(a, true, d, l),
{
}

proof fn lemma_env_section_count_monotone_dep(a: bool, r: bool, l: bool)
    ensures
        spec_env_section_count(a, r, false, l) + 1usize == spec_env_section_count(a, r, true, l),
{
}

proof fn lemma_env_section_count_monotone_layout(a: bool, r: bool, d: bool)
    ensures
        spec_env_section_count(a, r, d, false) + 1usize == spec_env_section_count(a, r, d, true),
{
}

proof fn lemma_env_custody_monotone_drop_alloc(
    s: Seq<u8>,
    ao: bool,
    r: bool,
    ro: bool,
    d: bool,
    do_: bool,
    l: bool,
    lo: bool,
)
    requires
        spec_env_custody_admitted(s, true, ao, r, ro, d, do_, l, lo),
    ensures
        spec_env_custody_admitted(s, false, false, r, ro, d, do_, l, lo),
{
}

proof fn lemma_env_custody_monotone_drop_rewrite(
    s: Seq<u8>,
    a: bool,
    ao: bool,
    ro: bool,
    d: bool,
    do_: bool,
    l: bool,
    lo: bool,
)
    requires
        spec_env_custody_admitted(s, a, ao, true, ro, d, do_, l, lo),
    ensures
        spec_env_custody_admitted(s, a, ao, false, false, d, do_, l, lo),
{
}

proof fn lemma_env_custody_monotone_drop_dep(
    s: Seq<u8>,
    a: bool,
    ao: bool,
    r: bool,
    ro: bool,
    do_: bool,
    l: bool,
    lo: bool,
)
    requires
        spec_env_custody_admitted(s, a, ao, r, ro, true, do_, l, lo),
    ensures
        spec_env_custody_admitted(s, a, ao, r, ro, false, false, l, lo),
{
}

proof fn lemma_env_custody_monotone_drop_layout(
    s: Seq<u8>,
    a: bool,
    ao: bool,
    r: bool,
    ro: bool,
    d: bool,
    do_: bool,
    lo: bool,
)
    requires
        spec_env_custody_admitted(s, a, ao, r, ro, d, do_, true, lo),
    ensures
        spec_env_custody_admitted(s, a, ao, r, ro, d, do_, false, false),
{
}

proof fn lemma_slot_tag_ord_bounds(t: SlotLocationTag)
    ensures
        spec_slot_tag_ord(t) <= 4u8,
{
}

proof fn lemma_slot_tag_reg_not_unit()
    ensures
        !spec_slot_is_unit(SlotLocationTag::Reg),
        spec_slot_allowed_key_count(SlotLocationTag::Reg) == 3usize,
{
}

proof fn lemma_slot_tag_stack_not_unit()
    ensures
        !spec_slot_is_unit(SlotLocationTag::Stack),
        spec_slot_allowed_key_count(SlotLocationTag::Stack) == 3usize,
{
}

proof fn lemma_slot_tag_const_not_unit()
    ensures
        !spec_slot_is_unit(SlotLocationTag::Const),
        spec_slot_allowed_key_count(SlotLocationTag::Const) == 3usize,
{
}

proof fn lemma_slot_tag_folded_is_unit()
    ensures
        spec_slot_is_unit(SlotLocationTag::Folded),
        spec_slot_allowed_key_count(SlotLocationTag::Folded) == 2usize,
{
}

proof fn lemma_slot_tag_dead_is_unit()
    ensures
        spec_slot_is_unit(SlotLocationTag::Dead),
        spec_slot_allowed_key_count(SlotLocationTag::Dead) == 2usize,
{
}

proof fn lemma_ascii_digit_is_lower_hex(b: u8)
    requires
        0x30u8 <= b <= 0x39u8,
    ensures
        spec_is_lower_hex_digit(b),
        spec_is_ascii_hex_digit(b),
{
}

proof fn lemma_ascii_upper_hex_not_lower_hex(b: u8)
    requires
        0x41u8 <= b <= 0x46u8,
    ensures
        spec_is_ascii_hex_digit(b),
        !spec_is_lower_hex_digit(b),
{
}

proof fn lemma_json_escape_printable_non_special(b: u8)
    requires
        0x20u8 <= b <= 0x7eu8,
        b != 0x22u8,
        b != 0x5cu8,
    ensures
        spec_json_byte_escape_len(b) == 1usize,
{
}

proof fn lemma_json_escape_quote_len_two()
    ensures
        spec_json_byte_escape_len(0x22u8) == 2usize,
{
}

proof fn lemma_json_escape_backslash_len_two()
    ensures
        spec_json_byte_escape_len(0x5cu8) == 2usize,
{
}

proof fn lemma_json_escape_nul_len_six()
    ensures
        spec_json_byte_escape_len(0x00u8) == 6usize,
{
}

proof fn lemma_expr_ast_compat_excludes_bvar_sort()
    ensures
        !spec_expr_ast_tags_compatible(DagExprTag::BVar, DagAstTag::Sort),
        !spec_expr_ast_tags_compatible(DagExprTag::Sort, DagAstTag::BVar),
{
}

proof fn lemma_expr_ast_compat_excludes_nat_str_mix()
    ensures
        !spec_expr_ast_tags_compatible(DagExprTag::NatVal, DagAstTag::StrVal),
        !spec_expr_ast_tags_compatible(DagExprTag::StrVal, DagAstTag::NatVal),
{
}

proof fn lemma_expr_ast_compat_excludes_app_lam_mix()
    ensures
        !spec_expr_ast_tags_compatible(DagExprTag::App, DagAstTag::Lam),
        !spec_expr_ast_tags_compatible(DagExprTag::Lam, DagAstTag::ForallE),
        !spec_expr_ast_tags_compatible(DagExprTag::ForallE, DagAstTag::App),
{
}

proof fn lemma_table_witness_raw_nonzero(w: VerifiedDagExprTableWitness)
    requires
        spec_table_witness_valid(w),
    ensures
        spec_digest32_nonzero(spec_table_witness_raw_b3(w)),
{
}

proof fn lemma_table_witness_decls_ge_top(w: VerifiedDagExprTableWitness)
    requires
        spec_table_witness_valid(w),
    ensures
        spec_table_witness_decls(w) >= spec_table_witness_top_decls(w),
{
}

proof fn lemma_env_witness_zero_sections_iff_all_false(w: VerifiedWitnessEnvelopeWitness)
    requires
        spec_env_witness_valid(w),
    ensures
        (spec_env_witness_sections(w) == 0usize)
            <==> (!spec_env_witness_alloc(w)
                && !spec_env_witness_rewrite(w)
                && !spec_env_witness_dep(w)
                && !spec_env_witness_layout(w)),
{
}

proof fn lemma_env_witness_four_sections_iff_all_true(w: VerifiedWitnessEnvelopeWitness)
    requires
        spec_env_witness_valid(w),
    ensures
        (spec_env_witness_sections(w) == 4usize)
            <==> (spec_env_witness_alloc(w)
                && spec_env_witness_rewrite(w)
                && spec_env_witness_dep(w)
                && spec_env_witness_layout(w)),
{
}

proof fn lemma_nested_detail_ind_true()
    ensures
        spec_is_nested_detail_kind(ExportDeclKind::Ind),
{
}

proof fn lemma_nested_detail_ctor_true()
    ensures
        spec_is_nested_detail_kind(ExportDeclKind::Ctor),
{
}

proof fn lemma_nested_detail_rec_true()
    ensures
        spec_is_nested_detail_kind(ExportDeclKind::Rec),
{
}

proof fn lemma_be_next_cap_default_task_params(len: usize, cur_cap: usize)
    ensures
        spec_be_next_cap(len, cur_cap, OPTB_BE_TASK_SLACK, OPTB_BE_STACK_GROW) >= cur_cap,
{
}

proof fn lemma_be_next_cap_default_let_params(len: usize, cur_cap: usize)
    ensures
        spec_be_next_cap(len, cur_cap, OPTB_BE_LET_SLACK, OPTB_BE_STACK_GROW) >= cur_cap,
{
}

proof fn lemma_decl_kind_value_partition(k: ExportDeclKind)
    ensures
        spec_export_decl_kind_requires_value(k)
            <==> (k == ExportDeclKind::Def
                || k == ExportDeclKind::Thm
                || k == ExportDeclKind::Opaque),
{
}

proof fn lemma_decl_kind_nested_never_requires_value(k: ExportDeclKind)
    requires
        spec_is_nested_detail_kind(k),
    ensures
        !spec_export_decl_kind_requires_value(k),
{
}

proof fn lemma_min_table_counts_positive()
    ensures
        OPTB_MIN_NAME_COUNT == 1usize,
        OPTB_MIN_LEVEL_COUNT == 1usize,
{
}

} // verus!
