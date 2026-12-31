#![forbid(unsafe_code)]
//! One-command consumer CLI & library driver for the automated zero-hand-proof
//! `@pre`/`@post`/`@inv` VC + `NobleNativeRefine` + `NobleRegionBridge` Option B
//! certification pipeline (`noble-witness-check certify-native-refine`).
//!
//! Strictly delegates all cryptographic binding, `@pre`/`@post`/`@inv` parsing,
//! fragment validation, `certified_bound_blake3` commitment, and `#![no_std]` CIC
//! kernel proof verification (`NoStdLeanKernel`) to pure zero-POSIX
//! `noble_verify_ext::vcgen_refine_pipeline`, augmented with `noble_ssa_ast`
//! alpha-normalized `ssa_blake3` parsing (ZERO compiler dependency).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use noble_pcc::cli::{cli_arg_val_checked, parse_opt_u64_checked};
use noble_pcc::pcc_elf::toolchain::{
    PINNED_LEANEXPORT_435_BLAKE3, PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_STORE_PREFIX,
    PINNED_LIBLEANSHARED_435_BLAKE3,
};
use noble_pcc::pcc_elf::NOBLE_TOOLCHAIN_DIR_ENV;
use noble_pcc::pqc_lms::{decode_hex, encode_hex};
use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::ReflectiveCodeLayout;
use noble_ssa_ast::{parse_store_world_ssa, LoadWidth, ScalarBinOp, StoreWidth, StoreWorldStmt};
#[cfg(unix)]
use noble_store_core::fs_slot::o_nofollow_flag;
use noble_store_core::fs_slot::{reject_symlink_in_path, verify_existing_dir_no_symlinks};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3,
    derive_delta_meaning_closure_blake3_reflective, BaseCheckpointRoots, BaseEnvCheckpoint,
    DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::option_b_dag::{decode_hex32_strict, ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::vcgen_refine_pipeline::{
    compiled_in_vcgen_pinned_base_decls, verify_native_refine_export_nostd, AnnotatedNssaSpec,
    AnnotatedSpecConfig, ConsumerNativeRefineStatement, LinearInsnBound, UntrustedLocationHints,
    VcGenRefineError, CALLEE_SAVED_VALID_MASK, E_VCGEN_BOUND_MISMATCH, E_VCGEN_SPEC_MISMATCH,
    E_VCGEN_TAMPERED_BYTES, VCGEN_REFINE_KERNEL_LIMITS, VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE,
    VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
};
use noble_witness_check::WitnessCheckError;
use serde::Serialize;

use crate::z3_contract_oracle::{
    parse_contract_spec_block, synthesize_behavioral_loop_hint_with_z3, BehavioralLoopHintBundle,
    Z3OracleConfig,
};

pub(crate) fn werr(code: &'static str, msg: impl Into<String>) -> WitnessCheckError {
    WitnessCheckError::new(code, msg)
}

fn decode_strict_hex_32(hex: &str, field: &str) -> Result<[u8; 32], WitnessCheckError> {
    let is_lower_hex = hex.len() == 64
        && hex
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'));
    if !is_lower_hex {
        return Err(werr(
            "E_WITNESS_INVALID_HEX",
            format!(
                "field `{field}` must be 64 lowercase hex chars, got len {}",
                hex.len()
            ),
        ));
    }
    decode_hex32_strict(hex).map_err(|e| {
        werr(
            "E_WITNESS_INVALID_HEX",
            format!("field `{field}` hex decode failed: {e}"),
        )
    })
}

/// Schema identifier for receipts emitted by `noble-witness-check certify-native-refine`.
pub const NATIVE_REFINE_CLI_RECEIPT_SCHEMA: &str = "noble-native-refine-vcgen-receipt/v1";

/// Schema identifier for closed-form composed validation reports matching `NobleNativeRefineExt4.lean`.
pub const COMPOSED_EXT4_REPORT_SCHEMA: &str = "noble-native-refine-ext4-composed-report/v1";

/// Schema identifier for arbitrary-depth acyclic DAG `call_sw` reports matching `NobleNativeRefineExt6.lean`.
pub const COMPOSED_EXT6_DAG_REPORT_SCHEMA: &str = "noble-native-refine-ext6-dag-report/v1";

/// Bound synthesis mode identifier reporting explicit closed-form synthesis (replacing existential fuel).
pub const BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4: &str = "closed_form_ext4";

/// Bound synthesis mode identifier for arbitrary-depth acyclic `call_sw` DAGs (`NobleNativeRefineExt6.lean`).
pub const BOUND_SYNTHESIS_MODE_ARBITRARY_DAG_EXT6: &str = "arbitrary_dag_ext6";

/// Maximum stratified `call_sw` call depth supported by legacy `NobleNativeRefineExt4.lean` (`top -> mid -> leaf`).
pub const MAX_SYNTH_CALL_DEPTH_EXT4: u8 = 2;

/// Maximum acyclic DAG `call_sw` call depth supported by `NobleNativeRefineExt6.lean` (`arbitrary_dag_ext6`).
pub const MAX_SYNTH_CALL_DEPTH: u8 = 64;

/// Denial code: unbounded loop (`while` / `loop`) rejected by closed-form bound synthesis.
pub const E_SYNTH_UNBOUNDED_LOOP: &str = "E_SYNTH_UNBOUNDED_LOOP";
/// Denial code: non-linear (`S * S`) loop nesting rejected by closed-form linear bound synthesis.
pub const E_SYNTH_NONLINEAR_LOOP: &str = "E_SYNTH_NONLINEAR_LOOP";
/// Denial code: `call_sw` references an uncertified or missing callee summary.
pub const E_SYNTH_UNCERTIFIED_CALLEE: &str = "E_SYNTH_UNCERTIFIED_CALLEE";
/// Denial code: `call_sw` callee fails callee-saved register or frame preservation contract.
pub const E_SYNTH_CALLEE_CLOBBER: &str = "E_SYNTH_CALLEE_CLOBBER";
/// Denial code: `call_sw` call chain exceeds maximum depth ceiling.
pub const E_SYNTH_CALL_DEPTH_EXCEEDED: &str = "E_SYNTH_CALL_DEPTH_EXCEEDED";
/// Denial code: `call_sw` call graph contains a cycle (self-loop or mutual recursion).
pub const E_SYNTH_CALL_CYCLE: &str = "E_SYNTH_CALL_CYCLE";
/// Denial code: synthesized peak stack exceeds caller `max_stack_bytes` budget.
pub const E_SYNTH_STACK_BUDGET_EXCEEDED: &str = "E_SYNTH_STACK_BUDGET_EXCEEDED";
/// Denial code: caller frame violates 8-byte alignment or System V 16-byte call-site alignment.
pub const E_SYNTH_FRAME_ALIGNMENT: &str = "E_SYNTH_FRAME_ALIGNMENT";
/// Denial code: checked `u64` arithmetic overflow during closed-form bound synthesis.
pub const E_SYNTH_OVERFLOW: &str = "E_SYNTH_OVERFLOW";

/// Status string when an Option B export passed both C1 AST/DAG audit and `#![no_std]` CIC kernel.
pub const NATIVE_REFINE_CERTIFIED_STATUS: &str = "certified_nostd_option_b";

/// Status string when only the consumer-owned statement was generated (no `--export-ndjson` supplied).
pub const NATIVE_REFINE_STATEMENT_ONLY_STATUS: &str = "statement_generated_unverified";

/// Default upper bound on source measure `S` when `--bound-max-s` is omitted.
pub const DEFAULT_BOUND_MAX_S: u64 = 1_000_000;

/// Default maximum stack bytes when `--max-stack-bytes` is omitted.
pub const DEFAULT_MAX_STACK_BYTES: u64 = 4096;

/// Default maximum Option B NDJSON export size (32 MiB).
pub const DEFAULT_MAX_EXPORT_BYTES: usize = 32 * 1024 * 1024;
const MAX_NSSA_INPUT_BYTES: usize = 4 * 1024 * 1024;
const MAX_HINTS_JSON_BYTES: usize = 4 * 1024 * 1024;

pub(crate) fn read_file_bounded(
    path: &str,
    max_bytes: usize,
    flag_label: &str,
) -> Result<Vec<u8>, WitnessCheckError> {
    let file = fs::File::open(path)
        .map_err(|e| werr("E_IO", format!("failed opening {flag_label} `{path}`: {e}")))?;
    let meta = file.metadata().map_err(|e| {
        werr(
            "E_IO",
            format!("fstat failed for {flag_label} `{path}`: {e}"),
        )
    })?;
    if !meta.is_file() {
        return Err(werr(
            "E_IO",
            format!("{flag_label} `{path}` must be a regular file"),
        ));
    }
    let mut buf = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| werr("E_IO", format!("failed reading {flag_label} `{path}`: {e}")))?;
    if buf.len() > max_bytes {
        return Err(werr(
            "E_IO",
            format!("{flag_label} `{path}` exceeds {max_bytes}-byte cap"),
        ));
    }
    Ok(buf)
}

/// Sealed CLI / library verdict minted ONLY by [`certify_native_refine_from_inputs`]
/// (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNativeRefineCliVerdict {
    schema: &'static str,
    status: &'static str,
    verification_stage: &'static str,
    admitted: bool,
    execution_admitted: bool,
    nostd_kernel_verified: bool,
    fn_name: String,
    theorem_name: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    claim_id: String,
    artifact_blake3: String,
    stmt_blake3: String,
    inv_blake3: String,
    loop_measure_blake3: String,
    bounded_loop_count: usize,
    generated_vc_count: usize,
    termination_measures: Vec<String>,
    certified_bound_blake3: String,
    bound_a: u64,
    bound_b: u64,
    bound_max_s: u64,
    bound_unit: &'static str,
    bound_accounting_rule: &'static str,
    bound_expr_json: String,
    bound_synthesis_mode: &'static str,
    call_sw_callees: Vec<String>,
    load_be_count: usize,
    store_be_count: usize,
    bswap_count: usize,
    synth_step_bound_a: u64,
    synth_step_bound_b: u64,
    synth_peak_stack_bytes: u64,
    spill_frame_bytes: u64,
    callee_saved_mask: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    export_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kernel_id: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    checked_decls: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    checked_theorems: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    checked_defs: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    axioms: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    admission_capability_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    receipt_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean_statement_source: Option<String>,
}

impl VerifiedNativeRefineCliVerdict {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn status(&self) -> &'static str {
        self.status
    }
    pub const fn verification_stage(&self) -> &'static str {
        self.verification_stage
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub const fn nostd_kernel_verified(&self) -> bool {
        self.nostd_kernel_verified
    }
    pub fn inv_blake3(&self) -> &str {
        &self.inv_blake3
    }
    pub fn loop_measure_blake3(&self) -> &str {
        &self.loop_measure_blake3
    }
    pub const fn bounded_loop_count(&self) -> usize {
        self.bounded_loop_count
    }
    pub const fn generated_vc_count(&self) -> usize {
        self.generated_vc_count
    }
    pub fn termination_measures(&self) -> &[String] {
        &self.termination_measures
    }
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }
    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }
    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }
    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }
    pub fn claim_id(&self) -> &str {
        &self.claim_id
    }
    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }
    pub fn stmt_blake3(&self) -> &str {
        &self.stmt_blake3
    }
    pub fn certified_bound_blake3(&self) -> &str {
        &self.certified_bound_blake3
    }
    pub const fn bound_a(&self) -> u64 {
        self.bound_a
    }
    pub const fn bound_b(&self) -> u64 {
        self.bound_b
    }
    pub const fn bound_synthesis_mode(&self) -> &'static str {
        self.bound_synthesis_mode
    }
    pub fn call_sw_callees(&self) -> &[String] {
        &self.call_sw_callees
    }
    pub const fn load_be_count(&self) -> usize {
        self.load_be_count
    }
    pub const fn store_be_count(&self) -> usize {
        self.store_be_count
    }
    pub const fn bswap_count(&self) -> usize {
        self.bswap_count
    }
    pub const fn synth_step_bound_a(&self) -> u64 {
        self.synth_step_bound_a
    }
    pub const fn synth_step_bound_b(&self) -> u64 {
        self.synth_step_bound_b
    }
    pub const fn synth_peak_stack_bytes(&self) -> u64 {
        self.synth_peak_stack_bytes
    }
    pub fn checked_decls(&self) -> Option<usize> {
        self.checked_decls
    }
    pub fn admission_capability_blake3(&self) -> Option<&str> {
        self.admission_capability_blake3.as_deref()
    }
    pub fn receipt_blake3(&self) -> Option<&str> {
        self.receipt_blake3.as_deref()
    }
}

/// Request parameters for [`certify_native_refine_from_inputs`].
///
/// Never-Regress Invariant #5: base semantic Merkle pins are strictly compiled-in
/// (`compiled_in_vcgen_pinned_base_decls()`) and CANNOT be supplied or overridden by callers.
#[derive(Clone, Debug)]
pub struct NativeRefineCertifyRequest<'a> {
    pub nssa_source: &'a str,
    pub bytes_hex: &'a str,
    pub hints_json: &'a str,
    pub export_ndjson: Option<&'a [u8]>,
    pub bound_a: Option<u64>,
    pub bound_b: Option<u64>,
    pub bound_max_s: u64,
    pub max_stack_bytes: u64,
    pub expected_certified_bound_blake3_hex: Option<&'a str>,
}

/// Certified callee summary consumed by closed-form step/stack synthesis
/// (mirrors `CalleeSpec4` + `SynthCallGraph` in `NobleNativeRefineExt4.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CalleeClosedFormSummary {
    pub name: String,
    pub call_depth: u8,
    pub frame_bytes: u64,
    pub step_bound_a: u64,
    pub step_bound_b: u64,
    pub peak_stack_bytes: u64,
    pub callee_saved_preserved: bool,
    pub frame_preserved: bool,
}

/// Deterministic closed-form step bound `slope_a * S + offset_b` synthesized directly from
/// `.nssa` syntax (mirrors `synthTopStepBound` in `NobleNativeRefineExt4.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ClosedFormStepBound {
    slope_a: u64,
    offset_b: u64,
    max_s: u64,
    call_sw_callees: Vec<String>,
    call_sw_count: usize,
    load_be_count: usize,
    store_be_count: usize,
    bswap_count: usize,
    simd_op_count: usize,
    bounded_loop_count: usize,
    max_call_depth: u8,
}

impl ClosedFormStepBound {
    pub const fn slope_a(&self) -> u64 {
        self.slope_a
    }
    pub const fn offset_b(&self) -> u64 {
        self.offset_b
    }
    pub const fn max_s(&self) -> u64 {
        self.max_s
    }
    pub fn eval_at(&self, s: u64) -> Option<u64> {
        self.slope_a.checked_mul(s)?.checked_add(self.offset_b)
    }
    pub fn call_sw_callees(&self) -> &[String] {
        &self.call_sw_callees
    }
    pub const fn call_sw_count(&self) -> usize {
        self.call_sw_count
    }
    pub const fn load_be_count(&self) -> usize {
        self.load_be_count
    }
    pub const fn store_be_count(&self) -> usize {
        self.store_be_count
    }
    pub const fn bswap_count(&self) -> usize {
        self.bswap_count
    }
    pub const fn simd_op_count(&self) -> usize {
        self.simd_op_count
    }
    pub const fn bounded_loop_count(&self) -> usize {
        self.bounded_loop_count
    }
    pub const fn max_call_depth(&self) -> u8 {
        self.max_call_depth
    }
}

/// Sealed static composed validation report (`Serialize`-only, `execution_admitted: false`)
/// minted exclusively by [`build_composed_ext4_validation_report`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ComposedExt4ValidationReport {
    schema: &'static str,
    verification_stage: &'static str,
    admitted: bool,
    execution_admitted: bool,
    bound_synthesis_mode: &'static str,
    fn_name: String,
    caller_frame_bytes: u64,
    max_stack_bytes: u64,
    max_call_depth: u8,
    call_sw_callees: Vec<String>,
    call_sw_count: usize,
    load_be_count: usize,
    store_be_count: usize,
    bswap_count: usize,
    simd_op_count: usize,
    bounded_loop_count: usize,
    synth_step_bound_a: u64,
    synth_step_bound_b: u64,
    synth_bound_max_s: u64,
    synth_peak_stack_bytes: u64,
    claimed_step_bound_a: u64,
    claimed_step_bound_b: u64,
    bound_budget_satisfied: bool,
    stack_budget_satisfied: bool,
}

impl ComposedExt4ValidationReport {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn verification_stage(&self) -> &'static str {
        self.verification_stage
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub const fn bound_synthesis_mode(&self) -> &'static str {
        self.bound_synthesis_mode
    }
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }
    pub const fn caller_frame_bytes(&self) -> u64 {
        self.caller_frame_bytes
    }
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }
    pub const fn max_call_depth(&self) -> u8 {
        self.max_call_depth
    }
    pub fn call_sw_callees(&self) -> &[String] {
        &self.call_sw_callees
    }
    pub const fn call_sw_count(&self) -> usize {
        self.call_sw_count
    }
    pub const fn load_be_count(&self) -> usize {
        self.load_be_count
    }
    pub const fn store_be_count(&self) -> usize {
        self.store_be_count
    }
    pub const fn bswap_count(&self) -> usize {
        self.bswap_count
    }
    pub const fn simd_op_count(&self) -> usize {
        self.simd_op_count
    }
    pub const fn bounded_loop_count(&self) -> usize {
        self.bounded_loop_count
    }
    pub const fn synth_step_bound_a(&self) -> u64 {
        self.synth_step_bound_a
    }
    pub const fn synth_step_bound_b(&self) -> u64 {
        self.synth_step_bound_b
    }
    pub const fn synth_peak_stack_bytes(&self) -> u64 {
        self.synth_peak_stack_bytes
    }
    pub const fn claimed_step_bound_a(&self) -> u64 {
        self.claimed_step_bound_a
    }
    pub const fn claimed_step_bound_b(&self) -> u64 {
        self.claimed_step_bound_b
    }
    pub const fn bound_budget_satisfied(&self) -> bool {
        self.bound_budget_satisfied
    }
    pub const fn stack_budget_satisfied(&self) -> bool {
        self.stack_budget_satisfied
    }
}

#[derive(Clone, Copy, Debug)]
struct LinearCost {
    a: u64,
    b: u64,
}

impl LinearCost {
    const ZERO: Self = Self { a: 0, b: 0 };

    fn checked_add(self, rhs: Self) -> Result<Self, WitnessCheckError> {
        let a = self
            .a
            .checked_add(rhs.a)
            .ok_or_else(|| werr(E_SYNTH_OVERFLOW, "closed-form step slope overflowed u64"))?;
        let b = self
            .b
            .checked_add(rhs.b)
            .ok_or_else(|| werr(E_SYNTH_OVERFLOW, "closed-form step offset overflowed u64"))?;
        Ok(Self { a, b })
    }

    fn max_componentwise(self, rhs: Self) -> Self {
        Self {
            a: self.a.max(rhs.a),
            b: self.b.max(rhs.b),
        }
    }
}

#[derive(Clone, Debug)]
struct SynthAccum {
    callees_seen: BTreeSet<String>,
    call_sw_count: usize,
    load_be_count: usize,
    store_be_count: usize,
    bswap_count: usize,
    simd_op_count: usize,
    bounded_loop_count: usize,
    max_call_depth: u8,
}

impl SynthAccum {
    fn empty() -> Self {
        Self {
            callees_seen: BTreeSet::new(),
            call_sw_count: 0,
            load_be_count: 0,
            store_be_count: 0,
            bswap_count: 0,
            simd_op_count: 0,
            bounded_loop_count: 0,
            max_call_depth: 0,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum ForTripSpec {
    Const(u64),
    ParamS,
}

fn checked_add_u64(x: u64, y: u64, label: &str) -> Result<u64, WitnessCheckError> {
    x.checked_add(y)
        .ok_or_else(|| werr(E_SYNTH_OVERFLOW, format!("{label} overflowed u64")))
}

fn checked_mul_u64(x: u64, y: u64, label: &str) -> Result<u64, WitnessCheckError> {
    x.checked_mul(y)
        .ok_or_else(|| werr(E_SYNTH_OVERFLOW, format!("{label} overflowed u64")))
}

fn strip_nssa_comment(raw: &str) -> &str {
    raw.split_once("//")
        .map_or(raw, |(before, _)| before)
        .trim()
}

fn extract_fn_name_from_nssa(source: &str) -> Result<String, WitnessCheckError> {
    for raw in source.lines() {
        let line = strip_nssa_comment(raw);
        if let Some(rest) = line.strip_prefix("fn ") {
            let name = rest.split('(').next().map_or("", str::trim);
            if !name.is_empty() {
                return Ok(name.to_string());
            }
        }
    }
    Err(werr(
        E_VCGEN_SPEC_MISMATCH,
        "missing `fn <name>(...)` header in `.nssa` source",
    ))
}

fn parse_for_trip_spec(header: &str) -> Result<ForTripSpec, WitnessCheckError> {
    let body_trimmed = header.trim_end_matches('{').trim();
    let Some((_, range_part)) = body_trimmed.split_once(" in ") else {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("malformed `for` loop header `{header}` (expected `for %i in 0..<bound> {{`)"),
        ));
    };
    let Some((lo_str, hi_str)) = range_part.trim().split_once("..") else {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("malformed `for` range `{range_part}` (expected `0..<bound>`)"),
        ));
    };
    let lo = lo_str.trim().parse::<u64>().map_err(|_| {
        werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("`for` loop lower bound `{lo_str}` must be a non-negative integer literal"),
        )
    })?;
    let hi = hi_str.trim();
    if let Ok(hi_num) = hi.parse::<u64>() {
        return Ok(ForTripSpec::Const(hi_num.saturating_sub(lo)));
    }
    if hi.starts_with('%') && hi.len() > 1 {
        if lo != 0 {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("parameterized `for` loop must start at 0, got `{lo}`"),
            ));
        }
        return Ok(ForTripSpec::ParamS);
    }
    Err(werr(
        E_VCGEN_SPEC_MISMATCH,
        format!("unsupported `for` upper bound `{hi}`"),
    ))
}

fn extract_call_sw_target_name(rhs: &str) -> Result<String, WitnessCheckError> {
    let after_kw = rhs
        .strip_prefix("call_sw ")
        .ok_or_else(|| werr(E_VCGEN_SPEC_MISMATCH, format!("malformed call_sw `{rhs}`")))?
        .trim();
    let target_tok = after_kw
        .split('(')
        .next()
        .map_or("", str::trim)
        .trim_start_matches('@');
    let canonical = target_tok.split('#').next().map_or("", str::trim);
    if canonical.is_empty() {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("empty `call_sw` callee name in `{rhs}`"),
        ));
    }
    Ok(canonical.to_string())
}

fn lookup_certified_callee<'a>(
    name: &str,
    callees: &'a [CalleeClosedFormSummary],
) -> Result<&'a CalleeClosedFormSummary, WitnessCheckError> {
    let callee = callees.iter().find(|c| c.name == name).ok_or_else(|| {
        werr(
            E_SYNTH_UNCERTIFIED_CALLEE,
            format!("`call_sw` invokes uncertified/unknown callee `{name}`"),
        )
    })?;
    if !callee.callee_saved_preserved || !callee.frame_preserved {
        return Err(werr(
            E_SYNTH_CALLEE_CLOBBER,
            format!(
                "callee `{name}` fails ABI contract (callee_saved_preserved={}, frame_preserved={})",
                callee.callee_saved_preserved, callee.frame_preserved
            ),
        ));
    }
    if callee.call_depth >= MAX_SYNTH_CALL_DEPTH {
        return Err(werr(
            E_SYNTH_CALL_DEPTH_EXCEEDED,
            format!(
                "calling `{name}` (depth {}) exceeds stratified MAX_SYNTH_CALL_DEPTH={MAX_SYNTH_CALL_DEPTH}",
                callee.call_depth
            ),
        ));
    }
    Ok(callee)
}

fn synth_simple_stmt_cost(
    line: &str,
    callees: &[CalleeClosedFormSummary],
    acc: &mut SynthAccum,
) -> Result<LinearCost, WitnessCheckError> {
    if line.is_empty() || line.starts_with('@') || line.starts_with("ret ") || line == "ret" {
        return Ok(LinearCost::ZERO);
    }
    if line.starts_with("buf.store_be.") {
        acc.store_be_count = acc.store_be_count.saturating_add(1);
        return Ok(LinearCost { a: 0, b: 2 });
    }
    if line.starts_with("buf.store.") {
        return Ok(LinearCost { a: 0, b: 1 });
    }
    if line.starts_with("simd.") || line.starts_with("avx2.") || line.starts_with("vmovdqu") {
        acc.simd_op_count = acc.simd_op_count.saturating_add(1);
        return Ok(LinearCost { a: 0, b: 4 });
    }
    if let Some((_, rhs_raw)) = line.split_once('=') {
        let rhs = rhs_raw.trim();
        if rhs.starts_with("call_sw ") {
            let name = extract_call_sw_target_name(rhs)?;
            let callee = lookup_certified_callee(&name, callees)?;
            let caller_depth = callee.call_depth.saturating_add(1);
            acc.max_call_depth = acc.max_call_depth.max(caller_depth);
            acc.call_sw_count = acc.call_sw_count.saturating_add(1);
            acc.callees_seen.insert(name);
            let b = checked_add_u64(callee.step_bound_b, 2, "call_sw overhead")?;
            return Ok(LinearCost {
                a: callee.step_bound_a,
                b,
            });
        }
        if rhs.starts_with("buf.load_be.") {
            acc.load_be_count = acc.load_be_count.saturating_add(1);
            return Ok(LinearCost { a: 0, b: 2 });
        }
        if rhs.starts_with("bswap.") || rhs.starts_with("bswap ") {
            acc.bswap_count = acc.bswap_count.saturating_add(1);
            return Ok(LinearCost { a: 0, b: 1 });
        }
        if rhs.starts_with("simd.")
            || rhs.starts_with("avx2.")
            || rhs.starts_with("vpaddq")
            || rhs.starts_with("vmovdqu")
        {
            acc.simd_op_count = acc.simd_op_count.saturating_add(1);
            return Ok(LinearCost { a: 0, b: 4 });
        }
    }
    Ok(LinearCost { a: 0, b: 1 })
}

fn synth_for_loop(
    header: &str,
    lines: &[&str],
    idx: &mut usize,
    callees: &[CalleeClosedFormSummary],
    acc: &mut SynthAccum,
) -> Result<LinearCost, WitnessCheckError> {
    if !header.ends_with('{') {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("`for` loop `{header}` must open a `{{` block"),
        ));
    }
    let trip = parse_for_trip_spec(header)?;
    acc.bounded_loop_count = acc.bounded_loop_count.saturating_add(1);
    let body = synth_block_lines(lines, idx, callees, acc)?;
    match trip {
        ForTripSpec::Const(k) => {
            if body.a != 0 {
                return Err(werr(
                    E_SYNTH_NONLINEAR_LOOP,
                    "nested S-dependent loop inside constant-trip `for` loop",
                ));
            }
            let iter_step = checked_add_u64(body.b, 3, "const-loop iter cost")?;
            let body_total = checked_mul_u64(k, iter_step, "const-loop total")?;
            let b = checked_add_u64(body_total, 2, "const-loop exit overhead")?;
            Ok(LinearCost { a: 0, b })
        }
        ForTripSpec::ParamS => {
            if body.a != 0 {
                return Err(werr(
                    E_SYNTH_NONLINEAR_LOOP,
                    "nested parameterized `for` loop (non-linear S*S cost) rejected",
                ));
            }
            let slope = checked_add_u64(body.b, 3, "param-loop slope")?;
            Ok(LinearCost { a: slope, b: 2 })
        }
    }
}

fn synth_if_branch(
    header: &str,
    lines: &[&str],
    idx: &mut usize,
    callees: &[CalleeClosedFormSummary],
    acc: &mut SynthAccum,
) -> Result<LinearCost, WitnessCheckError> {
    if !header.ends_with('{') {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("`if` branch `{header}` must open a `{{` block"),
        ));
    }
    let then_cost = synth_block_lines(lines, idx, callees, acc)?;
    let else_cost = if *idx < lines.len() && lines[*idx].starts_with("else") {
        let else_hdr = lines[*idx];
        *idx = idx.saturating_add(1);
        if !else_hdr.ends_with('{') {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("`else` branch `{else_hdr}` must open a `{{` block"),
            ));
        }
        synth_block_lines(lines, idx, callees, acc)?
    } else {
        LinearCost::ZERO
    };
    then_cost
        .max_componentwise(else_cost)
        .checked_add(LinearCost { a: 0, b: 2 })
}

fn synth_block_lines(
    lines: &[&str],
    idx: &mut usize,
    callees: &[CalleeClosedFormSummary],
    acc: &mut SynthAccum,
) -> Result<LinearCost, WitnessCheckError> {
    let mut total = LinearCost::ZERO;
    while *idx < lines.len() {
        let line = lines[*idx];
        *idx = idx.saturating_add(1);
        if line == "}" {
            return Ok(total);
        }
        if line.starts_with("while ") || line.starts_with("loop ") || line == "loop {" {
            return Err(werr(
                E_SYNTH_UNBOUNDED_LOOP,
                format!("unbounded loop `{line}` rejected by closed-form bound synthesis"),
            ));
        }
        let step_cost = if line.starts_with("for ") {
            synth_for_loop(line, lines, idx, callees, acc)?
        } else if line.starts_with("if ") {
            synth_if_branch(line, lines, idx, callees, acc)?
        } else {
            synth_simple_stmt_cost(line, callees, acc)?
        };
        total = total.checked_add(step_cost)?;
    }
    Err(werr(
        E_VCGEN_SPEC_MISMATCH,
        "unclosed `{` block in `.nssa` function body",
    ))
}

/// Synthesize an explicit deterministic closed-form linear step bound `a * S + b`
/// directly from `.nssa` source + certified callee summaries (matching `synthTopStepBound`
/// in `NobleNativeRefineExt4.lean`: prologue/epilogue/ret overhead `+ 3`, zero existential fuel).
pub fn synth_closed_form_step_bound(
    nssa_source: &str,
    callees: &[CalleeClosedFormSummary],
    bound_max_s: u64,
) -> Result<ClosedFormStepBound, WitnessCheckError> {
    let mut body_lines: Vec<&str> = Vec::new();
    let mut in_fn = false;
    for raw in nssa_source.lines() {
        let line = strip_nssa_comment(raw);
        if line.is_empty() || line.starts_with('@') {
            continue;
        }
        if !in_fn {
            if line.starts_with("fn ") && line.ends_with('{') {
                in_fn = true;
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("} else {") {
            body_lines.push("}");
            body_lines.push("else {");
            let trimmed = rest.trim();
            if !trimmed.is_empty() {
                body_lines.push(trimmed);
            }
        } else {
            body_lines.push(line);
        }
    }
    if !in_fn {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            "missing `fn <name>(...) {` body in `.nssa` source",
        ));
    }
    let mut idx = 0usize;
    let mut acc = SynthAccum::empty();
    let body_cost = synth_block_lines(&body_lines, &mut idx, callees, &mut acc)?;
    let offset_b = checked_add_u64(body_cost.b, 3, "prologue/epilogue/ret step overhead")?;
    let max_eval = checked_mul_u64(body_cost.a, bound_max_s, "closed-form bound at max_s")?;
    let _ = checked_add_u64(max_eval, offset_b, "closed-form bound total at max_s")?;

    Ok(ClosedFormStepBound {
        slope_a: body_cost.a,
        offset_b,
        max_s: bound_max_s,
        call_sw_callees: acc.callees_seen.into_iter().collect(),
        call_sw_count: acc.call_sw_count,
        load_be_count: acc.load_be_count,
        store_be_count: acc.store_be_count,
        bswap_count: acc.bswap_count,
        simd_op_count: acc.simd_op_count,
        bounded_loop_count: acc.bounded_loop_count,
        max_call_depth: acc.max_call_depth,
    })
}

/// Synthesize exact deterministic closed-form peak stack usage in bytes across a caller frame
/// and all invoked certified `call_sw` callees (matching `synthTopStackBound` in
/// `NobleNativeRefineExt4.lean`: `max(caller_frame, caller_frame + 8 + callee.peak_stack_bytes)`).
pub fn synth_closed_form_stack_bound(
    caller_frame_bytes: u64,
    callees: &[CalleeClosedFormSummary],
    invoked_callees: &[String],
) -> Result<u64, WitnessCheckError> {
    if caller_frame_bytes % 8 != 0 {
        return Err(werr(
            E_SYNTH_FRAME_ALIGNMENT,
            format!("caller_frame_bytes={caller_frame_bytes} must be 8-byte aligned"),
        ));
    }
    if !invoked_callees.is_empty() && caller_frame_bytes % 16 != 8 {
        return Err(werr(
            E_SYNTH_FRAME_ALIGNMENT,
            format!(
                "non-leaf caller_frame_bytes={caller_frame_bytes} must satisfy frame % 16 == 8 for System V 16B call-site alignment"
            ),
        ));
    }
    let mut peak = caller_frame_bytes;
    for name in invoked_callees {
        let callee = lookup_certified_callee(name, callees)?;
        let with_ret_slot = checked_add_u64(caller_frame_bytes, 8, "call return slot")?;
        let call_peak = checked_add_u64(
            with_ret_slot,
            callee.peak_stack_bytes,
            "composed call peak stack",
        )?;
        peak = peak.max(call_peak);
    }
    Ok(peak)
}

fn resolve_and_check_composed_budgets(
    nssa_source: &str,
    synth_step: &ClosedFormStepBound,
    synth_peak_stack: u64,
    claimed_bound_a: Option<u64>,
    claimed_bound_b: Option<u64>,
    max_stack_bytes: u64,
) -> Result<(u64, u64), WitnessCheckError> {
    let (claimed_a, claimed_b) = match (claimed_bound_a, claimed_bound_b) {
        (Some(a), Some(b)) => (a, b),
        (Some(_), None) | (None, Some(_)) => {
            return Err(werr(
                E_VCGEN_BOUND_MISMATCH,
                "both `claimed_bound_a` and `claimed_bound_b` must be provided together",
            ));
        }
        (None, None) => match extract_bound_directive_from_source(nssa_source)? {
            Some(pair) => pair,
            None => (synth_step.slope_a(), synth_step.offset_b()),
        },
    };
    if claimed_a < synth_step.slope_a() || claimed_b < synth_step.offset_b() {
        return Err(werr(
            E_VCGEN_BOUND_MISMATCH,
            format!(
                "under-reported step bound ({claimed_a}*S + {claimed_b}) < synthesized closed-form bound ({}*S + {})",
                synth_step.slope_a(),
                synth_step.offset_b()
            ),
        ));
    }
    if max_stack_bytes < synth_peak_stack {
        return Err(werr(
            E_SYNTH_STACK_BUDGET_EXCEEDED,
            format!(
                "synthesized peak stack ({synth_peak_stack} B) exceeds max_stack_bytes ({max_stack_bytes} B)"
            ),
        ));
    }
    Ok((claimed_a, claimed_b))
}

/// Build a fail-closed static composed validation report (`execution_admitted: false`)
/// combining closed-form step-bound synthesis, closed-form peak-stack synthesis, `call_sw`
/// callee ABI verification, and big-endian `load_be`/`store_be`/`bswap` op accounting.
pub fn build_composed_ext4_validation_report(
    nssa_source: &str,
    caller_frame_bytes: u64,
    callees: &[CalleeClosedFormSummary],
    claimed_bound_a: Option<u64>,
    claimed_bound_b: Option<u64>,
    bound_max_s: u64,
    max_stack_bytes: u64,
) -> Result<ComposedExt4ValidationReport, WitnessCheckError> {
    let fn_name = extract_fn_name_from_nssa(nssa_source)?;
    let synth_step = synth_closed_form_step_bound(nssa_source, callees, bound_max_s)?;
    if synth_step.max_call_depth() > MAX_SYNTH_CALL_DEPTH_EXT4 {
        return Err(werr(
            E_SYNTH_CALL_DEPTH_EXCEEDED,
            format!(
                "Ext4 stratified call_sw depth {} exceeds MAX_SYNTH_CALL_DEPTH_EXT4=\
                 {MAX_SYNTH_CALL_DEPTH_EXT4} (use validate_ext6_dag_call_sw up to \
                 {MAX_SYNTH_CALL_DEPTH})",
                synth_step.max_call_depth()
            ),
        ));
    }
    let synth_peak_stack =
        synth_closed_form_stack_bound(caller_frame_bytes, callees, synth_step.call_sw_callees())?;
    let (claimed_a, claimed_b) = resolve_and_check_composed_budgets(
        nssa_source,
        &synth_step,
        synth_peak_stack,
        claimed_bound_a,
        claimed_bound_b,
        max_stack_bytes,
    )?;

    Ok(ComposedExt4ValidationReport {
        schema: COMPOSED_EXT4_REPORT_SCHEMA,
        verification_stage: VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
        admitted: false,
        execution_admitted: false,
        bound_synthesis_mode: BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4,
        fn_name,
        caller_frame_bytes,
        max_stack_bytes,
        max_call_depth: synth_step.max_call_depth(),
        call_sw_callees: synth_step.call_sw_callees().to_vec(),
        call_sw_count: synth_step.call_sw_count(),
        load_be_count: synth_step.load_be_count(),
        store_be_count: synth_step.store_be_count(),
        bswap_count: synth_step.bswap_count(),
        simd_op_count: synth_step.simd_op_count(),
        bounded_loop_count: synth_step.bounded_loop_count(),
        synth_step_bound_a: synth_step.slope_a(),
        synth_step_bound_b: synth_step.offset_b(),
        synth_bound_max_s: bound_max_s,
        synth_peak_stack_bytes: synth_peak_stack,
        claimed_step_bound_a: claimed_a,
        claimed_step_bound_b: claimed_b,
        bound_budget_satisfied: true,
        stack_budget_satisfied: true,
    })
}

fn map_vcgen_err(err: VcGenRefineError) -> WitnessCheckError {
    WitnessCheckError::new(err.code, err.message)
}

fn extract_bound_directive_from_source(
    source: &str,
) -> Result<Option<(u64, u64)>, WitnessCheckError> {
    for raw_line in source.lines() {
        let line = raw_line
            .split_once("//")
            .map_or(raw_line, |(before, _)| before)
            .trim();
        if let Some(rest) = line.strip_prefix("@bound ") {
            let compact: String = rest.chars().filter(|c| !c.is_ascii_whitespace()).collect();
            let Some((lhs, rhs)) = compact.split_once("*S+") else {
                return Err(werr(
                    E_VCGEN_BOUND_MISMATCH,
                    format!("malformed `@bound` directive `{rest}` (expected `<A> * S + <B>`)"),
                ));
            };
            let a = lhs.parse::<u64>().map_err(|_| {
                werr(
                    E_VCGEN_BOUND_MISMATCH,
                    format!("invalid `@bound` slope `{lhs}`"),
                )
            })?;
            let b = rhs.parse::<u64>().map_err(|_| {
                werr(
                    E_VCGEN_BOUND_MISMATCH,
                    format!("invalid `@bound` offset `{rhs}`"),
                )
            })?;
            return Ok(Some((a, b)));
        }
    }
    Ok(None)
}

fn derive_conservative_linear_bound(
    hints: &UntrustedLocationHints,
    max_s: u64,
) -> Result<LinearInsnBound, WitnessCheckError> {
    let num_frags = hints.fragment_offsets.len() as u64;
    let max_frag_len = hints
        .fragment_offsets
        .iter()
        .map(|f| f.len)
        .max()
        .unwrap_or(0);
    let a = num_frags.checked_mul(max_frag_len).ok_or_else(|| {
        werr(
            E_VCGEN_BOUND_MISMATCH,
            "conservative linear bound slope overflowed u64",
        )
    })?;
    LinearInsnBound::new(a, max_frag_len, max_s).map_err(map_vcgen_err)
}

/// Core consumer pipeline entry point (zero compiler deps):
/// parses `.nssa` via `noble-ssa-ast` + `AnnotatedNssaSpec`, validates untrusted
/// `UntrustedLocationHints` against loader-view bytes, builds `ConsumerNativeRefineStatement`,
/// and (when `export_ndjson` is supplied) verifies the Option B proof via `#![no_std]`
/// `NoStdLeanKernel` and mints an `AdmissionCapability`-backed receipt verdict.
pub fn certify_native_refine_from_inputs(
    req: &NativeRefineCertifyRequest<'_>,
) -> Result<VerifiedNativeRefineCliVerdict, WitnessCheckError> {
    let NativeRefineCertifyRequest {
        nssa_source,
        bytes_hex,
        hints_json,
        export_ndjson,
        bound_a,
        bound_b,
        bound_max_s,
        max_stack_bytes,
        expected_certified_bound_blake3_hex,
    } = req;

    // 1. Strip `@post`/`@inv`/`@bound` directives (which `AnnotatedNssaSpec` validates strictly below)
    //    and parse the executable `.nssa` body with trusted `noble-ssa-ast` to obtain the exact
    //    alpha-normalized `ssa_blake3`.
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(nssa_source);
    let parsed_ssa = parse_store_world_ssa(&exec_nssa).map_err(|e| {
        werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("trusted noble-ssa-ast parse failed: {e}"),
        )
    })?;
    let authoritative_ssa_blake3 = decode_hex32_strict(parsed_ssa.ssa_blake3()).map_err(|e| {
        werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("invalid ssa_blake3 from noble-ssa-ast: {e}"),
        )
    })?;

    // 2. Decode raw native code bytes strictly.
    let trimmed_hex = bytes_hex.trim();
    if trimmed_hex.is_empty() {
        return Err(werr(
            E_VCGEN_TAMPERED_BYTES,
            "loader-view `--bytes-hex` must be non-empty",
        ));
    }
    let loader_rx_bytes = decode_hex(trimmed_hex).map_err(|e| {
        werr(
            E_VCGEN_TAMPERED_BYTES,
            format!("invalid hex in `--bytes-hex`: {e}"),
        )
    })?;

    // 3. Parse untrusted compiler location hints (strict zero-duplicate-key JSON).
    let hints = UntrustedLocationHints::parse_strict_json(hints_json).map_err(map_vcgen_err)?;

    // 4. Resolve checked linear native-instruction bound `(A, B)`.
    let linear_bound = match (*bound_a, *bound_b) {
        (Some(a), Some(b)) => LinearInsnBound::new(a, b, *bound_max_s).map_err(map_vcgen_err)?,
        (Some(_), None) | (None, Some(_)) => {
            return Err(werr(
                E_VCGEN_BOUND_MISMATCH,
                "both `--bound-a` and `--bound-b` must be provided together",
            ));
        }
        (None, None) => match extract_bound_directive_from_source(nssa_source)? {
            Some((a, b)) => LinearInsnBound::new(a, b, *bound_max_s).map_err(map_vcgen_err)?,
            None => derive_conservative_linear_bound(&hints, *bound_max_s)?,
        },
    };

    // 5. Build consumer-parsed `AnnotatedNssaSpec` and `ConsumerNativeRefineStatement`.
    let spec = AnnotatedNssaSpec::parse_with_config(
        nssa_source,
        &AnnotatedSpecConfig {
            linear_bound,
            target_abi: "x86_64-sysv",
            max_stack_bytes: *max_stack_bytes,
            callee_saved_mask: CALLEE_SAVED_VALID_MASK,
            authoritative_ssa_blake3: Some(authoritative_ssa_blake3),
        },
    )
    .map_err(map_vcgen_err)?;

    let statement = ConsumerNativeRefineStatement::build(spec, &hints, &loader_rx_bytes)
        .map_err(map_vcgen_err)?;

    let expected_bound_b3 = match *expected_certified_bound_blake3_hex {
        Some(hex) => {
            let parsed = decode_strict_hex_32(hex, "expected_certified_bound_blake3")?;
            if parsed != statement.certified_bound_blake3() {
                return Err(werr(
                    E_VCGEN_BOUND_MISMATCH,
                    format!(
                        "expected_certified_bound_blake3 `{hex}` disagrees with consumer-derived `{}`",
                        encode_hex(&statement.certified_bound_blake3())
                    ),
                ));
            }
            parsed
        }
        None => statement.certified_bound_blake3(),
    };

    let pb = statement.spec().proven_bound();
    let preflight = statement.spec().preflight_summary();
    let inv_blake3_hex = encode_hex(&statement.spec().inv_blake3());
    let loop_measure_blake3_hex = encode_hex(&statement.spec().loop_measure_blake3());
    let bounded_loop_count = preflight.bounded_loop_count();
    let generated_vc_count = preflight.generated_vc_count();
    let termination_measures: Vec<String> = statement
        .spec()
        .loop_vc_plans()
        .iter()
        .map(|p| p.termination_measure().canonical_expr().to_string())
        .collect();
    let synth_step = synth_closed_form_step_bound(nssa_source, &[], *bound_max_s)?;
    let synth_peak_stack_bytes = synth_closed_form_stack_bound(
        statement.spill_frame_bytes(),
        &[],
        synth_step.call_sw_callees(),
    )?;
    if synth_peak_stack_bytes > *max_stack_bytes {
        return Err(werr(
            E_SYNTH_STACK_BUDGET_EXCEEDED,
            format!(
                "synthesized peak stack ({synth_peak_stack_bytes} B) exceeds max_stack_bytes ({max_stack_bytes} B)"
            ),
        ));
    }

    // 6. If `--export-ndjson` is supplied, execute `#![no_std]` C1 + CIC kernel verification
    //    strictly against compiled-in Merkle-pinned Lean 4.35 `NobleNssaVcGen` + `NobleNativeRefine`
    //    + `NobleRegionBridge` declarations (Never-Regress Invariant #5: zero caller pin overrides).
    if let Some(raw_ndjson) = *export_ndjson {
        let pins = compiled_in_vcgen_pinned_base_decls();
        let receipt = verify_native_refine_export_nostd(
            &statement,
            raw_ndjson,
            pins,
            &expected_bound_b3,
            &VCGEN_REFINE_KERNEL_LIMITS,
            DEFAULT_MAX_EXPORT_BYTES,
        )
        .map_err(map_vcgen_err)?;

        let checked = receipt.checked_export();
        return Ok(VerifiedNativeRefineCliVerdict {
            schema: NATIVE_REFINE_CLI_RECEIPT_SCHEMA,
            status: NATIVE_REFINE_CERTIFIED_STATUS,
            verification_stage: VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE,
            admitted: true,
            execution_admitted: true,
            nostd_kernel_verified: true,
            fn_name: receipt.fn_name().to_string(),
            theorem_name: statement.theorem_name().to_string(),
            spec_id: encode_hex(&receipt.spec_id()),
            contract_id: encode_hex(&receipt.contract_id()),
            abi_id: encode_hex(&receipt.abi_id()),
            claim_id: encode_hex(&receipt.claim_id()),
            artifact_blake3: encode_hex(&receipt.artifact_blake3()),
            stmt_blake3: encode_hex(&receipt.stmt_blake3()),
            inv_blake3: inv_blake3_hex,
            loop_measure_blake3: loop_measure_blake3_hex,
            bounded_loop_count,
            generated_vc_count,
            termination_measures,
            certified_bound_blake3: encode_hex(&receipt.certified_bound_blake3()),
            bound_a: statement.spec().linear_bound().a(),
            bound_b: statement.spec().linear_bound().b(),
            bound_max_s: statement.spec().linear_bound().max_s(),
            bound_unit: pb.unit().as_str(),
            bound_accounting_rule: pb.accounting_rule().as_str(),
            bound_expr_json: pb.expr().to_canonical_json(),
            bound_synthesis_mode: BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4,
            call_sw_callees: synth_step.call_sw_callees().to_vec(),
            load_be_count: synth_step.load_be_count(),
            store_be_count: synth_step.store_be_count(),
            bswap_count: synth_step.bswap_count(),
            synth_step_bound_a: synth_step.slope_a(),
            synth_step_bound_b: synth_step.offset_b(),
            synth_peak_stack_bytes,
            spill_frame_bytes: statement.spill_frame_bytes(),
            callee_saved_mask: statement.callee_saved_mask(),
            export_blake3: Some(encode_hex(&receipt.export_blake3())),
            kernel_id: Some(checked.kernel_id()),
            checked_decls: Some(checked.checked_decls()),
            checked_theorems: Some(checked.checked_theorems()),
            checked_defs: Some(checked.checked_defs()),
            axioms: Some(checked.axioms().to_vec()),
            admission_capability_blake3: Some(encode_hex(
                &receipt.admission_capability().capability_blake3(),
            )),
            receipt_blake3: Some(encode_hex(&receipt.receipt_blake3())),
            lean_statement_source: None,
        });
    }

    // Without `--export-ndjson`: honestly enforce `static_preflight_only` (`execution_admitted: false`)!
    Ok(VerifiedNativeRefineCliVerdict {
        schema: NATIVE_REFINE_CLI_RECEIPT_SCHEMA,
        status: NATIVE_REFINE_STATEMENT_ONLY_STATUS,
        verification_stage: VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
        admitted: false,
        execution_admitted: false,
        nostd_kernel_verified: false,
        fn_name: statement.spec().fn_name().to_string(),
        theorem_name: statement.theorem_name().to_string(),
        spec_id: encode_hex(&statement.spec().spec_id()),
        contract_id: encode_hex(&statement.spec().contract_id()),
        abi_id: encode_hex(&statement.spec().abi_id()),
        claim_id: encode_hex(&statement.claim_id()),
        artifact_blake3: encode_hex(&statement.artifact_blake3()),
        stmt_blake3: encode_hex(&statement.stmt_blake3()),
        inv_blake3: inv_blake3_hex,
        loop_measure_blake3: loop_measure_blake3_hex,
        bounded_loop_count,
        generated_vc_count,
        termination_measures,
        certified_bound_blake3: encode_hex(&statement.certified_bound_blake3()),
        bound_a: statement.spec().linear_bound().a(),
        bound_b: statement.spec().linear_bound().b(),
        bound_max_s: statement.spec().linear_bound().max_s(),
        bound_unit: pb.unit().as_str(),
        bound_accounting_rule: pb.accounting_rule().as_str(),
        bound_expr_json: pb.expr().to_canonical_json(),
        bound_synthesis_mode: BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4,
        call_sw_callees: synth_step.call_sw_callees().to_vec(),
        load_be_count: synth_step.load_be_count(),
        store_be_count: synth_step.store_be_count(),
        bswap_count: synth_step.bswap_count(),
        synth_step_bound_a: synth_step.slope_a(),
        synth_step_bound_b: synth_step.offset_b(),
        synth_peak_stack_bytes,
        spill_frame_bytes: statement.spill_frame_bytes(),
        callee_saved_mask: statement.callee_saved_mask(),
        export_blake3: None,
        kernel_id: None,
        checked_decls: None,
        checked_theorems: None,
        checked_defs: None,
        axioms: None,
        admission_capability_blake3: None,
        receipt_blake3: None,
        lean_statement_source: Some(statement.lean_statement_source().to_string()),
    })
}

/// Denial code: unknown CLI argument passed to `certify-native-refine` (including removed
/// `--pinned-base-json` override flags).
pub const E_CLI_UNKNOWN_ARG: &str = "E_CLI_UNKNOWN_ARG";

pub(crate) fn check_cli_flags_with_bools(
    cmd_label: &str,
    rest: &[String],
    value_flags: &[&str],
    bool_flags: &[&str],
    unknown_code: &'static str,
) -> Result<(), WitnessCheckError> {
    let mut seen = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        let is_val = value_flags.contains(&tok);
        let is_bool = bool_flags.contains(&tok);
        if !is_val && !is_bool {
            return Err(werr(
                unknown_code,
                format!("{cmd_label}: unknown argument `{tok}`"),
            ));
        }
        if !seen.insert(tok) {
            return Err(werr(
                "E_USAGE",
                format!("{cmd_label}: duplicate flag `{tok}`"),
            ));
        }
        if is_val {
            if idx + 1 >= rest.len() {
                return Err(werr(
                    "E_USAGE",
                    format!("{cmd_label}: flag `{tok}` requires a value"),
                ));
            }
            idx = idx.saturating_add(2);
        } else {
            idx = idx.saturating_add(1);
        }
    }
    Ok(())
}

/// CLI handler for `noble-witness-check certify-native-refine`.
pub fn run_certify_native_refine_cli(
    rest: &[String],
) -> Result<VerifiedNativeRefineCliVerdict, WitnessCheckError> {
    check_cli_flags_with_bools(
        "certify-native-refine",
        rest,
        &[
            "--nssa",
            "--bytes-hex",
            "--hints-json",
            "--export-ndjson",
            "--out-receipt",
            "--bound-a",
            "--bound-b",
            "--bound-max-s",
            "--max-stack-bytes",
            "--expected-certified-bound-blake3",
        ],
        &[],
        E_CLI_UNKNOWN_ARG,
    )?;

    let opt_str = |flag: &str| -> Result<Option<String>, WitnessCheckError> {
        cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message))
    };
    let req_str = |flag: &str| -> Result<String, WitnessCheckError> {
        opt_str(flag)?.ok_or_else(|| {
            werr(
                "E_USAGE",
                format!("certify-native-refine requires {flag} <VALUE>"),
            )
        })
    };

    let nssa_path = req_str("--nssa")?;
    let bytes_hex = req_str("--bytes-hex")?;
    let hints_path = req_str("--hints-json")?;
    let export_path = opt_str("--export-ndjson")?;
    let out_receipt_path = opt_str("--out-receipt")?;
    let bound_a =
        parse_opt_u64_checked(rest, "--bound-a").map_err(|e| werr("E_USAGE", e.message))?;
    let bound_b =
        parse_opt_u64_checked(rest, "--bound-b").map_err(|e| werr("E_USAGE", e.message))?;
    let bound_max_s = parse_opt_u64_checked(rest, "--bound-max-s")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_BOUND_MAX_S);
    let max_stack_bytes = parse_opt_u64_checked(rest, "--max-stack-bytes")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_MAX_STACK_BYTES);
    let expected_bound_hex = opt_str("--expected-certified-bound-blake3")?;

    let nssa_bytes = read_file_bounded(&nssa_path, MAX_NSSA_INPUT_BYTES, "--nssa")?;
    let nssa_source = String::from_utf8(nssa_bytes).map_err(|e| {
        werr(
            "E_IO",
            format!("--nssa `{nssa_path}` is not valid UTF-8: {e}"),
        )
    })?;
    let hints_bytes = read_file_bounded(&hints_path, MAX_HINTS_JSON_BYTES, "--hints-json")?;
    let hints_json = String::from_utf8(hints_bytes).map_err(|e| {
        werr(
            "E_IO",
            format!("--hints-json `{hints_path}` is not valid UTF-8: {e}"),
        )
    })?;
    let export_bytes = match export_path {
        Some(p) => Some(read_file_bounded(
            &p,
            DEFAULT_MAX_EXPORT_BYTES,
            "--export-ndjson",
        )?),
        None => None,
    };

    let verdict = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: &nssa_source,
        bytes_hex: &bytes_hex,
        hints_json: &hints_json,
        export_ndjson: export_bytes.as_deref(),
        bound_a,
        bound_b,
        bound_max_s,
        max_stack_bytes,
        expected_certified_bound_blake3_hex: expected_bound_hex.as_deref(),
    })?;

    if let Some(out_path) = out_receipt_path {
        let json = serde_json::to_string_pretty(&verdict)
            .map_err(|e| werr("E_IO", format!("failed serializing receipt JSON: {e}")))?;
        fs::write(&out_path, json).map_err(|e| {
            werr(
                "E_IO",
                format!("failed writing --out-receipt `{out_path}`: {e}"),
            )
        })?;
    }

    Ok(verdict)
}

// ============================================================================
// Automated Ext5 Behavioral Certificate Generation & Live Lean 4.35 NLD1 Export
// (z3_contract_oracle -> native_refine_cli Ext5 -> Lean 4.35 -> NLD1 -> Gate 17)
// ============================================================================

/// Schema identifier for untrusted `NobleNativeRefineExt5` behavioral certificate plans.
pub const EXT5_BEHAVIORAL_CERT_PLAN_SCHEMA: &str = "noble-ext5-behavioral-cert-plan/v1";

/// Lean 4.35 code-chunks definition name emitted in automated behavioral certificates.
pub const EXT5_AUTO_CODE_DEF: &str = "NobleUcmAutoCode";

/// Lean 4.35 straight-line `Ext5SpecProg` definition name.
pub const EXT5_AUTO_SPEC_DEF: &str = "NobleUcmAutoSpec";

/// Lean 4.35 finite `step_bound` definition name for straight-line kernels.
pub const EXT5_AUTO_STEP_BOUND_DEF: &str = "NobleUcmAutoStepBound";

/// Lean 4.35 `HintLoopProg` definition name for Z3-hint-guided bounded loops.
pub const EXT5_AUTO_LOOP_DEF: &str = "NobleUcmAutoLoop";

/// Lean 4.35 `Z3LoopInvHint` definition name for Z3-hint-guided bounded loops.
pub const EXT5_AUTO_HINT_DEF: &str = "NobleUcmAutoHint";

/// Lean 4.35 behavioral certificate theorem target root exported to `NLD1`.
pub const EXT5_AUTO_TARGET_ROOT: &str = "NobleUcmAuto.behavioral_ok";

/// Chunk width (bytes per `List UInt8` chunk) for `Ext5` behavioral code definitions.
pub const EXT5_AUTO_CHUNK_BYTES: usize = 32;

/// Environment variable pointing to a directory containing compiled `NobleNativeRefineExt5.olean`.
pub const NOBLE_LEAN_OLEAN_DIR_ENV: &str = "NOBLE_LEAN_OLEAN_DIR";

/// Environment variable pointing to the Lean 4.35 bin directory (`lean` + `leanexport`).
pub const NOBLE_LEAN_BIN_DIR_ENV: &str = "NOBLE_LEAN_BIN_DIR";

/// Error code: `.nssa` program falls outside the automated `Ext5` behavioral fragment.
pub const E_EXT5_BEHAVIORAL_UNSUPPORTED: &str = "E_EXT5_BEHAVIORAL_UNSUPPORTED";

/// Error code: Lean 4.35 toolchain or `NobleNativeRefineExt5.olean` directory unavailable.
pub const E_EXT5_LEAN_UNAVAILABLE: &str = "E_EXT5_LEAN_UNAVAILABLE";

/// Error code: Lean 4.35 certificate elaboration or `leanexport` failed closed.
pub const E_EXT5_LEAN_ELAB_FAILED: &str = "E_EXT5_LEAN_ELAB_FAILED";

/// Error code: resolved `NobleNativeRefineExt5.olean` base checkpoint meaning closure disagrees
/// with the compiled-in canonical pin (`PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3` /
/// `PINNED_EXT5_HINT_LOOP_CERT_MEANING_BLAKE3`).
pub const E_EXT5_BASE_PIN_MISMATCH: &str = "E_EXT5_BASE_PIN_MISMATCH";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/NobleNativeRefineExt5.lean`.
pub const PINNED_EXT5_SOURCE_BLAKE3: &str =
    "6021dd0865c9ffd2bc33e2102ce0700811f1712c9a19cbf366e67fcd14e41425";

/// Compiled-in canonical `BaseEnvCheckpoint` meaning-closure BLAKE3 for
/// `NobleNativeExt5.BehavioralScalarKernelCert` (plus `behavioralScalarKernelCert_of_validate`,
/// `Decidable.decide`, `UInt8.instOfNat`, `BitVec.instOfNat`) compiled from
/// `NobleNativeRefineExt5.lean` (`PINNED_EXT5_SOURCE_BLAKE3`).
pub const PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3: &str =
    "64a79c99c9725c75475faeccf1fda902bc7aae33cdab701a76c8e02bad0f95e2";

/// Compiled-in canonical `BaseEnvCheckpoint` meaning-closure BLAKE3 for
/// `NobleNativeExt5.BehavioralHintLoopCert` (abstract hint-loop model; never eligible for
/// `ProofAdmitted`).
pub const PINNED_EXT5_HINT_LOOP_CERT_MEANING_BLAKE3: &str =
    "63ecd69a1e0629f322eb04e43acb4ed9149aa35e34538e9f14e58d492b2db357";

const EXT5_MAX_BASE_NDJSON_BYTES: usize = 64 * 1024 * 1024;
/// Kernel check limits sized for `NobleNativeRefineExt5` base + behavioral delta replay
/// (matching `VCGEN_REFINE_KERNEL_LIMITS`).
pub const EXT5_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 100_000_000,
    max_depth: 512,
    max_expr_nodes: 10_000_000,
    max_decls: 100_000,
};

/// Closed enum classifying which proved-sound `NobleNativeRefineExt5` discharge path applies.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Ext5BehavioralCertKind {
    StraightLineExt5 {
        ret_slot: usize,
        stmt_count: usize,
        code_len_bytes: usize,
    },
    HintGuidedBoundedLoop {
        init_const: u64,
        step_const: u64,
        trip_count: u64,
        body_insns: u64,
        prologue_insns: u64,
        epilogue_insns: u64,
        post_target: u64,
        claimed_bound_a: u64,
        claimed_bound_b: u64,
        ranking_fn_formula: String,
        no_wrap_64_formula: String,
    },
}

impl Ext5BehavioralCertKind {
    /// True ONLY for certificates that decode and semantically refine the exact compiled x86-64
    /// machine bytes (`BehavioralScalarKernelCert`). `HintGuidedBoundedLoop` proves only an
    /// abstract loop model and NEVER refines compiled machine bytes.
    pub const fn refines_exact_machine_bytes(&self) -> bool {
        match self {
            Self::StraightLineExt5 {
                ret_slot: _,
                stmt_count: _,
                code_len_bytes: _,
            } => true,
            Self::HintGuidedBoundedLoop {
                init_const: _,
                step_const: _,
                trip_count: _,
                body_insns: _,
                prologue_insns: _,
                epilogue_insns: _,
                post_target: _,
                claimed_bound_a: _,
                claimed_bound_b: _,
                ranking_fn_formula: _,
                no_wrap_64_formula: _,
            } => false,
        }
    }
}

/// Sealed untrusted `NobleNativeRefineExt5` behavioral certificate plan produced by
/// [`generate_ext5_behavioral_certificate`] (`Serialize` only — ZERO `Deserialize`, ZERO `Default`).
///
/// Always carries `admitted: false, execution_admitted: false` until independently elaborated by
/// Lean 4.35 and replayed through Gate 17 (`verify_npkg_v3_embed_admitted`).
///
/// ```compile_fail,E0451
/// use noble_tools::native_refine_cli::{Ext5BehavioralCertKind, Ext5BehavioralCertPlan};
/// use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
/// fn forge() -> Ext5BehavioralCertPlan {
///     Ext5BehavioralCertPlan {
///         schema: "noble-ext5-behavioral-cert-plan/v1",
///         admitted: true,
///         execution_admitted: true,
///         fn_name: String::new(),
///         ssa_blake3: String::new(),
///         code_def: String::new(),
///         target_root: String::new(),
///         step_bound: 1,
///         cert_kind: Ext5BehavioralCertKind::StraightLineExt5 {
///             ret_slot: 0,
///             stmt_count: 1,
///             code_len_bytes: 1,
///         },
///         lean_module_source: String::new(),
///         expected_statement: OptionBNoStdExprAst::Const(String::new()),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Ext5BehavioralCertPlan {
    schema: &'static str,
    admitted: bool,
    execution_admitted: bool,
    fn_name: String,
    ssa_blake3: String,
    code_def: String,
    target_root: String,
    step_bound: u64,
    cert_kind: Ext5BehavioralCertKind,
    lean_module_source: String,
    #[serde(skip_serializing)]
    expected_statement: OptionBNoStdExprAst,
}

impl Ext5BehavioralCertPlan {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }
    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }
    pub fn code_def(&self) -> &str {
        self.code_def.as_str()
    }
    pub fn target_root(&self) -> &str {
        self.target_root.as_str()
    }
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }
    pub fn cert_kind(&self) -> &Ext5BehavioralCertKind {
        &self.cert_kind
    }
    pub fn lean_module_source(&self) -> &str {
        self.lean_module_source.as_str()
    }
    pub fn expected_statement(&self) -> &OptionBNoStdExprAst {
        &self.expected_statement
    }
    pub const fn refines_exact_machine_bytes(&self) -> bool {
        self.cert_kind.refines_exact_machine_bytes()
    }
}

/// Sealed bundle holding a real Lean 4.35-elaborated `NobleNativeRefineExt5` `NLD1` proof delta
/// plus its verified `BaseEnvCheckpoint` and consumer-owned statement / meaning-closure pin.
///
/// Still unadmitted until replayed through Gate 17 (`verify_npkg_v3_embed_admitted`)!
///
/// ```compile_fail,E0616
/// use noble_tools::native_refine_cli::Ext5ElaboratedNld1Bundle;
/// fn forge(b: Ext5ElaboratedNld1Bundle) -> u64 {
///     b.step_bound
/// }
/// ```
#[derive(Clone)]
pub struct Ext5ElaboratedNld1Bundle {
    base_checkpoint: Arc<BaseEnvCheckpoint>,
    nld1_bytes: Vec<u8>,
    expected_statement: OptionBNoStdExprAst,
    meaning_closure_blake3: [u8; 32],
    code_def: String,
    target_root: String,
    code_layout: ByteListLayout,
    step_bound: u64,
    cert_kind: Ext5BehavioralCertKind,
    toolchain_pinned: bool,
    lean_binary_blake3: String,
    leanexport_binary_blake3: String,
}

impl std::fmt::Debug for Ext5ElaboratedNld1Bundle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ext5ElaboratedNld1Bundle")
            .field("nld1_bytes_len", &self.nld1_bytes.len())
            .field(
                "meaning_closure_blake3",
                &encode_hex(&self.meaning_closure_blake3),
            )
            .field("code_def", &self.code_def)
            .field("target_root", &self.target_root)
            .field("code_layout", &self.code_layout)
            .field("step_bound", &self.step_bound)
            .field("cert_kind", &self.cert_kind)
            .field("toolchain_pinned", &self.toolchain_pinned)
            .field("lean_binary_blake3", &self.lean_binary_blake3)
            .field("leanexport_binary_blake3", &self.leanexport_binary_blake3)
            .finish()
    }
}

impl Ext5ElaboratedNld1Bundle {
    pub fn base_checkpoint(&self) -> &BaseEnvCheckpoint {
        self.base_checkpoint.as_ref()
    }
    pub fn nld1_bytes(&self) -> &[u8] {
        self.nld1_bytes.as_slice()
    }
    pub fn expected_statement(&self) -> &OptionBNoStdExprAst {
        &self.expected_statement
    }
    pub const fn meaning_closure_blake3(&self) -> [u8; 32] {
        self.meaning_closure_blake3
    }
    pub fn code_def(&self) -> &str {
        self.code_def.as_str()
    }
    pub fn target_root(&self) -> &str {
        self.target_root.as_str()
    }
    pub const fn code_layout(&self) -> ByteListLayout {
        self.code_layout
    }
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }
    pub fn cert_kind(&self) -> &Ext5BehavioralCertKind {
        &self.cert_kind
    }
    pub const fn refines_exact_machine_bytes(&self) -> bool {
        self.cert_kind.refines_exact_machine_bytes()
    }
    pub const fn toolchain_pinned(&self) -> bool {
        self.toolchain_pinned
    }
    pub fn lean_binary_blake3(&self) -> &str {
        self.lean_binary_blake3.as_str()
    }
    pub fn leanexport_binary_blake3(&self) -> &str {
        self.leanexport_binary_blake3.as_str()
    }
}

fn render_lean_chunked_bytes(bytes: &[u8], chunk_size: usize) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_mul(6).saturating_add(16));
    out.push('[');
    for (ci, chunk) in bytes.chunks(chunk_size).enumerate() {
        if ci > 0 {
            out.push_str(", ");
        }
        out.push('[');
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "0x{b:02X}");
        }
        out.push(']');
    }
    out.push(']');
    out
}

fn translate_stmt_to_ext5_spec_lean(stmt: &StoreWorldStmt) -> Option<String> {
    match stmt {
        StoreWorldStmt::Nop => Some("NobleNativeExt5.ScalarSpecStmt.nop".to_string()),
        StoreWorldStmt::SetConst { dst, imm } => Some(format!(
            "(NobleNativeExt5.ScalarSpecStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
        )),
        StoreWorldStmt::Copy { dst, src } => {
            Some(format!("(NobleNativeExt5.ScalarSpecStmt.copy {dst} {src})"))
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => match op {
            ScalarBinOp::Add => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.add {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Sub => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.sub {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Band => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.band {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Bor => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.bor {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Bxor => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.bxor {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Mul => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.mul {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Shl => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.shl {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Shr => Some(format!(
                "(NobleNativeExt5.ScalarSpecStmt.binOp NobleNativeExt5.ScalarBinOpKind.shr {dst} {lhs} {rhs})"
            )),
            ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => None,
        },
        StoreWorldStmt::Pair(first, second) => {
            let a = translate_stmt_to_ext5_spec_lean(first)?;
            let b = translate_stmt_to_ext5_spec_lean(second)?;
            Some(format!("(NobleNativeExt5.ScalarSpecStmt.seq {a} {b})"))
        }
        StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::IfNz {
            cond: _,
            then_body: _,
            else_body: _,
        }
        | StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => None,
    }
}

fn stmt_contains_for_loop(stmt: &StoreWorldStmt) -> bool {
    match stmt {
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        } => true,
        StoreWorldStmt::Pair(a, b) => stmt_contains_for_loop(a) || stmt_contains_for_loop(b),
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => stmt_contains_for_loop(then_body) || stmt_contains_for_loop(else_body),
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => false,
    }
}

fn expected_stmt_app3(head: &str, a: &str, b: &str, c: &str) -> OptionBNoStdExprAst {
    let ab = OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::app(
            OptionBNoStdExprAst::Const(head.to_string()),
            OptionBNoStdExprAst::Const(a.to_string()),
        ),
        OptionBNoStdExprAst::Const(b.to_string()),
    );
    OptionBNoStdExprAst::app(ab, OptionBNoStdExprAst::Const(c.to_string()))
}

fn scalar_is_sysv_callee_saved(reg: u8) -> bool {
    matches!(reg, 3 | 4 | 5 | 12 | 13 | 14 | 15)
}

fn scalar_mk_reg(hi_bit: bool, lo3: u8) -> u8 {
    ((if hi_bit { 8 } else { 0 }) + (lo3 & 7)) & 15
}

fn decode_scalar_x86_rex_one(code: &[u8], pc: usize, b0: u8) -> Option<(u8, usize)> {
    let rex_r = ((b0 >> 2) & 1) == 1;
    let rex_b = (b0 & 1) == 1;
    let op = *code.get(pc + 1)?;
    match op {
        0x89 => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 3))
            } else {
                None
            }
        }
        0x8B => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((scalar_mk_reg(rex_r, (modrm >> 3) & 7), pc + 3))
            } else {
                None
            }
        }
        0xB8..=0xBF if !rex_r => {
            code.get(pc + 2..pc + 10)?;
            Some((scalar_mk_reg(rex_b, op - 0xB8), pc + 10))
        }
        0xC7 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 && ((modrm >> 3) & 7) == 0 {
                code.get(pc + 3..pc + 7)?;
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 7))
            } else {
                None
            }
        }
        0x0F => {
            let op2 = *code.get(pc + 2)?;
            let modrm = *code.get(pc + 3)?;
            if op2 == 0xAF && modrm >> 6 == 3 {
                Some((scalar_mk_reg(rex_r, (modrm >> 3) & 7), pc + 4))
            } else {
                None
            }
        }
        0x69 => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                code.get(pc + 3..pc + 7)?;
                Some((scalar_mk_reg(rex_r, (modrm >> 3) & 7), pc + 7))
            } else {
                None
            }
        }
        0x83 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            let _imm8 = *code.get(pc + 3)?;
            if modrm >> 6 == 3 && matches!((modrm >> 3) & 7, 0 | 1 | 4 | 5 | 6) {
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 4))
            } else {
                None
            }
        }
        0x81 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 && matches!((modrm >> 3) & 7, 0 | 1 | 4 | 5 | 6) {
                code.get(pc + 3..pc + 7)?;
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 7))
            } else {
                None
            }
        }
        0xC1 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            let _imm8 = *code.get(pc + 3)?;
            if modrm >> 6 == 3 && matches!((modrm >> 3) & 7, 0 | 4 | 5) {
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 4))
            } else {
                None
            }
        }
        0xD3 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 && matches!((modrm >> 3) & 7, 0 | 4 | 5) {
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 3))
            } else {
                None
            }
        }
        0x01 | 0x29 | 0x21 | 0x09 | 0x31 => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((scalar_mk_reg(rex_b, modrm & 7), pc + 3))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Decode compiled straight-line scalar x86-64 bytes using the exact `decodeScalarX86One`
/// grammar from `NobleNativeRefineExt5.lean`, requiring zero callee-saved writes and exact
/// `next_pc == code.len()` at `0xC3` (`ret`), returning the exact decoded instruction count.
pub fn count_decoded_scalar_x86_insns(code: &[u8]) -> Option<u64> {
    let mut pc = 0usize;
    let mut steps = 0u64;
    while pc < code.len() {
        let b0 = *code.get(pc)?;
        if b0 == 0xC3 {
            return if pc + 1 == code.len() {
                steps.checked_add(1)
            } else {
                None
            };
        }
        let (dst, next_pc) = if (0xB8..=0xBF).contains(&b0) {
            code.get(pc + 1..pc + 5)?;
            (scalar_mk_reg(false, b0 - 0xB8), pc + 5)
        } else if b0 == 0x41 {
            let op = *code.get(pc + 1)?;
            if (0xB8..=0xBF).contains(&op) {
                code.get(pc + 2..pc + 6)?;
                (scalar_mk_reg(true, op - 0xB8), pc + 6)
            } else {
                return None;
            }
        } else if b0 == 0x31 {
            let modrm = *code.get(pc + 1)?;
            let r1 = (modrm >> 3) & 7;
            let r2 = modrm & 7;
            if modrm >> 6 == 3 && r1 == r2 {
                (scalar_mk_reg(false, r2), pc + 2)
            } else {
                return None;
            }
        } else if b0 == 0x45 {
            let op = *code.get(pc + 1)?;
            let modrm = *code.get(pc + 2)?;
            let r1 = (modrm >> 3) & 7;
            let r2 = modrm & 7;
            if op == 0x31 && modrm >> 6 == 3 && r1 == r2 {
                (scalar_mk_reg(true, r2), pc + 3)
            } else {
                return None;
            }
        } else if matches!(b0, 0x48 | 0x49 | 0x4C | 0x4D) {
            decode_scalar_x86_rex_one(code, pc, b0)?
        } else {
            return None;
        };
        if scalar_is_sysv_callee_saved(dst) {
            return None;
        }
        pc = next_pc;
        steps = steps.checked_add(1)?;
    }
    None
}

fn build_straight_line_ext5_plan(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
    compiled_text_bytes: &[u8],
    body_lean: &str,
) -> Option<Ext5BehavioralCertPlan> {
    if compiled_text_bytes.is_empty() || prog.arity() > 4 {
        return None;
    }
    let step_bound = count_decoded_scalar_x86_insns(compiled_text_bytes)?;
    if step_bound == 0 || step_bound == u64::MAX {
        return None;
    }
    let chunks_lean = render_lean_chunked_bytes(compiled_text_bytes, EXT5_AUTO_CHUNK_BYTES);
    let lean_module_source = format!(
        "import NobleNativeRefineExt5\n\n\
         def {EXT5_AUTO_CODE_DEF} : List (List UInt8) :=\n  {chunks_lean}\n\n\
         def {EXT5_AUTO_SPEC_DEF} : NobleNativeExt5.ScalarSpecProg :=\n  \
         {{ retSlot := {}, body := {body_lean} }}\n\n\
         def {EXT5_AUTO_STEP_BOUND_DEF} : Nat := {step_bound}\n\n\
         theorem {EXT5_AUTO_TARGET_ROOT} : NobleNativeExt5.BehavioralScalarKernelCert \
         {EXT5_AUTO_CODE_DEF} {EXT5_AUTO_SPEC_DEF} {EXT5_AUTO_STEP_BOUND_DEF} :=\n  \
         NobleNativeExt5.behavioralScalarKernelCert_of_validate \
         {EXT5_AUTO_CODE_DEF} {EXT5_AUTO_SPEC_DEF} {EXT5_AUTO_STEP_BOUND_DEF} (by decide)\n",
        prog.ret_slot()
    );
    let expected_statement = expected_stmt_app3(
        "NobleNativeExt5.BehavioralScalarKernelCert",
        EXT5_AUTO_CODE_DEF,
        EXT5_AUTO_SPEC_DEF,
        EXT5_AUTO_STEP_BOUND_DEF,
    );
    Some(Ext5BehavioralCertPlan {
        schema: EXT5_BEHAVIORAL_CERT_PLAN_SCHEMA,
        admitted: false,
        execution_admitted: false,
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        code_def: EXT5_AUTO_CODE_DEF.to_string(),
        target_root: EXT5_AUTO_TARGET_ROOT.to_string(),
        step_bound,
        cert_kind: Ext5BehavioralCertKind::StraightLineExt5 {
            ret_slot: prog.ret_slot(),
            stmt_count: prog.body().stmt_count(),
            code_len_bytes: compiled_text_bytes.len(),
        },
        lean_module_source,
        expected_statement,
    })
}

fn build_hint_loop_ext5_plan(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
    compiled_text_bytes: &[u8],
    bundle: &BehavioralLoopHintBundle,
) -> Option<Ext5BehavioralCertPlan> {
    if compiled_text_bytes.is_empty() || !bundle.is_all_obligations_unsat() {
        return None;
    }
    let trip_count = bundle.bound_const()?;
    let init_const = bundle.init_const();
    let step_const = bundle.step_const();
    let delta_u128 = u128::from(step_const).checked_mul(u128::from(trip_count))?;
    let total_u128 = u128::from(init_const).checked_add(delta_u128)?;
    let post_target = u64::try_from(total_u128).ok()?;

    let body_insns = 4u64;
    let prologue_insns = 2u64;
    let epilogue_insns = 3u64;
    let per_iter = body_insns.checked_add(3)?;
    let _loop_steps = trip_count.checked_mul(per_iter)?;
    let claimed_bound_a = per_iter;
    let claimed_bound_b = prologue_insns.checked_add(epilogue_insns)?.checked_add(2)?;
    // Audit2-CRITICAL-1: `BehavioralHintLoopCert` proves only an abstract Z3-guided loop model
    // and does NOT decode or refine compiled x86-64 machine bytes. Never claim a finite machine
    // `step_bound` (`u64::MAX` prevents any fabricated bound or `ProofAdmitted` promotion).
    let step_bound = u64::MAX;

    let chunks_lean = render_lean_chunked_bytes(compiled_text_bytes, EXT5_AUTO_CHUNK_BYTES);
    let lean_module_source = format!(
        "import NobleNativeRefineExt5\n\n\
         def {EXT5_AUTO_CODE_DEF} : List (List UInt8) :=\n  {chunks_lean}\n\n\
         def {EXT5_AUTO_LOOP_DEF} : NobleNativeExt5.HintLoopProg := {{\n  \
         initAcc := BitVec.ofNat 64 {init_const},\n  \
         stepVal := BitVec.ofNat 64 {step_const},\n  \
         tripCount := {trip_count},\n  \
         bodyInsns := {body_insns},\n  \
         prologueInsns := {prologue_insns},\n  \
         epilogueInsns := {epilogue_insns},\n  \
         postTarget := BitVec.ofNat 64 {post_target}\n}}\n\n\
         def {EXT5_AUTO_HINT_DEF} : NobleNativeExt5.Z3LoopInvHint := {{\n  \
         initConst := BitVec.ofNat 64 {init_const},\n  \
         stepConst := BitVec.ofNat 64 {step_const},\n  \
         maxTrips := {trip_count},\n  \
         claimedBoundA := {claimed_bound_a},\n  \
         claimedBoundB := {claimed_bound_b},\n  \
         noWrapFlag := true,\n  \
         rankingFlag := true\n}}\n\n\
         theorem {EXT5_AUTO_TARGET_ROOT} : NobleNativeExt5.BehavioralHintLoopCert \
         {EXT5_AUTO_CODE_DEF} {EXT5_AUTO_LOOP_DEF} {EXT5_AUTO_HINT_DEF} :=\n  \
         NobleNativeExt5.behavioralHintLoopCert_of_validate \
         {EXT5_AUTO_CODE_DEF} {EXT5_AUTO_LOOP_DEF} {EXT5_AUTO_HINT_DEF} \
         (by decide) (by decide)\n"
    );
    let expected_statement = expected_stmt_app3(
        "NobleNativeExt5.BehavioralHintLoopCert",
        EXT5_AUTO_CODE_DEF,
        EXT5_AUTO_LOOP_DEF,
        EXT5_AUTO_HINT_DEF,
    );
    Some(Ext5BehavioralCertPlan {
        schema: EXT5_BEHAVIORAL_CERT_PLAN_SCHEMA,
        admitted: false,
        execution_admitted: false,
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        code_def: EXT5_AUTO_CODE_DEF.to_string(),
        target_root: EXT5_AUTO_TARGET_ROOT.to_string(),
        step_bound,
        cert_kind: Ext5BehavioralCertKind::HintGuidedBoundedLoop {
            init_const,
            step_const,
            trip_count,
            body_insns,
            prologue_insns,
            epilogue_insns,
            post_target,
            claimed_bound_a,
            claimed_bound_b,
            ranking_fn_formula: bundle.ranking_fn_formula().to_string(),
            no_wrap_64_formula: bundle.no_wrap_64_formula().to_string(),
        },
        lean_module_source,
        expected_statement,
    })
}

/// Generate an untrusted `NobleNativeRefineExt5` behavioral certificate plan from `.nssa` source,
/// compiled x86-64 machine bytes, and an optional Z3 [`BehavioralLoopHintBundle`].
///
/// - For straight-line scalar `.nssa` (`arity <= 4`), emits a `BehavioralNativeKernelCert` plan.
/// - For linear bounded loops (`for`), queries Z3 via [`synthesize_behavioral_loop_hint_with_z3`]
///   (unless `z3_hint` is already supplied) and emits a `BehavioralHintLoopCert` plan when all 5
///   `QF_BV` obligations return `unsat`.
/// - Returns `Ok(None)` honestly when the term falls outside the automated `Ext5` fragment.
pub fn generate_ext5_behavioral_certificate(
    nssa_source: &str,
    compiled_text_bytes: &[u8],
    z3_hint: Option<&BehavioralLoopHintBundle>,
) -> Result<Option<Ext5BehavioralCertPlan>, WitnessCheckError> {
    if compiled_text_bytes.is_empty() {
        return Ok(None);
    }
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(nssa_source);
    let prog = parse_store_world_ssa(&exec_nssa).map_err(|e| {
        werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("trusted noble-ssa-ast parse failed during Ext5 cert planning: {e}"),
        )
    })?;
    if let Some(body_lean) = translate_stmt_to_ext5_spec_lean(prog.body()) {
        return Ok(build_straight_line_ext5_plan(
            &prog,
            compiled_text_bytes,
            &body_lean,
        ));
    }
    if stmt_contains_for_loop(prog.body()) {
        let owned_hint = match z3_hint {
            Some(h) => Some(h.clone()),
            None => match parse_contract_spec_block(nssa_source) {
                Ok(spec) => {
                    synthesize_behavioral_loop_hint_with_z3(&spec, &Z3OracleConfig::new()).ok()
                }
                Err(_) => None,
            },
        };
        if let Some(ref hint) = owned_hint {
            return Ok(build_hint_loop_ext5_plan(&prog, compiled_text_bytes, hint));
        }
    }
    Ok(None)
}

fn discover_lean435_bin_dir() -> Option<PathBuf> {
    if let Ok(dir) = std::env::var(NOBLE_LEAN_BIN_DIR_ENV) {
        let p = PathBuf::from(dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(p);
        }
    }
    if let Ok(tc) = std::env::var(NOBLE_TOOLCHAIN_DIR_ENV) {
        let p = PathBuf::from(tc).join("bin");
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(p);
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for entry in std::env::split_paths(&path_var) {
            if entry.join("lean").is_file() && entry.join("leanexport").is_file() {
                return Some(entry);
            }
        }
    }
    let pinned_bin = PathBuf::from(PINNED_LEAN_435_STORE_PREFIX).join("bin");
    if pinned_bin.join("lean").is_file() && pinned_bin.join("leanexport").is_file() {
        return Some(pinned_bin);
    }
    None
}

fn resolve_ext5_olean_dir(override_dir: Option<&Path>) -> Option<PathBuf> {
    if let Some(dir) = override_dir {
        if dir.join("NobleNativeRefineExt5.olean").is_file() {
            return Some(dir.to_path_buf());
        }
        return None;
    }
    if let Ok(dir) = std::env::var(NOBLE_LEAN_OLEAN_DIR_ENV) {
        let p = PathBuf::from(dir);
        if p.join("NobleNativeRefineExt5.olean").is_file() {
            return Some(p);
        }
    }
    None
}

struct Ext5TempDirGuard(PathBuf);

impl Ext5TempDirGuard {
    fn create(prefix: &str) -> Result<Self, WitnessCheckError> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("noble-{prefix}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir).map_err(|e| {
            werr(
                "E_IO",
                format!("failed creating temp dir `{}`: {e}", dir.display()),
            )
        })?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        self.0.as_path()
    }
}

impl Drop for Ext5TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn prepend_path_env(bin_dir: &Path) -> String {
    match std::env::var("PATH") {
        Ok(cur) if !cur.is_empty() => format!("{}:{cur}", bin_dir.display()),
        _ => bin_dir.display().to_string(),
    }
}

fn expected_ext5_base_pin(is_loop_cert: bool) -> &'static str {
    if is_loop_cert {
        PINNED_EXT5_HINT_LOOP_CERT_MEANING_BLAKE3
    } else {
        PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3
    }
}

fn check_lean435_toolchain_digests(
    lean_bin_dir: &Path,
) -> Result<(bool, String, String), WitnessCheckError> {
    let lean_path = lean_bin_dir.join("lean");
    let export_path = lean_bin_dir.join("leanexport");
    let lean_bytes = fs::read(&lean_path).map_err(|e| {
        werr(
            E_EXT5_LEAN_UNAVAILABLE,
            format!("failed reading `{}`: {e}", lean_path.display()),
        )
    })?;
    let export_bytes = fs::read(&export_path).map_err(|e| {
        werr(
            E_EXT5_LEAN_UNAVAILABLE,
            format!("failed reading `{}`: {e}", export_path.display()),
        )
    })?;
    let lean_b3 = blake3::hash(&lean_bytes).to_hex().to_string();
    let export_b3 = blake3::hash(&export_bytes).to_hex().to_string();
    let lib_ok = lean_bin_dir
        .parent()
        .map(|root| root.join("lib/lean/libleanshared.so"))
        .filter(|p| p.is_file())
        .map(|p| {
            fs::read(&p).ok().is_some_and(|b| {
                blake3::hash(&b).to_hex().as_str() == PINNED_LIBLEANSHARED_435_BLAKE3
            })
        })
        .unwrap_or(false);
    let toolchain_pinned = lean_b3 == PINNED_LEAN_435_BINARY_BLAKE3
        && export_b3 == PINNED_LEANEXPORT_435_BLAKE3
        && lib_ok;
    Ok((toolchain_pinned, lean_b3, export_b3))
}

fn get_or_build_ext5_base_checkpoint(
    lean_bin_dir: &Path,
    olean_dir: &Path,
    is_loop_cert: bool,
) -> Result<Arc<BaseEnvCheckpoint>, WitnessCheckError> {
    static CACHE: OnceLock<Mutex<BTreeMap<(PathBuf, [u8; 32], bool), Arc<BaseEnvCheckpoint>>>> =
        OnceLock::new();
    let canon_olean = fs::canonicalize(olean_dir).unwrap_or_else(|_| olean_dir.to_path_buf());
    let olean_file_bytes =
        fs::read(canon_olean.join("NobleNativeRefineExt5.olean")).map_err(|e| {
            werr(
                E_EXT5_LEAN_UNAVAILABLE,
                format!(
                    "failed reading NobleNativeRefineExt5.olean in `{}`: {e}",
                    canon_olean.display()
                ),
            )
        })?;
    let olean_file_b3 = *blake3::hash(&olean_file_bytes).as_bytes();
    let expected_pin = expected_ext5_base_pin(is_loop_cert);
    let key = (canon_olean.clone(), olean_file_b3, is_loop_cert);
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(hit) = guard.get(&key) {
            let cached_hex = encode_hex(&hit.closure_blake3());
            if cached_hex != expected_pin {
                return Err(werr(
                    E_EXT5_BASE_PIN_MISMATCH,
                    format!(
                        "cached NobleNativeRefineExt5 base closure `{cached_hex}` != pinned `{expected_pin}`"
                    ),
                ));
            }
            return Ok(Arc::clone(hit));
        }
    }
    let base_roots: &[&str] = if is_loop_cert {
        &[
            "NobleNativeExt5.behavioralHintLoopCert_of_validate",
            "Decidable.decide",
            "UInt8.instOfNat",
            "BitVec.instOfNat",
        ]
    } else {
        &[
            "NobleNativeExt5.behavioralScalarKernelCert_of_validate",
            "Decidable.decide",
            "UInt8.instOfNat",
            "BitVec.instOfNat",
        ]
    };
    let mut cmd = Command::new(lean_bin_dir.join("leanexport"));
    cmd.arg("NobleNativeRefineExt5")
        .arg("--")
        .args(base_roots)
        .env("LEAN_PATH", &canon_olean)
        .env("PATH", prepend_path_env(lean_bin_dir));
    let out = cmd.output().map_err(|e| {
        werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!("failed running leanexport for Ext5 base checkpoint: {e}"),
        )
    })?;
    if !out.status.success() {
        return Err(werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!(
                "leanexport failed for NobleNativeRefineExt5 base checkpoint: {}",
                String::from_utf8_lossy(&out.stderr)
            ),
        ));
    }
    let cp = checkpoint_base_env(
        &out.stdout,
        BaseCheckpointRoots::ReachableFrom(base_roots),
        EXT5_MAX_BASE_NDJSON_BYTES,
        &EXT5_KERNEL_LIMITS,
    )
    .map_err(|e| {
        werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!(
                "failed checkpointing NobleNativeRefineExt5 base env ({}): {}",
                e.code, e.message
            ),
        )
    })?;
    let actual_pin = encode_hex(&cp.closure_blake3());
    if actual_pin != expected_pin {
        return Err(werr(
            E_EXT5_BASE_PIN_MISMATCH,
            format!(
                "resolved NobleNativeRefineExt5.olean base meaning-closure `{actual_pin}` != \
                 compiled-in pin `{expected_pin}` (refusing unpinned or tampered .olean dir `{}`)",
                canon_olean.display()
            ),
        ));
    }
    let arc = Arc::new(cp);
    if let Ok(mut guard) = cache.lock() {
        guard.insert(key, Arc::clone(&arc));
    }
    Ok(arc)
}

/// Elaborate an [`Ext5BehavioralCertPlan`] with real Lean 4.35 (`lean` + `leanexport`), encode a
/// genuine `NLD1` proof delta against the pinned `NobleNativeRefineExt5` base checkpoint, and
/// derive its consumer-owned `meaning_closure_blake3` pin ready for Gate 17
/// (`verify_npkg_v3_embed_admitted`).
pub fn elaborate_and_export_ext5_behavioral_nld1(
    plan: &Ext5BehavioralCertPlan,
    lean_olean_dir_override: Option<&Path>,
) -> Result<Ext5ElaboratedNld1Bundle, WitnessCheckError> {
    let lean_bin_dir = discover_lean435_bin_dir().ok_or_else(|| {
        werr(
            E_EXT5_LEAN_UNAVAILABLE,
            "Lean 4.35 (lean + leanexport) not found in NOBLE_LEAN_BIN_DIR, NOBLE_TOOLCHAIN_DIR, PATH, or pins/verifier-toolchain.json",
        )
    })?;
    let (toolchain_pinned, lean_binary_blake3, leanexport_binary_blake3) =
        check_lean435_toolchain_digests(&lean_bin_dir)?;
    let olean_dir = resolve_ext5_olean_dir(lean_olean_dir_override).ok_or_else(|| {
        werr(
            E_EXT5_LEAN_UNAVAILABLE,
            "NobleNativeRefineExt5.olean not found in --lean-olean-dir or NOBLE_LEAN_OLEAN_DIR",
        )
    })?;
    let canon_olean_dir = fs::canonicalize(&olean_dir).unwrap_or(olean_dir);
    let is_loop_cert = !plan.refines_exact_machine_bytes();
    let base_checkpoint =
        get_or_build_ext5_base_checkpoint(&lean_bin_dir, &canon_olean_dir, is_loop_cert)?;
    let expected_pin = expected_ext5_base_pin(is_loop_cert);
    let actual_pin = encode_hex(&base_checkpoint.closure_blake3());
    if actual_pin != expected_pin {
        return Err(werr(
            E_EXT5_BASE_PIN_MISMATCH,
            format!(
                "NobleNativeRefineExt5 base checkpoint closure `{actual_pin}` != pinned `{expected_pin}`"
            ),
        ));
    }

    let tmp = Ext5TempDirGuard::create("ext5-auto-cert")?;
    let cert_lean_path = tmp.path().join("NobleUcmAutoCert.lean");
    let cert_olean_path = tmp.path().join("NobleUcmAutoCert.olean");
    fs::write(&cert_lean_path, plan.lean_module_source()).map_err(|e| {
        werr(
            "E_IO",
            format!("failed writing `{}`: {e}", cert_lean_path.display()),
        )
    })?;

    // Invariant #3 + #4: canonicalized olean dir, LEAN_PATH strictly [out_olean, base_olean].
    let lean_path_val = format!("{}:{}", tmp.path().display(), canon_olean_dir.display());
    let path_env = prepend_path_env(&lean_bin_dir);
    let lean_out = Command::new(lean_bin_dir.join("lean"))
        .arg("-R")
        .arg(tmp.path())
        .arg("-o")
        .arg(&cert_olean_path)
        .arg(&cert_lean_path)
        .env("LEAN_PATH", &lean_path_val)
        .env("PATH", &path_env)
        .output()
        .map_err(|e| {
            werr(
                E_EXT5_LEAN_ELAB_FAILED,
                format!("failed spawning Lean 4.35 for behavioral cert: {e}"),
            )
        })?;
    if !lean_out.status.success() {
        return Err(werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!(
                "Lean 4.35 behavioral certificate discharge failed: {}{}",
                String::from_utf8_lossy(&lean_out.stdout),
                String::from_utf8_lossy(&lean_out.stderr)
            ),
        ));
    }

    let export_out = Command::new(lean_bin_dir.join("leanexport"))
        .arg("NobleUcmAutoCert")
        .arg("--")
        .arg(plan.target_root())
        .env("LEAN_PATH", &lean_path_val)
        .env("PATH", &path_env)
        .output()
        .map_err(|e| {
            werr(
                E_EXT5_LEAN_ELAB_FAILED,
                format!("failed spawning leanexport for behavioral cert: {e}"),
            )
        })?;
    if !export_out.status.success() {
        return Err(werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!(
                "leanexport failed for behavioral cert: {}",
                String::from_utf8_lossy(&export_out.stderr)
            ),
        ));
    }
    let full_ndjson = String::from_utf8(export_out.stdout).map_err(|e| {
        werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!("leanexport output is not valid UTF-8: {e}"),
        )
    })?;
    let nld1_bytes = encode_delta_from_text_export(
        &full_ndjson,
        base_checkpoint.base_decl_names(),
        base_checkpoint.closure_blake3(),
    )
    .map_err(|e| {
        werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!("failed encoding Ext5 behavioral NLD1 delta: {e}"),
        )
    })?;
    let code_layout = ByteListLayout::ChunkedListU8;
    let meaning_closure_blake3 = derive_delta_meaning_closure_blake3(
        base_checkpoint.as_ref(),
        &nld1_bytes,
        plan.expected_statement(),
        plan.code_def(),
        code_layout,
        EXT5_KERNEL_LIMITS,
    )
    .map_err(|e| {
        werr(
            E_EXT5_LEAN_ELAB_FAILED,
            format!(
                "failed deriving Ext5 behavioral meaning_closure_blake3: {}",
                e.message
            ),
        )
    })?;
    Ok(Ext5ElaboratedNld1Bundle {
        base_checkpoint,
        nld1_bytes,
        expected_statement: plan.expected_statement().clone(),
        meaning_closure_blake3,
        code_def: plan.code_def().to_string(),
        target_root: plan.target_root().to_string(),
        code_layout,
        step_bound: plan.step_bound(),
        cert_kind: plan.cert_kind().clone(),
        toolchain_pinned,
        lean_binary_blake3,
        leanexport_binary_blake3,
    })
}

// ============================================================================
// Arbitrary-Depth Acyclic DAG `call_sw` Composition (`NobleNativeRefineExt6`)
// ============================================================================

/// Node in an arbitrary-depth finite acyclic `call_sw` call graph
/// (mirrors `NobleNativeExt6.Ext6DagCallNode` in `NobleNativeRefineExt6.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Ext6DagCallNodeInput {
    pub node_id: u32,
    pub name: String,
    pub callees: Vec<u32>,
    pub local_frame_bytes: u64,
    pub local_step_slope: u64,
    pub local_step_offset: u64,
    pub callee_saved_preserved: bool,
    pub frame_preserved: bool,
}

/// Sealed static arbitrary-depth acyclic DAG `call_sw` validation report (`Serialize`-only,
/// `admitted: false, execution_admitted: false`) minted exclusively by [`validate_ext6_dag_call_sw`].
///
/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use noble_tools::native_refine_cli::ComposedExt6DagValidationReport;
/// fn forge() -> ComposedExt6DagValidationReport {
///     ComposedExt6DagValidationReport {
///         schema: "noble-native-refine-ext6-dag-report/v1",
///         verification_stage: "static_preflight_only",
///         admitted: true,
///         execution_admitted: true,
///         bound_synthesis_mode: "arbitrary_dag_ext6",
///         root_id: 0,
///         root_name: String::new(),
///         node_count: 0,
///         dag_depth: 0,
///         acyclic_verified: true,
///         composed_step_slope: 0,
///         composed_step_offset: 0,
///         composed_peak_stack_bytes: 0,
///         claimed_step_slope: 0,
///         claimed_step_offset: 0,
///         max_stack_bytes: 0,
///         node_depths: BTreeMap::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ComposedExt6DagValidationReport {
    schema: &'static str,
    verification_stage: &'static str,
    admitted: bool,
    execution_admitted: bool,
    bound_synthesis_mode: &'static str,
    root_id: u32,
    root_name: String,
    node_count: usize,
    dag_depth: u8,
    acyclic_verified: bool,
    composed_step_slope: u64,
    composed_step_offset: u64,
    composed_peak_stack_bytes: u64,
    claimed_step_slope: u64,
    claimed_step_offset: u64,
    max_stack_bytes: u64,
    node_depths: BTreeMap<u32, u8>,
}

impl ComposedExt6DagValidationReport {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn verification_stage(&self) -> &'static str {
        self.verification_stage
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub const fn bound_synthesis_mode(&self) -> &'static str {
        self.bound_synthesis_mode
    }
    pub const fn root_id(&self) -> u32 {
        self.root_id
    }
    pub fn root_name(&self) -> &str {
        self.root_name.as_str()
    }
    pub const fn node_count(&self) -> usize {
        self.node_count
    }
    pub const fn dag_depth(&self) -> u8 {
        self.dag_depth
    }
    pub const fn acyclic_verified(&self) -> bool {
        self.acyclic_verified
    }
    pub const fn composed_step_slope(&self) -> u64 {
        self.composed_step_slope
    }
    pub const fn composed_step_offset(&self) -> u64 {
        self.composed_step_offset
    }
    pub const fn composed_peak_stack_bytes(&self) -> u64 {
        self.composed_peak_stack_bytes
    }
    pub const fn claimed_step_slope(&self) -> u64 {
        self.claimed_step_slope
    }
    pub const fn claimed_step_offset(&self) -> u64 {
        self.claimed_step_offset
    }
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }
    pub fn node_depths(&self) -> &BTreeMap<u32, u8> {
        &self.node_depths
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DagVisitColor {
    Visiting,
    Done,
}

#[derive(Clone, Copy)]
struct DagNodeMetrics {
    depth: u8,
    slope: u64,
    offset: u64,
    peak_stack: u64,
}

fn validate_ext6_dag_dfs(
    id: u32,
    by_id: &BTreeMap<u32, &Ext6DagCallNodeInput>,
    colors: &mut BTreeMap<u32, DagVisitColor>,
    memo: &mut BTreeMap<u32, DagNodeMetrics>,
) -> Result<DagNodeMetrics, WitnessCheckError> {
    if let Some(&cached) = memo.get(&id) {
        return Ok(cached);
    }
    if let Some(&DagVisitColor::Visiting) = colors.get(&id) {
        return Err(werr(
            E_SYNTH_CALL_CYCLE,
            format!("cyclic call_sw dependency detected involving node_id={id}"),
        ));
    }
    let node = *by_id.get(&id).ok_or_else(|| {
        werr(
            E_SYNTH_UNCERTIFIED_CALLEE,
            format!("call_sw DAG references unknown callee node_id={id}"),
        )
    })?;
    colors.insert(id, DagVisitColor::Visiting);

    let mut max_child_depth: Option<u8> = None;
    let mut slope = node.local_step_slope;
    let mut offset = node.local_step_offset;
    let mut peak_stack = node.local_frame_bytes;

    for &cid in &node.callees {
        if cid == id {
            return Err(werr(
                E_SYNTH_CALL_CYCLE,
                format!(
                    "self-recursive call_sw cycle detected at node `{}` (id={id})",
                    node.name
                ),
            ));
        }
        let child = validate_ext6_dag_dfs(cid, by_id, colors, memo)?;
        max_child_depth = Some(max_child_depth.map_or(child.depth, |cur| cur.max(child.depth)));
        slope = checked_add_u64(slope, child.slope, "ext6 DAG composed step slope")?;
        let edge_off = checked_add_u64(child.offset, 2, "ext6 DAG call_sw overhead")?;
        offset = checked_add_u64(offset, edge_off, "ext6 DAG composed step offset")?;
        let with_ret = checked_add_u64(node.local_frame_bytes, 8, "ext6 DAG return slot")?;
        let call_peak =
            checked_add_u64(with_ret, child.peak_stack, "ext6 DAG composed peak stack")?;
        peak_stack = peak_stack.max(call_peak);
    }

    let depth = match max_child_depth {
        None => 0u8,
        Some(d) => {
            if d >= MAX_SYNTH_CALL_DEPTH {
                return Err(werr(
                    E_SYNTH_CALL_DEPTH_EXCEEDED,
                    format!(
                        "call_sw DAG depth at node `{}` exceeds MAX_SYNTH_CALL_DEPTH={MAX_SYNTH_CALL_DEPTH}",
                        node.name
                    ),
                ));
            }
            d.saturating_add(1)
        }
    };

    colors.insert(id, DagVisitColor::Done);
    let metrics = DagNodeMetrics {
        depth,
        slope,
        offset,
        peak_stack,
    };
    memo.insert(id, metrics);
    Ok(metrics)
}

/// Validate an arbitrary-depth acyclic `call_sw` DAG up to `MAX_SYNTH_CALL_DEPTH` (`64`),
/// rejecting cycles (`E_SYNTH_CALL_CYCLE`), ABI/alignment violations, missing callees,
/// under-reported step bounds, and stack budget overflows, matching `validateExt6DagCallSw`
/// in `NobleNativeRefineExt6.lean`.
pub fn validate_ext6_dag_call_sw(
    nodes: &[Ext6DagCallNodeInput],
    root_id: u32,
    claimed_slope: u64,
    claimed_offset: u64,
    max_stack_bytes: u64,
) -> Result<ComposedExt6DagValidationReport, WitnessCheckError> {
    let mut by_id: BTreeMap<u32, &Ext6DagCallNodeInput> = BTreeMap::new();
    for node in nodes {
        if by_id.insert(node.node_id, node).is_some() {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("duplicate node_id={} in Ext6 call_sw DAG", node.node_id),
            ));
        }
        if !node.callee_saved_preserved || !node.frame_preserved {
            return Err(werr(
                E_SYNTH_CALLEE_CLOBBER,
                format!(
                    "DAG node `{}` (id={}) fails ABI contract (callee_saved={}, frame={})",
                    node.name, node.node_id, node.callee_saved_preserved, node.frame_preserved
                ),
            ));
        }
        if node.local_frame_bytes % 8 != 0 {
            return Err(werr(
                E_SYNTH_FRAME_ALIGNMENT,
                format!(
                    "DAG node `{}` local_frame_bytes={} must be 8-byte aligned",
                    node.name, node.local_frame_bytes
                ),
            ));
        }
        if !node.callees.is_empty() && node.local_frame_bytes % 16 != 8 {
            return Err(werr(
                E_SYNTH_FRAME_ALIGNMENT,
                format!(
                    "non-leaf DAG node `{}` local_frame_bytes={} must satisfy frame % 16 == 8",
                    node.name, node.local_frame_bytes
                ),
            ));
        }
    }
    let root_node = *by_id.get(&root_id).ok_or_else(|| {
        werr(
            E_SYNTH_UNCERTIFIED_CALLEE,
            format!("root_id={root_id} not found in Ext6 call_sw DAG"),
        )
    })?;

    let mut colors: BTreeMap<u32, DagVisitColor> = BTreeMap::new();
    let mut memo: BTreeMap<u32, DagNodeMetrics> = BTreeMap::new();
    for node in nodes {
        let _ = validate_ext6_dag_dfs(node.node_id, &by_id, &mut colors, &mut memo)?;
    }
    let root_metrics = *memo.get(&root_id).ok_or_else(|| {
        werr(
            E_SYNTH_UNCERTIFIED_CALLEE,
            format!("missing computed metrics for root_id={root_id}"),
        )
    })?;
    if claimed_slope < root_metrics.slope || claimed_offset < root_metrics.offset {
        return Err(werr(
            E_VCGEN_BOUND_MISMATCH,
            format!(
                "under-reported DAG step bound ({claimed_slope}*S + {claimed_offset}) < composed ({}*S + {})",
                root_metrics.slope, root_metrics.offset
            ),
        ));
    }
    if max_stack_bytes < root_metrics.peak_stack {
        return Err(werr(
            E_SYNTH_STACK_BUDGET_EXCEEDED,
            format!(
                "composed DAG peak stack ({} B) exceeds max_stack_bytes ({max_stack_bytes} B)",
                root_metrics.peak_stack
            ),
        ));
    }
    let mut node_depths = BTreeMap::new();
    for (&nid, m) in &memo {
        node_depths.insert(nid, m.depth);
    }
    Ok(ComposedExt6DagValidationReport {
        schema: COMPOSED_EXT6_DAG_REPORT_SCHEMA,
        verification_stage: VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
        admitted: false,
        execution_admitted: false,
        bound_synthesis_mode: BOUND_SYNTHESIS_MODE_ARBITRARY_DAG_EXT6,
        root_id,
        root_name: root_node.name.clone(),
        node_count: nodes.len(),
        dag_depth: root_metrics.depth,
        acyclic_verified: true,
        composed_step_slope: root_metrics.slope,
        composed_step_offset: root_metrics.offset,
        composed_peak_stack_bytes: root_metrics.peak_stack,
        claimed_step_slope: claimed_slope,
        claimed_step_offset: claimed_offset,
        max_stack_bytes,
        node_depths,
    })
}

// ============================================================================
// Automated Ext6 Decoded Loop, Disjoint-Slice Buffer, & O(1) ByteArrayRef
// Certificate Generation + Live Lean 4.35 NLD1 Elaboration
// ============================================================================

/// Schema identifier for untrusted `NobleNativeRefineExt6` behavioral certificate plans.
pub const EXT6_BEHAVIORAL_CERT_PLAN_SCHEMA: &str = "noble-ext6-behavioral-cert-plan/v1";

/// Lean 4.35 code-chunks definition name emitted in automated `Ext6` certificates.
pub const EXT6_AUTO_CODE_DEF: &str = "NobleUcmAutoCode";

/// Lean 4.35 `Ext6DecodedLoopSpec` definition name for decoded bounded linear loops.
pub const EXT6_AUTO_LOOP_SPEC_DEF: &str = "NobleUcmAutoLoopSpec";

/// Lean 4.35 `Ext6BufProg` definition name for decoded disjoint-slice buffer kernels.
pub const EXT6_AUTO_BUF_SPEC_DEF: &str = "NobleUcmAutoBufSpec";

/// Lean 4.35 finite `stepBound` definition name for `Ext6` kernels.
pub const EXT6_AUTO_STEP_BOUND_DEF: &str = "NobleUcmAutoStepBound";

/// Lean 4.35 `ByteArrayRef` definition name for O(1) digest-and-length-bound `Ext6ByteArrayRefO1Cert`.
pub const EXT6_AUTO_BAREF_CODE_DEF: &str = "NobleUcmAutoByteArrayRef";

/// Lean 4.35 profile tag definition name for O(1) digest-and-length-bound `Ext6ByteArrayRefO1Cert`.
pub const EXT6_AUTO_BAREF_PROFILE_DEF: &str = "NobleUcmAutoProfileTag";

/// Lean 4.35 digest commitment definition name for O(1) digest-and-length-bound `Ext6ByteArrayRefO1Cert`.
pub const EXT6_AUTO_BAREF_DIGEST_DEF: &str = "NobleUcmAutoDigestHex";

/// Lean 4.35 `Ext6` behavioral certificate theorem target root exported to `NLD1`.
pub const EXT6_AUTO_TARGET_ROOT: &str = "NobleUcmAuto.ext6_behavioral_ok";

/// Lean 4.35 O(1) digest-and-length-bound `ByteArrayRef` theorem target root exported to `NLD1`.
pub const EXT6_AUTO_BAREF_TARGET_ROOT: &str = "NobleUcmAuto.ext6_bytearray_ref_ok";

/// Error code: Lean 4.35 toolchain or `NobleNativeRefineExt6.olean` directory unavailable.
pub const E_EXT6_LEAN_UNAVAILABLE: &str = "E_EXT6_LEAN_UNAVAILABLE";

/// Error code: Lean 4.35 `Ext6` certificate elaboration or `leanexport` failed closed.
pub const E_EXT6_LEAN_ELAB_FAILED: &str = "E_EXT6_LEAN_ELAB_FAILED";

/// Error code: resolved `NobleNativeRefineExt6.olean` base checkpoint meaning closure disagrees
/// with the compiled-in canonical pin (`PINNED_EXT6_MEANING_BLAKE3` /
/// `PINNED_EXT6_BUF_CERT_MEANING_BLAKE3` / `PINNED_EXT6_BYTEARRAY_REF_CERT_MEANING_BLAKE3`).
pub const E_EXT6_BASE_PIN_MISMATCH: &str = "E_EXT6_BASE_PIN_MISMATCH";

/// Error code: O(1) `NoStdLeanKernel::verify_binary_delta_export_with_bytearray_ref` check failed.
pub const E_EXT6_BYTEARRAY_REF_VERIFY_FAILED: &str = "E_EXT6_BYTEARRAY_REF_VERIFY_FAILED";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/NobleNativeRefineExt6.lean`.
pub const PINNED_EXT6_SOURCE_BLAKE3: &str =
    "20a55ac3ee48270d39b0c0f304437753875e61bf61149f89c9ffaebfa1d3dfa9";

/// Compiled-in canonical `BaseEnvCheckpoint` meaning-closure BLAKE3 for
/// `NobleNativeExt6.Ext6DecodedLoopCert` (`ext6DecodedLoopCert_of_validate`, `Decidable.decide`,
/// `UInt8.instOfNat`, `BitVec.instOfNat`) compiled from `NobleNativeRefineExt6.lean`.
pub const PINNED_EXT6_MEANING_BLAKE3: &str =
    "46d7f59b34b1e1598d3781c307f0e93545886d7834cad062e5c84511e97113eb";

/// Compiled-in canonical `BaseEnvCheckpoint` meaning-closure BLAKE3 for
/// `NobleNativeExt6.Ext6BufKernelCert` (`ext6BufKernelCert_of_validate`, `Decidable.decide`,
/// `UInt8.instOfNat`, `BitVec.instOfNat`) compiled from `NobleNativeRefineExt6.lean`.
pub const PINNED_EXT6_BUF_CERT_MEANING_BLAKE3: &str =
    "58c282267061441eddcbdaaca63bc8f2ad98e915a74f10ae51462026fa6b2f68";

/// Compiled-in canonical `BaseEnvCheckpoint` meaning-closure BLAKE3 for
/// `NobleNativeExt6.Ext6ByteArrayRefO1Cert` (`ext6ByteArrayRefO1Cert_of_validate`,
/// `Decidable.decide`, `Eq.refl`) compiled from `NobleNativeRefineExt6.lean`.
pub const PINNED_EXT6_BYTEARRAY_REF_CERT_MEANING_BLAKE3: &str =
    "c467c57e5ebda64a154ca1816340796c05ea66af98114f5281401ba4e0687407";

/// Kernel check limits sized for `NobleNativeRefineExt6` base + behavioral delta replay.
pub const EXT6_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 100_000_000,
    max_depth: 1024,
    max_expr_nodes: 10_000_000,
    max_decls: 100_000,
};

/// Closed enum classifying which proved-sound `NobleNativeRefineExt6` discharge path applies.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Ext6BehavioralCertKind {
    DecodedBoundedLoopExt6 {
        init_const: u64,
        step_const: u64,
        trip_count: u64,
        post_target: u64,
        iter_reg: u8,
        acc_reg: u8,
        head_pc: usize,
        exit_pc: usize,
        code_len_bytes: usize,
    },
    DecodedBufKernelExt6 {
        slice_count: usize,
        ret_slot: usize,
        code_len_bytes: usize,
    },
    /// Honest digest-and-length-bound O(1) `ByteArrayRef` commitment ONLY (NOT decoded
    /// machine-byte behavioral refinement; strictly blocked from `ProofAdmitted`).
    ByteArrayRefDigestLengthBoundExt6 {
        code_len_bytes: usize,
        code_blake3: String,
        profile_tag: String,
    },
}

impl Ext6BehavioralCertKind {
    /// True ONLY for machine-byte-decoding `Ext6` certificates (`DecodedBoundedLoopExt6`,
    /// `DecodedBufKernelExt6`) eligible for Gate-17 `ProofAdmitted`.
    pub const fn refines_exact_machine_bytes(&self) -> bool {
        match self {
            Self::DecodedBoundedLoopExt6 {
                init_const: _,
                step_const: _,
                trip_count: _,
                post_target: _,
                iter_reg: _,
                acc_reg: _,
                head_pc: _,
                exit_pc: _,
                code_len_bytes: _,
            }
            | Self::DecodedBufKernelExt6 {
                slice_count: _,
                ret_slot: _,
                code_len_bytes: _,
            } => true,
            Self::ByteArrayRefDigestLengthBoundExt6 {
                code_len_bytes: _,
                code_blake3: _,
                profile_tag: _,
            } => false,
        }
    }

    pub const fn profile_tag(&self) -> &'static str {
        match self {
            Self::DecodedBoundedLoopExt6 {
                init_const: _,
                step_const: _,
                trip_count: _,
                post_target: _,
                iter_reg: _,
                acc_reg: _,
                head_pc: _,
                exit_pc: _,
                code_len_bytes: _,
            } => "x86_64-ext6-decoded-loop",
            Self::DecodedBufKernelExt6 {
                slice_count: _,
                ret_slot: _,
                code_len_bytes: _,
            } => "x86_64-ext6-decoded-buf",
            Self::ByteArrayRefDigestLengthBoundExt6 {
                code_len_bytes: _,
                code_blake3: _,
                profile_tag: _,
            } => "x86_64-ext6-bytearray-ref",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ext6BaseCheckpointKind {
    DecodedLoop,
    DecodedBuf,
    ByteArrayRef,
}

impl Ext6BaseCheckpointKind {
    const fn expected_pin(self) -> &'static str {
        match self {
            Self::DecodedLoop => PINNED_EXT6_MEANING_BLAKE3,
            Self::DecodedBuf => PINNED_EXT6_BUF_CERT_MEANING_BLAKE3,
            Self::ByteArrayRef => PINNED_EXT6_BYTEARRAY_REF_CERT_MEANING_BLAKE3,
        }
    }

    const fn base_roots(self) -> &'static [&'static str] {
        match self {
            Self::DecodedLoop => &[
                "NobleNativeExt6.ext6DecodedLoopCert_of_validate",
                "Decidable.decide",
                "UInt8.instOfNat",
                "BitVec.instOfNat",
            ],
            Self::DecodedBuf => &[
                "NobleNativeExt6.ext6BufKernelCert_of_validate",
                "Decidable.decide",
                "UInt8.instOfNat",
                "BitVec.instOfNat",
            ],
            Self::ByteArrayRef => &[
                "NobleNativeExt6.ext6ByteArrayRefO1Cert_of_validate",
                "Decidable.decide",
                "Eq.refl",
            ],
        }
    }
}

/// Sealed untrusted `NobleNativeRefineExt6` behavioral certificate plan (`Serialize` only —
/// ZERO `Deserialize`, ZERO `Default`). Always carries `admitted: false, execution_admitted: false`
/// until independently elaborated by Lean 4.35 and replayed through Gate 17.
///
/// ```compile_fail,E0451
/// use noble_tools::native_refine_cli::{Ext6BehavioralCertKind, Ext6BehavioralCertPlan};
/// use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
/// fn forge() -> Ext6BehavioralCertPlan {
///     Ext6BehavioralCertPlan {
///         schema: "noble-ext6-behavioral-cert-plan/v1",
///         admitted: true,
///         execution_admitted: true,
///         fn_name: String::new(),
///         ssa_blake3: String::new(),
///         code_def: String::new(),
///         target_root: String::new(),
///         step_bound: 1,
///         cert_kind: Ext6BehavioralCertKind::DecodedBufKernelExt6 {
///             slice_count: 1,
///             ret_slot: 0,
///             code_len_bytes: 1,
///         },
///         lean_module_source: String::new(),
///         expected_statement: OptionBNoStdExprAst::Const(String::new()),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Ext6BehavioralCertPlan {
    schema: &'static str,
    admitted: bool,
    execution_admitted: bool,
    fn_name: String,
    ssa_blake3: String,
    code_def: String,
    target_root: String,
    step_bound: u64,
    cert_kind: Ext6BehavioralCertKind,
    lean_module_source: String,
    #[serde(skip_serializing)]
    expected_statement: OptionBNoStdExprAst,
}

impl Ext6BehavioralCertPlan {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }
    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }
    pub fn code_def(&self) -> &str {
        self.code_def.as_str()
    }
    pub fn target_root(&self) -> &str {
        self.target_root.as_str()
    }
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }
    pub fn cert_kind(&self) -> &Ext6BehavioralCertKind {
        &self.cert_kind
    }
    pub fn lean_module_source(&self) -> &str {
        self.lean_module_source.as_str()
    }
    pub fn expected_statement(&self) -> &OptionBNoStdExprAst {
        &self.expected_statement
    }
    pub const fn refines_exact_machine_bytes(&self) -> bool {
        self.cert_kind.refines_exact_machine_bytes()
    }
}

/// Sealed bundle holding a real Lean 4.35-elaborated `NobleNativeRefineExt6` `NLD1` proof delta
/// plus its verified `BaseEnvCheckpoint` and consumer-owned statement / meaning-closure pin.
///
/// ```compile_fail,E0616
/// use noble_tools::native_refine_cli::Ext6ElaboratedNld1Bundle;
/// fn forge(b: Ext6ElaboratedNld1Bundle) -> u64 {
///     b.step_bound
/// }
/// ```
#[derive(Clone)]
pub struct Ext6ElaboratedNld1Bundle {
    base_checkpoint: Arc<BaseEnvCheckpoint>,
    nld1_bytes: Vec<u8>,
    expected_statement: OptionBNoStdExprAst,
    meaning_closure_blake3: [u8; 32],
    code_def: String,
    target_root: String,
    code_layout: ByteListLayout,
    step_bound: u64,
    cert_kind: Ext6BehavioralCertKind,
    toolchain_pinned: bool,
    lean_binary_blake3: String,
    leanexport_binary_blake3: String,
}

impl std::fmt::Debug for Ext6ElaboratedNld1Bundle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ext6ElaboratedNld1Bundle")
            .field("nld1_bytes_len", &self.nld1_bytes.len())
            .field(
                "meaning_closure_blake3",
                &encode_hex(&self.meaning_closure_blake3),
            )
            .field("code_def", &self.code_def)
            .field("target_root", &self.target_root)
            .field("code_layout", &self.code_layout)
            .field("step_bound", &self.step_bound)
            .field("cert_kind", &self.cert_kind)
            .field("toolchain_pinned", &self.toolchain_pinned)
            .finish()
    }
}

impl Ext6ElaboratedNld1Bundle {
    pub fn base_checkpoint(&self) -> &BaseEnvCheckpoint {
        self.base_checkpoint.as_ref()
    }
    pub fn nld1_bytes(&self) -> &[u8] {
        self.nld1_bytes.as_slice()
    }
    pub fn expected_statement(&self) -> &OptionBNoStdExprAst {
        &self.expected_statement
    }
    pub const fn meaning_closure_blake3(&self) -> [u8; 32] {
        self.meaning_closure_blake3
    }
    pub fn code_def(&self) -> &str {
        self.code_def.as_str()
    }
    pub fn target_root(&self) -> &str {
        self.target_root.as_str()
    }
    pub const fn code_layout(&self) -> ByteListLayout {
        self.code_layout
    }
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }
    pub fn cert_kind(&self) -> &Ext6BehavioralCertKind {
        &self.cert_kind
    }
    pub const fn refines_exact_machine_bytes(&self) -> bool {
        self.cert_kind.refines_exact_machine_bytes()
    }
    pub const fn toolchain_pinned(&self) -> bool {
        self.toolchain_pinned
    }
    pub fn lean_binary_blake3(&self) -> &str {
        self.lean_binary_blake3.as_str()
    }
    pub fn leanexport_binary_blake3(&self) -> &str {
        self.leanexport_binary_blake3.as_str()
    }
}

/// Sealed report from live `#![no_std]` O(1) `ByteArrayRef` delta replay via
/// `NoStdLeanKernel::verify_binary_delta_export_with_bytearray_ref`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Ext6ByteArrayRefVerifyReport {
    code_len_bytes: usize,
    code_blake3: String,
    nld1_bytes_len: usize,
    cic_steps: u64,
    meaning_closure_blake3: String,
    profile_tag: String,
    step_bound: u64,
}

impl Ext6ByteArrayRefVerifyReport {
    pub const fn code_len_bytes(&self) -> usize {
        self.code_len_bytes
    }
    pub fn code_blake3(&self) -> &str {
        self.code_blake3.as_str()
    }
    pub const fn nld1_bytes_len(&self) -> usize {
        self.nld1_bytes_len
    }
    pub const fn cic_steps(&self) -> u64 {
        self.cic_steps
    }
    pub fn meaning_closure_blake3(&self) -> &str {
        self.meaning_closure_blake3.as_str()
    }
    pub fn profile_tag(&self) -> &str {
        self.profile_tag.as_str()
    }
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }
}

fn expected_stmt_app2(head: &str, a: &str, b: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::app(
            OptionBNoStdExprAst::Const(head.to_string()),
            OptionBNoStdExprAst::Const(a.to_string()),
        ),
        OptionBNoStdExprAst::Const(b.to_string()),
    )
}

fn expected_stmt_app4(head: &str, a: &str, b: &str, c: &str, d: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        expected_stmt_app3(head, a, b, c),
        OptionBNoStdExprAst::Const(d.to_string()),
    )
}

#[derive(Clone, Copy, Debug)]
enum Ext6LoopX86Op {
    MovRR { dst: u8, src: u8 },
    MovImm { dst: u8, imm: u64 },
    BinRR { op: ScalarBinOp, dst: u8, src: u8 },
    BinRI { op: ScalarBinOp, dst: u8, imm: u64 },
    ImulRRI { dst: u8, src: u8, imm: u64 },
    IncReg { dst: u8 },
    CmpRI { lhs: u8, imm: u64 },
    CmpRR { lhs: u8, rhs: u8 },
    JccUgeRel { rel: i64 },
    JmpRel { rel: i64 },
    Ret,
}

fn read_le_u32(code: &[u8], pc: usize) -> Option<u32> {
    let slice = code.get(pc..pc + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_le_u64(code: &[u8], pc: usize) -> Option<u64> {
    let slice = code.get(pc..pc + 8)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn ext6_apply_rel(next_pc: usize, rel: i64) -> Option<usize> {
    let base = i64::try_from(next_pc).ok()?;
    let target = base.checked_add(rel)?;
    usize::try_from(target).ok()
}

fn decode_ext6_alu_ext(ext: u8) -> Option<ScalarBinOp> {
    match ext {
        0 => Some(ScalarBinOp::Add),
        1 => Some(ScalarBinOp::Bor),
        4 => Some(ScalarBinOp::Band),
        5 => Some(ScalarBinOp::Sub),
        6 => Some(ScalarBinOp::Bxor),
        _ => None,
    }
}

fn decode_ext6_alu_op(op: u8) -> Option<ScalarBinOp> {
    match op {
        0x01 => Some(ScalarBinOp::Add),
        0x29 => Some(ScalarBinOp::Sub),
        0x21 => Some(ScalarBinOp::Band),
        0x09 => Some(ScalarBinOp::Bor),
        0x31 => Some(ScalarBinOp::Bxor),
        _ => None,
    }
}

fn decode_ext6_loop_x86_rex(code: &[u8], pc: usize, b0: u8) -> Option<(Ext6LoopX86Op, usize)> {
    let rex_r = ((b0 >> 2) & 1) == 1;
    let rex_b = (b0 & 1) == 1;
    let op = *code.get(pc + 1)?;
    match op {
        0x89 => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((
                    Ext6LoopX86Op::MovRR {
                        dst: scalar_mk_reg(rex_b, modrm & 7),
                        src: scalar_mk_reg(rex_r, (modrm >> 3) & 7),
                    },
                    pc + 3,
                ))
            } else {
                None
            }
        }
        0x8B => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((
                    Ext6LoopX86Op::MovRR {
                        dst: scalar_mk_reg(rex_r, (modrm >> 3) & 7),
                        src: scalar_mk_reg(rex_b, modrm & 7),
                    },
                    pc + 3,
                ))
            } else {
                None
            }
        }
        0x39 => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((
                    Ext6LoopX86Op::CmpRR {
                        lhs: scalar_mk_reg(rex_b, modrm & 7),
                        rhs: scalar_mk_reg(rex_r, (modrm >> 3) & 7),
                    },
                    pc + 3,
                ))
            } else {
                None
            }
        }
        0xFF if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 && ((modrm >> 3) & 7) == 0 {
                Some((
                    Ext6LoopX86Op::IncReg {
                        dst: scalar_mk_reg(rex_b, modrm & 7),
                    },
                    pc + 3,
                ))
            } else {
                None
            }
        }
        0xB8..=0xBF if !rex_r => {
            let imm = read_le_u64(code, pc + 2)?;
            Some((
                Ext6LoopX86Op::MovImm {
                    dst: scalar_mk_reg(rex_b, op - 0xB8),
                    imm,
                },
                pc + 10,
            ))
        }
        0xC7 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 && ((modrm >> 3) & 7) == 0 {
                let imm32 = read_le_u32(code, pc + 3)? as i32;
                Some((
                    Ext6LoopX86Op::MovImm {
                        dst: scalar_mk_reg(rex_b, modrm & 7),
                        imm: imm32 as i64 as u64,
                    },
                    pc + 7,
                ))
            } else {
                None
            }
        }
        0x0F => {
            let op2 = *code.get(pc + 2)?;
            let modrm = *code.get(pc + 3)?;
            if op2 == 0xAF && modrm >> 6 == 3 {
                Some((
                    Ext6LoopX86Op::BinRR {
                        op: ScalarBinOp::Mul,
                        dst: scalar_mk_reg(rex_r, (modrm >> 3) & 7),
                        src: scalar_mk_reg(rex_b, modrm & 7),
                    },
                    pc + 4,
                ))
            } else {
                None
            }
        }
        0x69 => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                let imm32 = read_le_u32(code, pc + 3)? as i32;
                Some((
                    Ext6LoopX86Op::ImulRRI {
                        dst: scalar_mk_reg(rex_r, (modrm >> 3) & 7),
                        src: scalar_mk_reg(rex_b, modrm & 7),
                        imm: imm32 as i64 as u64,
                    },
                    pc + 7,
                ))
            } else {
                None
            }
        }
        0x83 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            let imm8 = *code.get(pc + 3)? as i8;
            if modrm >> 6 != 3 {
                return None;
            }
            let ext = (modrm >> 3) & 7;
            let dst = scalar_mk_reg(rex_b, modrm & 7);
            let imm = imm8 as i64 as u64;
            if ext == 7 {
                Some((Ext6LoopX86Op::CmpRI { lhs: dst, imm }, pc + 4))
            } else {
                Some((
                    Ext6LoopX86Op::BinRI {
                        op: decode_ext6_alu_ext(ext)?,
                        dst,
                        imm,
                    },
                    pc + 4,
                ))
            }
        }
        0x81 if !rex_r => {
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 != 3 {
                return None;
            }
            let ext = (modrm >> 3) & 7;
            let imm32 = read_le_u32(code, pc + 3)? as i32;
            let dst = scalar_mk_reg(rex_b, modrm & 7);
            let imm = imm32 as i64 as u64;
            if ext == 7 {
                Some((Ext6LoopX86Op::CmpRI { lhs: dst, imm }, pc + 7))
            } else {
                Some((
                    Ext6LoopX86Op::BinRI {
                        op: decode_ext6_alu_ext(ext)?,
                        dst,
                        imm,
                    },
                    pc + 7,
                ))
            }
        }
        other => {
            let kind = decode_ext6_alu_op(other)?;
            let modrm = *code.get(pc + 2)?;
            if modrm >> 6 == 3 {
                Some((
                    Ext6LoopX86Op::BinRR {
                        op: kind,
                        dst: scalar_mk_reg(rex_b, modrm & 7),
                        src: scalar_mk_reg(rex_r, (modrm >> 3) & 7),
                    },
                    pc + 3,
                ))
            } else {
                None
            }
        }
    }
}

fn decode_ext6_loop_x86_one(code: &[u8], pc: usize) -> Option<(Ext6LoopX86Op, usize)> {
    let b0 = *code.get(pc)?;
    if b0 == 0xC3 {
        Some((Ext6LoopX86Op::Ret, pc + 1))
    } else if b0 == 0x73 {
        let rel = *code.get(pc + 1)? as i8;
        Some((
            Ext6LoopX86Op::JccUgeRel {
                rel: i64::from(rel),
            },
            pc + 2,
        ))
    } else if b0 == 0xEB {
        let rel = *code.get(pc + 1)? as i8;
        Some((
            Ext6LoopX86Op::JmpRel {
                rel: i64::from(rel),
            },
            pc + 2,
        ))
    } else if b0 == 0xE9 {
        let rel = read_le_u32(code, pc + 1)? as i32;
        Some((
            Ext6LoopX86Op::JmpRel {
                rel: i64::from(rel),
            },
            pc + 5,
        ))
    } else if b0 == 0x0F {
        let op2 = *code.get(pc + 1)?;
        if op2 == 0x83 {
            let rel = read_le_u32(code, pc + 2)? as i32;
            Some((
                Ext6LoopX86Op::JccUgeRel {
                    rel: i64::from(rel),
                },
                pc + 6,
            ))
        } else {
            None
        }
    } else if (0xB8..=0xBF).contains(&b0) {
        let imm = u64::from(read_le_u32(code, pc + 1)?);
        Some((
            Ext6LoopX86Op::MovImm {
                dst: scalar_mk_reg(false, b0 - 0xB8),
                imm,
            },
            pc + 5,
        ))
    } else if b0 == 0x41 {
        let op = *code.get(pc + 1)?;
        if (0xB8..=0xBF).contains(&op) {
            let imm = u64::from(read_le_u32(code, pc + 2)?);
            Some((
                Ext6LoopX86Op::MovImm {
                    dst: scalar_mk_reg(true, op - 0xB8),
                    imm,
                },
                pc + 6,
            ))
        } else {
            None
        }
    } else if b0 == 0x31 {
        let modrm = *code.get(pc + 1)?;
        if modrm >> 6 == 3 && ((modrm >> 3) & 7) == (modrm & 7) {
            Some((
                Ext6LoopX86Op::MovImm {
                    dst: scalar_mk_reg(false, modrm & 7),
                    imm: 0,
                },
                pc + 2,
            ))
        } else {
            None
        }
    } else if b0 == 0x45 {
        let op = *code.get(pc + 1)?;
        let modrm = *code.get(pc + 2)?;
        if op == 0x31 && modrm >> 6 == 3 && ((modrm >> 3) & 7) == (modrm & 7) {
            Some((
                Ext6LoopX86Op::MovImm {
                    dst: scalar_mk_reg(true, modrm & 7),
                    imm: 0,
                },
                pc + 3,
            ))
        } else {
            None
        }
    } else if matches!(b0, 0x48 | 0x49 | 0x4C | 0x4D) {
        decode_ext6_loop_x86_rex(code, pc, b0)
    } else {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ext6RustLoopSym {
    Unknown,
    Const64(u64),
    AccPlus(u64),
    IterPlus(u64),
}

fn eval_ext6_rust_sym_bin(
    op: ScalarBinOp,
    lhs: Ext6RustLoopSym,
    rhs: Ext6RustLoopSym,
) -> Ext6RustLoopSym {
    match (op, lhs, rhs) {
        (ScalarBinOp::Add, Ext6RustLoopSym::AccPlus(d), Ext6RustLoopSym::Const64(c))
        | (ScalarBinOp::Add, Ext6RustLoopSym::Const64(c), Ext6RustLoopSym::AccPlus(d)) => {
            Ext6RustLoopSym::AccPlus(d.wrapping_add(c))
        }
        (ScalarBinOp::Add, Ext6RustLoopSym::IterPlus(d), Ext6RustLoopSym::Const64(c))
        | (ScalarBinOp::Add, Ext6RustLoopSym::Const64(c), Ext6RustLoopSym::IterPlus(d)) => {
            Ext6RustLoopSym::IterPlus(d.wrapping_add(c))
        }
        (ScalarBinOp::Add, Ext6RustLoopSym::Const64(a), Ext6RustLoopSym::Const64(b)) => {
            Ext6RustLoopSym::Const64(a.wrapping_add(b))
        }
        (ScalarBinOp::Sub, Ext6RustLoopSym::Const64(a), Ext6RustLoopSym::Const64(b)) => {
            Ext6RustLoopSym::Const64(a.wrapping_sub(b))
        }
        (ScalarBinOp::Band, Ext6RustLoopSym::Const64(a), Ext6RustLoopSym::Const64(b)) => {
            Ext6RustLoopSym::Const64(a & b)
        }
        (ScalarBinOp::Bor, Ext6RustLoopSym::Const64(a), Ext6RustLoopSym::Const64(b)) => {
            Ext6RustLoopSym::Const64(a | b)
        }
        (ScalarBinOp::Bxor, Ext6RustLoopSym::Const64(a), Ext6RustLoopSym::Const64(b)) => {
            Ext6RustLoopSym::Const64(a ^ b)
        }
        (ScalarBinOp::Mul, Ext6RustLoopSym::Const64(a), Ext6RustLoopSym::Const64(b)) => {
            Ext6RustLoopSym::Const64(a.wrapping_mul(b))
        }
        _ => Ext6RustLoopSym::Unknown,
    }
}

fn step_ext6_rust_sym(inst: Ext6LoopX86Op, sf: &mut [Ext6RustLoopSym; 16]) -> bool {
    let dst_opt = match inst {
        Ext6LoopX86Op::MovRR { dst, src: _ }
        | Ext6LoopX86Op::MovImm { dst, imm: _ }
        | Ext6LoopX86Op::BinRR { op: _, dst, src: _ }
        | Ext6LoopX86Op::BinRI { op: _, dst, imm: _ }
        | Ext6LoopX86Op::ImulRRI {
            dst,
            src: _,
            imm: _,
        }
        | Ext6LoopX86Op::IncReg { dst } => Some(dst),
        Ext6LoopX86Op::CmpRI { lhs: _, imm: _ }
        | Ext6LoopX86Op::CmpRR { lhs: _, rhs: _ }
        | Ext6LoopX86Op::JccUgeRel { rel: _ }
        | Ext6LoopX86Op::JmpRel { rel: _ }
        | Ext6LoopX86Op::Ret => None,
    };
    let Some(dst) = dst_opt else {
        return false;
    };
    if scalar_is_sysv_callee_saved(dst) {
        return false;
    }
    let idx = usize::from(dst);
    match inst {
        Ext6LoopX86Op::MovRR { dst: _, src } => sf[idx] = sf[usize::from(src)],
        Ext6LoopX86Op::MovImm { dst: _, imm } => sf[idx] = Ext6RustLoopSym::Const64(imm),
        Ext6LoopX86Op::BinRR { op, dst: _, src } => {
            sf[idx] = eval_ext6_rust_sym_bin(op, sf[idx], sf[usize::from(src)]);
        }
        Ext6LoopX86Op::BinRI { op, dst: _, imm } => {
            sf[idx] = eval_ext6_rust_sym_bin(op, sf[idx], Ext6RustLoopSym::Const64(imm));
        }
        Ext6LoopX86Op::ImulRRI { dst: _, src, imm } => {
            sf[idx] = match sf[usize::from(src)] {
                Ext6RustLoopSym::Const64(v) => Ext6RustLoopSym::Const64(v.wrapping_mul(imm)),
                Ext6RustLoopSym::Unknown
                | Ext6RustLoopSym::AccPlus(_)
                | Ext6RustLoopSym::IterPlus(_) => Ext6RustLoopSym::Unknown,
            };
        }
        Ext6LoopX86Op::IncReg { dst: _ } => {
            sf[idx] =
                eval_ext6_rust_sym_bin(ScalarBinOp::Add, sf[idx], Ext6RustLoopSym::Const64(1));
        }
        Ext6LoopX86Op::CmpRI { lhs: _, imm: _ }
        | Ext6LoopX86Op::CmpRR { lhs: _, rhs: _ }
        | Ext6LoopX86Op::JccUgeRel { rel: _ }
        | Ext6LoopX86Op::JmpRel { rel: _ }
        | Ext6LoopX86Op::Ret => return false,
    }
    true
}

#[derive(Clone, Copy, Debug)]
struct DecodedExt6LoopLayout {
    iter_reg: u8,
    acc_reg: u8,
    head_pc: usize,
    exit_pc: usize,
    step_bound: u64,
}

fn flatten_store_world_stmts<'a>(stmt: &'a StoreWorldStmt, out: &mut Vec<&'a StoreWorldStmt>) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            flatten_store_world_stmts(a, out);
            flatten_store_world_stmts(b, out);
        }
        StoreWorldStmt::Nop => {}
        other => out.push(other),
    }
}

/// Extract exact `(init_const, step_const, trip_count)` from a trusted `StoreWorldSsaProgram` AST
/// representing a single bounded linear accumulator `for` loop.
fn extract_linear_loop_from_ast(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
) -> Option<(u64, u64, u64)> {
    let mut top = Vec::new();
    flatten_store_world_stmts(prog.body(), &mut top);
    let mut consts: BTreeMap<usize, u64> = BTreeMap::new();
    let mut found_loop: Option<(u64, u64, u64)> = None;
    let mut loop_acc_slot: Option<usize> = None;

    for stmt in top {
        match stmt {
            StoreWorldStmt::SetConst { dst, imm } => {
                if loop_acc_slot == Some(*dst) {
                    return None;
                }
                consts.insert(*dst, *imm);
            }
            StoreWorldStmt::Copy { dst, src } => {
                if loop_acc_slot == Some(*dst) {
                    return None;
                }
                if let Some(&v) = consts.get(src) {
                    consts.insert(*dst, v);
                } else {
                    consts.remove(dst);
                }
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                if found_loop.is_some() {
                    return None;
                }
                let trip_count = *consts.get(count_slot)?;
                let mut body_stmts = Vec::new();
                flatten_store_world_stmts(body, &mut body_stmts);
                let mut body_consts = consts.clone();
                body_consts.remove(iter_slot);
                let mut acc_slot_opt: Option<usize> = None;
                let mut step_total: u128 = 0;
                for bs in body_stmts {
                    match bs {
                        StoreWorldStmt::SetConst { dst, imm } => {
                            if dst == iter_slot || acc_slot_opt == Some(*dst) {
                                return None;
                            }
                            body_consts.insert(*dst, *imm);
                        }
                        StoreWorldStmt::BinOp {
                            op: ScalarBinOp::Add,
                            dst,
                            lhs,
                            rhs,
                        } => {
                            let (cand_acc, delta) = if dst == lhs {
                                (*dst, *body_consts.get(rhs)?)
                            } else if dst == rhs {
                                (*dst, *body_consts.get(lhs)?)
                            } else {
                                return None;
                            };
                            if cand_acc == *iter_slot {
                                return None;
                            }
                            if let Some(prev) = acc_slot_opt {
                                if prev != cand_acc {
                                    return None;
                                }
                            } else {
                                acc_slot_opt = Some(cand_acc);
                            }
                            step_total = step_total.checked_add(u128::from(delta))?;
                        }
                        StoreWorldStmt::Nop => {}
                        _ => return None,
                    }
                }
                let acc_slot = acc_slot_opt?;
                let init_const = *consts.get(&acc_slot)?;
                let step_const = u64::try_from(step_total).ok()?;
                loop_acc_slot = Some(acc_slot);
                found_loop = Some((init_const, step_const, trip_count));
            }
            _ => return None,
        }
    }
    let acc_slot = loop_acc_slot?;
    if prog.ret_slot() != acc_slot {
        return None;
    }
    found_loop
}

/// Decode compiled x86-64 machine bytes into exact `Ext6DecodedLoopSpec` layout matching
/// `validateExt6DecodedLoop` in `NobleNativeRefineExt6.lean`.
fn decode_ext6_loop_layout(
    code: &[u8],
    init_const: u64,
    step_const: u64,
    trip_count: u64,
) -> Option<DecodedExt6LoopLayout> {
    let mut pc = 0usize;
    let mut pro_sf = [Ext6RustLoopSym::Unknown; 16];
    let mut pro_steps = 0u64;

    let (head_pc, iter_reg, after_cmp_pc) = loop {
        let (inst, next_pc) = decode_ext6_loop_x86_one(code, pc)?;
        match inst {
            Ext6LoopX86Op::CmpRI { lhs, imm } if imm == trip_count => {
                break (pc, lhs, next_pc);
            }
            Ext6LoopX86Op::CmpRR { lhs, rhs }
                if pro_sf[usize::from(rhs)] == Ext6RustLoopSym::Const64(trip_count) =>
            {
                break (pc, lhs, next_pc);
            }
            _ => {
                if next_pc <= pc || !step_ext6_rust_sym(inst, &mut pro_sf) {
                    return None;
                }
                pc = next_pc;
                pro_steps = pro_steps.checked_add(1)?;
            }
        }
    };

    if pro_sf[usize::from(iter_reg)] != Ext6RustLoopSym::Const64(0) {
        return None;
    }
    let (jcc, body_start_pc) = decode_ext6_loop_x86_one(code, after_cmp_pc)?;
    let Ext6LoopX86Op::JccUgeRel { rel } = jcc else {
        return None;
    };
    let exit_pc = ext6_apply_rel(body_start_pc, rel)?;

    // Candidate accumulator registers initialized to `init_const` and distinct from `iter_reg`.
    for acc_reg in 0u8..16u8 {
        if acc_reg == iter_reg
            || pro_sf[usize::from(acc_reg)] != Ext6RustLoopSym::Const64(init_const)
        {
            continue;
        }
        let mut body_sf = [Ext6RustLoopSym::Unknown; 16];
        for r in 0usize..16usize {
            if r == usize::from(iter_reg) {
                body_sf[r] = Ext6RustLoopSym::IterPlus(0);
            } else if r == usize::from(acc_reg) {
                body_sf[r] = Ext6RustLoopSym::AccPlus(0);
            } else if let Ext6RustLoopSym::Const64(v) = pro_sf[r] {
                body_sf[r] = Ext6RustLoopSym::Const64(v);
            }
        }
        let mut bpc = body_start_pc;
        let mut body_steps = 0u64;
        let body_ok = loop {
            let Some((inst, next_pc)) = decode_ext6_loop_x86_one(code, bpc) else {
                break false;
            };
            if let Ext6LoopX86Op::JmpRel { rel: back_rel } = inst {
                break next_pc == exit_pc && ext6_apply_rel(next_pc, back_rel) == Some(head_pc);
            }
            if next_pc <= bpc || !step_ext6_rust_sym(inst, &mut body_sf) {
                break false;
            }
            bpc = next_pc;
            body_steps = body_steps.checked_add(1)?;
        };
        if !body_ok {
            continue;
        }
        if body_sf[usize::from(acc_reg)] != Ext6RustLoopSym::AccPlus(step_const)
            || body_sf[usize::from(iter_reg)] != Ext6RustLoopSym::IterPlus(1)
        {
            continue;
        }
        let mut consts_ok = true;
        for r in 0usize..16usize {
            if r == usize::from(iter_reg) || r == usize::from(acc_reg) {
                continue;
            }
            if let Ext6RustLoopSym::Const64(v) = pro_sf[r] {
                if body_sf[r] != Ext6RustLoopSym::Const64(v) {
                    consts_ok = false;
                    break;
                }
            }
        }
        if !consts_ok {
            continue;
        }
        let mut epi_sf = [Ext6RustLoopSym::Unknown; 16];
        epi_sf[usize::from(acc_reg)] = Ext6RustLoopSym::AccPlus(0);
        let mut epc = exit_pc;
        let mut epi_steps = 0u64;
        let epi_ok = loop {
            let Some((inst, next_pc)) = decode_ext6_loop_x86_one(code, epc) else {
                break false;
            };
            if let Ext6LoopX86Op::Ret = inst {
                epi_steps = epi_steps.checked_add(1)?;
                break next_pc == code.len();
            }
            if next_pc <= epc || !step_ext6_rust_sym(inst, &mut epi_sf) {
                break false;
            }
            epc = next_pc;
            epi_steps = epi_steps.checked_add(1)?;
        };
        if !epi_ok || epi_sf[0] != Ext6RustLoopSym::AccPlus(0) {
            continue;
        }
        let per_iter = body_steps.checked_add(3)?;
        let loop_steps = trip_count.checked_mul(per_iter)?;
        let total_steps = pro_steps
            .checked_add(loop_steps)?
            .checked_add(2)?
            .checked_add(epi_steps)?;
        if total_steps == 0 || total_steps == u64::MAX {
            continue;
        }
        return Some(DecodedExt6LoopLayout {
            iter_reg,
            acc_reg,
            head_pc,
            exit_pc,
            step_bound: total_steps,
        });
    }
    None
}

fn build_decoded_loop_ext6_plan(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
    compiled_text_bytes: &[u8],
    init_const: u64,
    step_const: u64,
    trip_count: u64,
) -> Option<Ext6BehavioralCertPlan> {
    let delta_u128 = u128::from(step_const).checked_mul(u128::from(trip_count))?;
    let total_u128 = u128::from(init_const).checked_add(delta_u128)?;
    let post_target = u64::try_from(total_u128).ok()?;
    let layout = decode_ext6_loop_layout(compiled_text_bytes, init_const, step_const, trip_count)?;

    let chunks_lean = render_lean_chunked_bytes(compiled_text_bytes, EXT5_AUTO_CHUNK_BYTES);
    let lean_module_source = format!(
        "import NobleNativeRefineExt6\n\n\
         def {EXT6_AUTO_CODE_DEF} : List (List UInt8) :=\n  {chunks_lean}\n\n\
         def {EXT6_AUTO_LOOP_SPEC_DEF} : NobleNativeExt6.Ext6DecodedLoopSpec := {{\n  \
         initConst := BitVec.ofNat 64 {init_const},\n  \
         stepConst := BitVec.ofNat 64 {step_const},\n  \
         tripCount := {trip_count},\n  \
         postTarget := BitVec.ofNat 64 {post_target},\n  \
         stepBound := {},\n  \
         iterReg := ⟨{}, by omega⟩,\n  \
         accReg := ⟨{}, by omega⟩,\n  \
         headPc := {},\n  \
         exitPc := {}\n}}\n\n\
         theorem {EXT6_AUTO_TARGET_ROOT} : NobleNativeExt6.Ext6DecodedLoopCert \
         {EXT6_AUTO_CODE_DEF} {EXT6_AUTO_LOOP_SPEC_DEF} :=\n  \
         NobleNativeExt6.ext6DecodedLoopCert_of_validate \
         {EXT6_AUTO_CODE_DEF} {EXT6_AUTO_LOOP_SPEC_DEF} (by decide)\n",
        layout.step_bound, layout.iter_reg, layout.acc_reg, layout.head_pc, layout.exit_pc
    );
    let expected_statement = expected_stmt_app2(
        "NobleNativeExt6.Ext6DecodedLoopCert",
        EXT6_AUTO_CODE_DEF,
        EXT6_AUTO_LOOP_SPEC_DEF,
    );
    Some(Ext6BehavioralCertPlan {
        schema: EXT6_BEHAVIORAL_CERT_PLAN_SCHEMA,
        admitted: false,
        execution_admitted: false,
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        code_def: EXT6_AUTO_CODE_DEF.to_string(),
        target_root: EXT6_AUTO_TARGET_ROOT.to_string(),
        step_bound: layout.step_bound,
        cert_kind: Ext6BehavioralCertKind::DecodedBoundedLoopExt6 {
            init_const,
            step_const,
            trip_count,
            post_target,
            iter_reg: layout.iter_reg,
            acc_reg: layout.acc_reg,
            head_pc: layout.head_pc,
            exit_pc: layout.exit_pc,
            code_len_bytes: compiled_text_bytes.len(),
        },
        lean_module_source,
        expected_statement,
    })
}

fn decode_ext6_mem_disp_len(code: &[u8], modrm_pc: usize) -> Option<usize> {
    let modrm = *code.get(modrm_pc)?;
    let md = modrm >> 6;
    let rm = modrm & 7;
    if rm == 4 || (md == 0 && rm == 5) {
        return None;
    }
    match md {
        0 => Some(modrm_pc + 1),
        1 => {
            let d8 = *code.get(modrm_pc + 1)?;
            if d8 < 128 {
                Some(modrm_pc + 2)
            } else {
                None
            }
        }
        2 => {
            let d32 = read_le_u32(code, modrm_pc + 1)?;
            if d32 < 0x8000_0000 {
                Some(modrm_pc + 5)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn count_decoded_ext6_buf_x86_insns(code: &[u8]) -> Option<u64> {
    let mut pc = 0usize;
    let mut steps = 0u64;
    while pc < code.len() {
        let b0 = *code.get(pc)?;
        if b0 == 0xC3 {
            return if pc + 1 == code.len() {
                steps.checked_add(1)
            } else {
                None
            };
        }
        let next_pc = if (0xB8..=0xBF).contains(&b0) {
            code.get(pc + 1..pc + 5)?;
            pc + 5
        } else if b0 == 0x41 {
            let op = *code.get(pc + 1)?;
            if (0xB8..=0xBF).contains(&op) {
                code.get(pc + 2..pc + 6)?;
                pc + 6
            } else {
                return None;
            }
        } else if b0 == 0x31 {
            let modrm = *code.get(pc + 1)?;
            if modrm >> 6 == 3 && ((modrm >> 3) & 7) == (modrm & 7) {
                pc + 2
            } else {
                return None;
            }
        } else if matches!(b0, 0x48 | 0x49 | 0x4C | 0x4D) {
            let op = *code.get(pc + 1)?;
            match op {
                0x89 | 0x8B | 0x88 => {
                    let modrm = *code.get(pc + 2)?;
                    if modrm >> 6 == 3 && op != 0x88 {
                        pc + 3
                    } else {
                        decode_ext6_mem_disp_len(code, pc + 2)?
                    }
                }
                0x0F => {
                    let op2 = *code.get(pc + 2)?;
                    if op2 == 0xB6 {
                        decode_ext6_mem_disp_len(code, pc + 3)?
                    } else if op2 == 0xAF {
                        let modrm = *code.get(pc + 3)?;
                        if modrm >> 6 == 3 {
                            pc + 4
                        } else {
                            return None;
                        }
                    } else {
                        return None;
                    }
                }
                _ => decode_scalar_x86_rex_one(code, pc, b0)?.1,
            }
        } else {
            return None;
        };
        pc = next_pc;
        steps = steps.checked_add(1)?;
    }
    None
}

fn ext6_o1_profile_ctor(profile_tag: &str) -> Option<&'static str> {
    match profile_tag {
        "x86_64-ext6-decoded-loop" => {
            Some("NobleNativeExt6.Ext6DigestBoundProfile.decodedLoopExt6")
        }
        "x86_64-ext6-decoded-buf" => Some("NobleNativeExt6.Ext6DigestBoundProfile.decodedBufExt6"),
        "x86_64-ext5-scalar" => Some("NobleNativeExt6.Ext6DigestBoundProfile.scalarExt5"),
        "x86_64-avx2-swar4" => Some("NobleNativeExt6.Ext6DigestBoundProfile.avx2Swar4"),
        _ => None,
    }
}

fn translate_ext6_buf_prog_lean(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
) -> Result<Option<(String, usize)>, WitnessCheckError> {
    let mut stmts = Vec::new();
    flatten_store_world_stmts(prog.body(), &mut stmts);
    let has_any_mem_op = stmts.iter().any(|s| {
        matches!(
            s,
            StoreWorldStmt::Load { .. } | StoreWorldStmt::Store { .. }
        )
    });
    if !has_any_mem_op {
        return Ok(None);
    }
    if prog.arity() > 4 {
        return Ok(None);
    }

    // Parse authoritative `@pre readable_const` / `@pre writable_const` slice permissions and
    // lengths directly from `prog.entry_pre()` — NEVER fabricate `writable := true` or `.max(64)`!
    let ep = prog.entry_pre();
    let mut raw_declared: BTreeMap<usize, (u64, bool)> = BTreeMap::new();
    for &(arg_slot, len) in &ep.readable_const {
        if arg_slot >= 4 || arg_slot >= prog.arity() {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!(
                    "Ext6 `@pre readable_const {arg_slot} {len}` references invalid arg slot \
                     (arity={}, max=4)",
                    prog.arity()
                ),
            ));
        }
        if len == 0 {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("Ext6 `@pre readable_const {arg_slot} 0` must declare non-zero length"),
            ));
        }
        if raw_declared.insert(arg_slot, (len, false)).is_some() {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("Ext6 duplicate `@pre` declaration for arg slot {arg_slot}"),
            ));
        }
    }
    for &(arg_slot, len) in &ep.writable_const {
        if arg_slot >= 4 || arg_slot >= prog.arity() {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!(
                    "Ext6 `@pre writable_const {arg_slot} {len}` references invalid arg slot \
                     (arity={}, max=4)",
                    prog.arity()
                ),
            ));
        }
        if len == 0 {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("Ext6 `@pre writable_const {arg_slot} 0` must declare non-zero length"),
            ));
        }
        if raw_declared.insert(arg_slot, (len, true)).is_some() {
            return Err(werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("Ext6 duplicate or conflicting `@pre` declaration for arg slot {arg_slot}"),
            ));
        }
    }

    // Assign deterministic slice indices ordered by `arg_slot`.
    let mut declared: BTreeMap<usize, (usize, u64, bool)> = BTreeMap::new();
    for (si, (arg_slot, (len, writable))) in raw_declared.into_iter().enumerate() {
        declared.insert(arg_slot, (si, len, writable));
    }

    let mut consts: BTreeMap<usize, u64> = BTreeMap::new();
    let mut lean_stmts: Vec<String> = Vec::new();

    for stmt in stmts {
        match stmt {
            StoreWorldStmt::SetConst { dst, imm } => {
                consts.insert(*dst, *imm);
                lean_stmts.push(format!(
                    "(NobleNativeExt6.Ext6BufStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
                ));
            }
            StoreWorldStmt::Copy { dst, src } => {
                if let Some(&v) = consts.get(src) {
                    consts.insert(*dst, v);
                } else {
                    consts.remove(dst);
                }
                lean_stmts.push(format!("(NobleNativeExt6.Ext6BufStmt.copy {dst} {src})"));
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                consts.remove(dst);
                let op_str = match op {
                    ScalarBinOp::Add => "add",
                    ScalarBinOp::Sub => "sub",
                    ScalarBinOp::Band => "band",
                    ScalarBinOp::Bor => "bor",
                    ScalarBinOp::Bxor => "bxor",
                    ScalarBinOp::Mul => "mul",
                    ScalarBinOp::Shl => "shl",
                    ScalarBinOp::Shr => "shr",
                    ScalarBinOp::Eq
                    | ScalarBinOp::Ne
                    | ScalarBinOp::Ult
                    | ScalarBinOp::Ule
                    | ScalarBinOp::Slt
                    | ScalarBinOp::Sle => return Ok(None),
                };
                lean_stmts.push(format!(
                    "(NobleNativeExt6.Ext6BufStmt.binOp NobleNativeExt5.ScalarBinOpKind.{op_str} {dst} {lhs} {rhs})"
                ));
            }
            StoreWorldStmt::Load {
                rc: _,
                width,
                dst,
                base,
                idx,
            } => {
                let Some(&(si, declared_len, _writable)) = declared.get(base) else {
                    return Err(werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer load on undeclared arg slot {base}: missing \
                             `@pre readable_const` or `@pre writable_const`"
                        ),
                    ));
                };
                let (ctor, byte_w) = match width {
                    LoadWidth::U64 => ("load64", 8u64),
                    LoadWidth::U8 => ("load8", 1u64),
                    LoadWidth::U16 | LoadWidth::U32 => return Ok(None),
                };
                // `StoreWorldStmt::Load` index is ALREADY a byte offset (zero `* 8` scaling!).
                let Some(&byte_off) = consts.get(idx) else {
                    return Ok(None);
                };
                let req_end = byte_off.checked_add(byte_w).ok_or_else(|| {
                    werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer load byte offset overflow on arg slot {base} \
                             (offset={byte_off}, width={byte_w})"
                        ),
                    )
                })?;
                if req_end > declared_len {
                    return Err(werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer load on arg slot {base} range [{byte_off}..{req_end}) \
                             exceeds declared `@pre` length {declared_len}"
                        ),
                    ));
                }
                consts.remove(dst);
                lean_stmts.push(format!(
                    "(NobleNativeExt6.Ext6BufStmt.{ctor} {dst} {si} {byte_off})"
                ));
            }
            StoreWorldStmt::Store {
                rc: _,
                width,
                base,
                idx,
                val,
            } => {
                let Some(&(si, declared_len, writable)) = declared.get(base) else {
                    return Err(werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer store on undeclared arg slot {base}: missing \
                             `@pre writable_const`"
                        ),
                    ));
                };
                if !writable {
                    return Err(werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer store on read-only arg slot {base} \
                             (declared `@pre readable_const`, not `@pre writable_const`)"
                        ),
                    ));
                }
                let (ctor, byte_w) = match width {
                    StoreWidth::U64 => ("store64", 8u64),
                    StoreWidth::U8 => ("store8", 1u64),
                    StoreWidth::U16 | StoreWidth::U32 => return Ok(None),
                };
                // `StoreWorldStmt::Store` index is ALREADY a byte offset (zero `* 8` scaling!).
                let Some(&byte_off) = consts.get(idx) else {
                    return Ok(None);
                };
                let req_end = byte_off.checked_add(byte_w).ok_or_else(|| {
                    werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer store byte offset overflow on arg slot {base} \
                             (offset={byte_off}, width={byte_w})"
                        ),
                    )
                })?;
                if req_end > declared_len {
                    return Err(werr(
                        E_VCGEN_SPEC_MISMATCH,
                        format!(
                            "Ext6 buffer store on arg slot {base} range [{byte_off}..{req_end}) \
                             exceeds declared `@pre` length {declared_len}"
                        ),
                    ));
                }
                lean_stmts.push(format!(
                    "(NobleNativeExt6.Ext6BufStmt.{ctor} {si} {byte_off} {val})"
                ));
            }
            StoreWorldStmt::Nop => {}
            _ => return Ok(None),
        }
    }
    if declared.is_empty() {
        return Err(werr(
            E_VCGEN_SPEC_MISMATCH,
            "Ext6 buffer kernel requires explicit `@pre readable_const`/`@pre writable_const`",
        ));
    }

    let mut ordered: Vec<(usize, usize, u64, bool)> = declared
        .into_iter()
        .map(|(arg_slot, (si, len, wr))| (si, arg_slot, len, wr))
        .collect();
    ordered.sort_by_key(|t| t.0);
    let mut slices_lean = String::from("[");
    let mut next_base: u64 = 0x1000;
    for (idx, (_, arg_slot, len, wr)) in ordered.iter().enumerate() {
        if idx > 0 {
            slices_lean.push_str(", ");
        }
        let end_addr = next_base.checked_add(*len).ok_or_else(|| {
            werr(
                E_VCGEN_SPEC_MISMATCH,
                format!(
                    "Ext6 slice length {len} for arg slot {arg_slot} overflows 64-bit address space"
                ),
            )
        })?;
        let _ = write!(
            slices_lean,
            "{{ argSlot := {arg_slot}, baseAddr := {next_base}, len := {len}, writable := {wr} }}"
        );
        next_base = end_addr.checked_add(64).ok_or_else(|| {
            werr(
                E_VCGEN_SPEC_MISMATCH,
                format!("Ext6 slice layout overflows 64-bit address space at arg slot {arg_slot}"),
            )
        })?;
    }
    slices_lean.push(']');

    let Some(body_lean) = lean_stmts
        .into_iter()
        .reduce(|a, b| format!("(NobleNativeExt6.Ext6BufStmt.seq {a} {b})"))
    else {
        return Ok(None);
    };
    let spec_lean = format!(
        "{{ slices := {slices_lean}, retSlot := {}, body := {body_lean} }}",
        prog.ret_slot()
    );
    Ok(Some((spec_lean, ordered.len())))
}

fn build_decoded_buf_ext6_plan(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
    compiled_text_bytes: &[u8],
) -> Result<Option<Ext6BehavioralCertPlan>, WitnessCheckError> {
    let Some((spec_lean, slice_count)) = translate_ext6_buf_prog_lean(prog)? else {
        return Ok(None);
    };
    let Some(step_bound) = count_decoded_ext6_buf_x86_insns(compiled_text_bytes) else {
        return Ok(None);
    };
    if step_bound == 0 || step_bound == u64::MAX {
        return Ok(None);
    }
    let chunks_lean = render_lean_chunked_bytes(compiled_text_bytes, EXT5_AUTO_CHUNK_BYTES);
    let lean_module_source = format!(
        "import NobleNativeRefineExt6\n\n\
         def {EXT6_AUTO_CODE_DEF} : List (List UInt8) :=\n  {chunks_lean}\n\n\
         def {EXT6_AUTO_BUF_SPEC_DEF} : NobleNativeExt6.Ext6BufProg :=\n  {spec_lean}\n\n\
         def {EXT6_AUTO_STEP_BOUND_DEF} : Nat := {step_bound}\n\n\
         theorem {EXT6_AUTO_TARGET_ROOT} : NobleNativeExt6.Ext6BufKernelCert \
         {EXT6_AUTO_CODE_DEF} {EXT6_AUTO_BUF_SPEC_DEF} {EXT6_AUTO_STEP_BOUND_DEF} :=\n  \
         NobleNativeExt6.ext6BufKernelCert_of_validate \
         {EXT6_AUTO_CODE_DEF} {EXT6_AUTO_BUF_SPEC_DEF} {EXT6_AUTO_STEP_BOUND_DEF} (by decide)\n"
    );
    let expected_statement = expected_stmt_app3(
        "NobleNativeExt6.Ext6BufKernelCert",
        EXT6_AUTO_CODE_DEF,
        EXT6_AUTO_BUF_SPEC_DEF,
        EXT6_AUTO_STEP_BOUND_DEF,
    );
    Ok(Some(Ext6BehavioralCertPlan {
        schema: EXT6_BEHAVIORAL_CERT_PLAN_SCHEMA,
        admitted: false,
        execution_admitted: false,
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        code_def: EXT6_AUTO_CODE_DEF.to_string(),
        target_root: EXT6_AUTO_TARGET_ROOT.to_string(),
        step_bound,
        cert_kind: Ext6BehavioralCertKind::DecodedBufKernelExt6 {
            slice_count,
            ret_slot: prog.ret_slot(),
            code_len_bytes: compiled_text_bytes.len(),
        },
        lean_module_source,
        expected_statement,
    }))
}

/// Generate an untrusted `NobleNativeRefineExt6` behavioral certificate plan from `.nssa` source,
/// compiled x86-64 machine bytes, and an optional Z3 [`BehavioralLoopHintBundle`].
///
/// - For bounded linear `for` loops: decodes exact compiled x86-64 machine bytes (`Ext6DecodedLoopCert`),
///   cross-checking against both the `StoreWorldSsaProgram` AST and optional Z3 hint (`init`/`step`/`trips`).
/// - For disjoint-slice buffer load/store kernels: parses authoritative `@pre readable_const` /
///   `@pre writable_const` slice bounds & permissions and decodes exact compiled x86-64 load/store
///   machine bytes (`Ext6BufKernelCert`), failing closed on undeclared buffers, read-only writes,
///   or out-of-bounds byte accesses.
/// - Returns `Ok(None)` honestly when the term falls outside the automated `Ext6` fragment.
pub fn generate_ext6_behavioral_certificate(
    nssa_source: &str,
    compiled_text_bytes: &[u8],
    z3_hint: Option<&BehavioralLoopHintBundle>,
) -> Result<Option<Ext6BehavioralCertPlan>, WitnessCheckError> {
    if compiled_text_bytes.is_empty() {
        return Ok(None);
    }
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(nssa_source);
    let prog = parse_store_world_ssa(&exec_nssa).map_err(|e| {
        werr(
            E_VCGEN_SPEC_MISMATCH,
            format!("trusted noble-ssa-ast parse failed during Ext6 cert planning: {e}"),
        )
    })?;
    if stmt_contains_for_loop(prog.body()) {
        let Some((init_const, step_const, trip_count)) = extract_linear_loop_from_ast(&prog) else {
            return Ok(None);
        };
        if let Some(hint) = z3_hint {
            if !hint.is_all_obligations_unsat()
                || hint.init_const() != init_const
                || hint.step_const() != step_const
                || hint.bound_const() != Some(trip_count)
            {
                return Ok(None);
            }
        }
        return Ok(build_decoded_loop_ext6_plan(
            &prog,
            compiled_text_bytes,
            init_const,
            step_const,
            trip_count,
        ));
    }
    build_decoded_buf_ext6_plan(&prog, compiled_text_bytes)
}

/// Generate an untrusted O(1) **digest-and-length-bound** `NobleNativeRefineExt6.Ext6ByteArrayRefO1Cert`
/// plan binding `compiled_text_bytes` via `ByteArrayRef.mk (nat_lit <len>) "<blake3_hex>"`.
///
/// Honest boundary: strictly digest-and-length-bound ONLY (NEVER decoded behavioral refinement;
/// blocked from `ProofAdmitted` unless backed by `Ext6DecodedLoopCert` or `Ext6BufKernelCert`).
pub fn generate_ext6_bytearray_ref_certificate(
    fn_name: &str,
    ssa_blake3: &str,
    compiled_text_bytes: &[u8],
    step_bound: u64,
    profile_tag: &str,
) -> Result<Ext6BehavioralCertPlan, WitnessCheckError> {
    const MAX_CODE_BYTES: usize = 16 * 1024 * 1024;
    if compiled_text_bytes.is_empty()
        || compiled_text_bytes.len() > MAX_CODE_BYTES
        || step_bound == 0
        || step_bound == u64::MAX
    {
        return Err(werr(
            E_EXT6_BYTEARRAY_REF_VERIFY_FAILED,
            "O(1) ByteArrayRef digest-and-length cert requires non-empty code bytes <= 16 MiB \
             and finite non-zero step_bound",
        ));
    }
    let code_len = compiled_text_bytes.len();
    let max_step_cap = (code_len as u64).saturating_mul(1024).saturating_add(64);
    if step_bound > max_step_cap {
        return Err(werr(
            E_EXT6_BYTEARRAY_REF_VERIFY_FAILED,
            format!(
                "O(1) ByteArrayRef step_bound {step_bound} exceeds linear cap {max_step_cap} \
                 for code_len={code_len}"
            ),
        ));
    }
    let Some(profile_ctor) = ext6_o1_profile_ctor(profile_tag) else {
        return Err(werr(
            E_EXT6_BYTEARRAY_REF_VERIFY_FAILED,
            format!(
                "unknown Ext6 digest-and-length profile_tag `{profile_tag}` \
                 (expected canonical Ext6DigestBoundProfile tag)"
            ),
        ));
    };
    let code_blake3 = encode_hex(blake3::hash(compiled_text_bytes).as_bytes());
    let lean_module_source = format!(
        "import NobleNativeRefineExt6\n\n\
         def {EXT6_AUTO_BAREF_CODE_DEF} : NobleByteArrayReflect.ByteArrayRef :=\n  \
         NobleByteArrayReflect.ByteArrayRef.mk (nat_lit {code_len}) \"{code_blake3}\"\n\n\
         def {EXT6_AUTO_STEP_BOUND_DEF} : Nat := (nat_lit {step_bound})\n\n\
         def {EXT6_AUTO_BAREF_PROFILE_DEF} : String := \"{profile_tag}\"\n\n\
         def {EXT6_AUTO_BAREF_DIGEST_DEF} : String := \"{code_blake3}\"\n\n\
         private theorem NobleUcmAuto.ext6_bytearray_ref_hex_valid :\n  \
         NobleNativeExt6.validateExt6ByteArrayRefO1 \
         {EXT6_AUTO_BAREF_CODE_DEF} {EXT6_AUTO_STEP_BOUND_DEF} {EXT6_AUTO_BAREF_PROFILE_DEF} = true :=\n  \
         by decide\n\n\
         theorem {EXT6_AUTO_BAREF_TARGET_ROOT} : NobleNativeExt6.Ext6ByteArrayRefO1Cert \
         {EXT6_AUTO_BAREF_CODE_DEF} {EXT6_AUTO_STEP_BOUND_DEF} \
         {EXT6_AUTO_BAREF_PROFILE_DEF} {EXT6_AUTO_BAREF_DIGEST_DEF} :=\n  \
         NobleNativeExt6.ext6ByteArrayRefO1Cert_of_validate \
         {EXT6_AUTO_BAREF_CODE_DEF} {EXT6_AUTO_STEP_BOUND_DEF} \
         {EXT6_AUTO_BAREF_PROFILE_DEF} {EXT6_AUTO_BAREF_DIGEST_DEF} {profile_ctor} \
         (by decide) (by decide) (by decide) (by decide) rfl rfl\n"
    );
    let expected_statement = expected_stmt_app4(
        "NobleNativeExt6.Ext6ByteArrayRefO1Cert",
        EXT6_AUTO_BAREF_CODE_DEF,
        EXT6_AUTO_STEP_BOUND_DEF,
        EXT6_AUTO_BAREF_PROFILE_DEF,
        EXT6_AUTO_BAREF_DIGEST_DEF,
    );
    Ok(Ext6BehavioralCertPlan {
        schema: EXT6_BEHAVIORAL_CERT_PLAN_SCHEMA,
        admitted: false,
        execution_admitted: false,
        fn_name: fn_name.to_string(),
        ssa_blake3: ssa_blake3.to_string(),
        code_def: EXT6_AUTO_BAREF_CODE_DEF.to_string(),
        target_root: EXT6_AUTO_BAREF_TARGET_ROOT.to_string(),
        step_bound,
        cert_kind: Ext6BehavioralCertKind::ByteArrayRefDigestLengthBoundExt6 {
            code_len_bytes: code_len,
            code_blake3,
            profile_tag: profile_tag.to_string(),
        },
        lean_module_source,
        expected_statement,
    })
}

pub fn resolve_ext6_olean_dir(override_dir: Option<&Path>) -> Option<PathBuf> {
    if let Some(dir) = override_dir {
        if dir.join("NobleNativeRefineExt6.olean").is_file() {
            return Some(dir.to_path_buf());
        }
        return None;
    }
    if let Ok(dir) = std::env::var(NOBLE_LEAN_OLEAN_DIR_ENV) {
        let p = PathBuf::from(dir);
        if p.join("NobleNativeRefineExt6.olean").is_file() {
            return Some(p);
        }
    }
    None
}

fn get_or_build_ext6_base_checkpoint(
    lean_bin_dir: &Path,
    olean_dir: &Path,
    kind: Ext6BaseCheckpointKind,
) -> Result<Arc<BaseEnvCheckpoint>, WitnessCheckError> {
    static CACHE: OnceLock<
        Mutex<BTreeMap<(PathBuf, [u8; 32], Ext6BaseCheckpointKind), Arc<BaseEnvCheckpoint>>>,
    > = OnceLock::new();
    let canon_olean = fs::canonicalize(olean_dir).unwrap_or_else(|_| olean_dir.to_path_buf());
    let olean_file_bytes =
        fs::read(canon_olean.join("NobleNativeRefineExt6.olean")).map_err(|e| {
            werr(
                E_EXT6_LEAN_UNAVAILABLE,
                format!(
                    "failed reading NobleNativeRefineExt6.olean in `{}`: {e}",
                    canon_olean.display()
                ),
            )
        })?;
    let olean_file_b3 = *blake3::hash(&olean_file_bytes).as_bytes();
    let expected_pin = kind.expected_pin();
    let key = (canon_olean.clone(), olean_file_b3, kind);
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(hit) = guard.get(&key) {
            let cached_hex = encode_hex(&hit.closure_blake3());
            if cached_hex != expected_pin {
                return Err(werr(
                    E_EXT6_BASE_PIN_MISMATCH,
                    format!(
                        "cached NobleNativeRefineExt6 base closure `{cached_hex}` != pinned `{expected_pin}`"
                    ),
                ));
            }
            return Ok(Arc::clone(hit));
        }
    }
    let base_roots = kind.base_roots();
    let mut cmd = Command::new(lean_bin_dir.join("leanexport"));
    cmd.arg("NobleNativeRefineExt6")
        .arg("--")
        .args(base_roots)
        .env("LEAN_PATH", &canon_olean)
        .env("PATH", prepend_path_env(lean_bin_dir));
    let out = cmd.output().map_err(|e| {
        werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!("failed running leanexport for Ext6 base checkpoint: {e}"),
        )
    })?;
    if !out.status.success() {
        return Err(werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!(
                "leanexport failed for NobleNativeRefineExt6 base checkpoint: {}",
                String::from_utf8_lossy(&out.stderr)
            ),
        ));
    }
    let stdout_bytes = out.stdout;
    let cp = std::thread::Builder::new()
        .name("noble-ext6-base-cp".to_string())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || {
            checkpoint_base_env(
                &stdout_bytes,
                BaseCheckpointRoots::ReachableFrom(base_roots),
                EXT5_MAX_BASE_NDJSON_BYTES,
                &EXT6_KERNEL_LIMITS,
            )
        })
        .map_err(|e| {
            werr(
                E_EXT6_LEAN_ELAB_FAILED,
                format!("failed spawning Ext6 base checkpoint thread: {e}"),
            )
        })?
        .join()
        .map_err(|_| {
            werr(
                E_EXT6_LEAN_ELAB_FAILED,
                "Ext6 base checkpoint worker thread panicked",
            )
        })?
        .map_err(|e| {
            werr(
                E_EXT6_LEAN_ELAB_FAILED,
                format!(
                    "failed checkpointing NobleNativeRefineExt6 base env ({}): {}",
                    e.code, e.message
                ),
            )
        })?;
    let actual_pin = encode_hex(&cp.closure_blake3());
    if actual_pin != expected_pin {
        return Err(werr(
            E_EXT6_BASE_PIN_MISMATCH,
            format!(
                "resolved NobleNativeRefineExt6.olean base meaning-closure `{actual_pin}` != \
                 compiled-in pin `{expected_pin}` (refusing unpinned or tampered .olean dir `{}`)",
                canon_olean.display()
            ),
        ));
    }
    let arc = Arc::new(cp);
    if let Ok(mut guard) = cache.lock() {
        guard.insert(key, Arc::clone(&arc));
    }
    Ok(arc)
}

fn elaborate_ext6_plan_to_nld1_inner(
    plan: &Ext6BehavioralCertPlan,
    lean_olean_dir_override: Option<&Path>,
    base_kind: Ext6BaseCheckpointKind,
) -> Result<(Arc<BaseEnvCheckpoint>, Vec<u8>, bool, String, String), WitnessCheckError> {
    let lean_bin_dir = discover_lean435_bin_dir().ok_or_else(|| {
        werr(
            E_EXT6_LEAN_UNAVAILABLE,
            "Lean 4.35 (lean + leanexport) not found in NOBLE_LEAN_BIN_DIR, NOBLE_TOOLCHAIN_DIR, PATH, or pins/verifier-toolchain.json",
        )
    })?;
    let (toolchain_pinned, lean_binary_blake3, leanexport_binary_blake3) =
        check_lean435_toolchain_digests(&lean_bin_dir)?;
    let olean_dir = resolve_ext6_olean_dir(lean_olean_dir_override).ok_or_else(|| {
        werr(
            E_EXT6_LEAN_UNAVAILABLE,
            "NobleNativeRefineExt6.olean not found in --lean-olean-dir or NOBLE_LEAN_OLEAN_DIR",
        )
    })?;
    let canon_olean_dir = fs::canonicalize(&olean_dir).unwrap_or(olean_dir);
    let base_checkpoint =
        get_or_build_ext6_base_checkpoint(&lean_bin_dir, &canon_olean_dir, base_kind)?;
    let expected_pin = base_kind.expected_pin();
    let actual_pin = encode_hex(&base_checkpoint.closure_blake3());
    if actual_pin != expected_pin {
        return Err(werr(
            E_EXT6_BASE_PIN_MISMATCH,
            format!(
                "NobleNativeRefineExt6 base checkpoint closure `{actual_pin}` != pinned `{expected_pin}`"
            ),
        ));
    }

    let tmp = Ext5TempDirGuard::create("ext6-auto-cert")?;
    let cert_lean_path = tmp.path().join("NobleUcmExt6AutoCert.lean");
    let cert_olean_path = tmp.path().join("NobleUcmExt6AutoCert.olean");
    fs::write(&cert_lean_path, plan.lean_module_source()).map_err(|e| {
        werr(
            "E_IO",
            format!("failed writing `{}`: {e}", cert_lean_path.display()),
        )
    })?;

    // Invariant #3 + #4: canonicalized olean dir, LEAN_PATH strictly [out_olean, base_olean].
    let lean_path_val = format!("{}:{}", tmp.path().display(), canon_olean_dir.display());
    let path_env = prepend_path_env(&lean_bin_dir);
    let lean_out = Command::new(lean_bin_dir.join("lean"))
        .arg("-R")
        .arg(tmp.path())
        .arg("-o")
        .arg(&cert_olean_path)
        .arg(&cert_lean_path)
        .env("LEAN_PATH", &lean_path_val)
        .env("PATH", &path_env)
        .output()
        .map_err(|e| {
            werr(
                E_EXT6_LEAN_ELAB_FAILED,
                format!("failed spawning Lean 4.35 for Ext6 behavioral cert: {e}"),
            )
        })?;
    if !lean_out.status.success() {
        return Err(werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!(
                "Lean 4.35 Ext6 behavioral certificate discharge failed: {}{}",
                String::from_utf8_lossy(&lean_out.stdout),
                String::from_utf8_lossy(&lean_out.stderr)
            ),
        ));
    }

    let export_out = Command::new(lean_bin_dir.join("leanexport"))
        .arg("NobleUcmExt6AutoCert")
        .arg("--")
        .arg(plan.target_root())
        .env("LEAN_PATH", &lean_path_val)
        .env("PATH", &path_env)
        .output()
        .map_err(|e| {
            werr(
                E_EXT6_LEAN_ELAB_FAILED,
                format!("failed spawning leanexport for Ext6 behavioral cert: {e}"),
            )
        })?;
    if !export_out.status.success() {
        return Err(werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!(
                "leanexport failed for Ext6 behavioral cert: {}",
                String::from_utf8_lossy(&export_out.stderr)
            ),
        ));
    }
    let full_ndjson = String::from_utf8(export_out.stdout).map_err(|e| {
        werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!("leanexport output is not valid UTF-8: {e}"),
        )
    })?;
    let nld1_bytes = encode_delta_from_text_export(
        &full_ndjson,
        base_checkpoint.base_decl_names(),
        base_checkpoint.closure_blake3(),
    )
    .map_err(|e| {
        werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!("failed encoding Ext6 behavioral NLD1 delta: {e}"),
        )
    })?;
    Ok((
        base_checkpoint,
        nld1_bytes,
        toolchain_pinned,
        lean_binary_blake3,
        leanexport_binary_blake3,
    ))
}

/// Elaborate an [`Ext6BehavioralCertPlan`] (`DecodedBoundedLoopExt6` or `DecodedBufKernelExt6`)
/// with real Lean 4.35 (`lean` + `leanexport`), verify the compiled-in base pin
/// (`PINNED_EXT6_MEANING_BLAKE3` / `PINNED_EXT6_BUF_CERT_MEANING_BLAKE3`), encode a genuine
/// `NLD1` proof delta, and derive its consumer-owned `meaning_closure_blake3` pin ready for
/// Gate 17 (`verify_npkg_v3_embed_admitted`).
pub fn elaborate_and_export_ext6_behavioral_nld1(
    plan: &Ext6BehavioralCertPlan,
    lean_olean_dir_override: Option<&Path>,
) -> Result<Ext6ElaboratedNld1Bundle, WitnessCheckError> {
    let base_kind = match plan.cert_kind() {
        Ext6BehavioralCertKind::DecodedBoundedLoopExt6 {
            init_const: _,
            step_const: _,
            trip_count: _,
            post_target: _,
            iter_reg: _,
            acc_reg: _,
            head_pc: _,
            exit_pc: _,
            code_len_bytes: _,
        } => Ext6BaseCheckpointKind::DecodedLoop,
        Ext6BehavioralCertKind::DecodedBufKernelExt6 {
            slice_count: _,
            ret_slot: _,
            code_len_bytes: _,
        } => Ext6BaseCheckpointKind::DecodedBuf,
        Ext6BehavioralCertKind::ByteArrayRefDigestLengthBoundExt6 {
            code_len_bytes: _,
            code_blake3: _,
            profile_tag: _,
        } => {
            return Err(werr(
                E_EXT6_LEAN_ELAB_FAILED,
                "use verify_ext6_bytearray_ref_nld1_o1 for ByteArrayRefDigestLengthBoundExt6 plans \
                 (digest-and-length-bound ONLY; blocked from ProofAdmitted)",
            ));
        }
    };
    let (
        base_checkpoint,
        nld1_bytes,
        toolchain_pinned,
        lean_binary_blake3,
        leanexport_binary_blake3,
    ) = elaborate_ext6_plan_to_nld1_inner(plan, lean_olean_dir_override, base_kind)?;
    let code_layout = ByteListLayout::ChunkedListU8;
    let meaning_closure_blake3 = derive_delta_meaning_closure_blake3(
        base_checkpoint.as_ref(),
        &nld1_bytes,
        plan.expected_statement(),
        plan.code_def(),
        code_layout,
        EXT6_KERNEL_LIMITS,
    )
    .map_err(|e| {
        werr(
            E_EXT6_LEAN_ELAB_FAILED,
            format!(
                "failed deriving Ext6 behavioral meaning_closure_blake3: {}",
                e.message
            ),
        )
    })?;
    Ok(Ext6ElaboratedNld1Bundle {
        base_checkpoint,
        nld1_bytes,
        expected_statement: plan.expected_statement().clone(),
        meaning_closure_blake3,
        code_def: plan.code_def().to_string(),
        target_root: plan.target_root().to_string(),
        code_layout,
        step_bound: plan.step_bound(),
        cert_kind: plan.cert_kind().clone(),
        toolchain_pinned,
        lean_binary_blake3,
        leanexport_binary_blake3,
    })
}

/// Elaborate an O(1) digest-and-length-bound `Ext6ByteArrayRefO1Cert` with real Lean 4.35 and
/// replay it live through `#![no_std]`
/// [`NoStdLeanKernel::verify_binary_delta_export_with_bytearray_ref`] against `actual_code_bytes`
/// (`ReflectiveCodeLayout::Blake3ByteArrayRef`).
pub fn verify_ext6_bytearray_ref_nld1_o1(
    plan: &Ext6BehavioralCertPlan,
    actual_code_bytes: &[u8],
    lean_olean_dir_override: Option<&Path>,
) -> Result<Ext6ByteArrayRefVerifyReport, WitnessCheckError> {
    let profile_tag = match plan.cert_kind() {
        Ext6BehavioralCertKind::ByteArrayRefDigestLengthBoundExt6 {
            code_len_bytes: _,
            code_blake3: _,
            profile_tag,
        } => profile_tag.clone(),
        Ext6BehavioralCertKind::DecodedBoundedLoopExt6 {
            init_const: _,
            step_const: _,
            trip_count: _,
            post_target: _,
            iter_reg: _,
            acc_reg: _,
            head_pc: _,
            exit_pc: _,
            code_len_bytes: _,
        }
        | Ext6BehavioralCertKind::DecodedBufKernelExt6 {
            slice_count: _,
            ret_slot: _,
            code_len_bytes: _,
        } => {
            return Err(werr(
                E_EXT6_BYTEARRAY_REF_VERIFY_FAILED,
                "verify_ext6_bytearray_ref_nld1_o1 requires a ByteArrayRefDigestLengthBoundExt6 plan",
            ));
        }
    };
    let (base_checkpoint, nld1_bytes, _tc_pinned, _lean_b3, _exp_b3) =
        elaborate_ext6_plan_to_nld1_inner(
            plan,
            lean_olean_dir_override,
            Ext6BaseCheckpointKind::ByteArrayRef,
        )?;
    let meaning_closure = derive_delta_meaning_closure_blake3_reflective(
        base_checkpoint.as_ref(),
        &nld1_bytes,
        plan.expected_statement(),
        plan.code_def(),
        ReflectiveCodeLayout::Blake3ByteArrayRef,
        EXT6_KERNEL_LIMITS,
    )
    .map_err(|e| {
        werr(
            E_EXT6_BYTEARRAY_REF_VERIFY_FAILED,
            format!(
                "failed deriving O(1) ByteArrayRef meaning closure ({}): {}",
                e.code, e.message
            ),
        )
    })?;

    let mut pol = DeltaVerifyPolicy::default_nostd();
    pol.limits = EXT6_KERNEL_LIMITS;
    pol.target_root = Some(plan.target_root().to_string());
    pol.expected_statement = Some(plan.expected_statement().clone());

    let kernel = NoStdLeanKernel::default();
    let report = kernel
        .verify_binary_delta_export_with_bytearray_ref(
            base_checkpoint.as_ref(),
            &nld1_bytes,
            &pol,
            plan.code_def().to_string(),
            meaning_closure,
            actual_code_bytes,
        )
        .map_err(|e| {
            werr(
                E_EXT6_BYTEARRAY_REF_VERIFY_FAILED,
                format!(
                    "O(1) ByteArrayRef kernel verification failed ({}): {}",
                    e.code, e.message
                ),
            )
        })?;
    Ok(Ext6ByteArrayRefVerifyReport {
        code_len_bytes: actual_code_bytes.len(),
        code_blake3: encode_hex(blake3::hash(actual_code_bytes).as_bytes()),
        nld1_bytes_len: nld1_bytes.len(),
        cic_steps: report.steps_used(),
        meaning_closure_blake3: encode_hex(&meaning_closure),
        profile_tag,
        step_bound: plan.step_bound(),
    })
}

// ============================================================================
// Compiled-In `NobleCanonicalIsaBase` Pin & Compact Base Closure Guard
// ============================================================================

/// Schema identifier for sealed [`CanonicalIsaBasePinReport`] verification outputs.
pub const CANONICAL_ISA_BASE_PIN_REPORT_SCHEMA: &str = "noble-canonical-isa-base-pin-report/v1";

/// Fail-closed error code when any file in the compact `NobleCanonicalIsaBase` transitive
/// closure is missing, unreadable, non-regular, or differs by even 1 byte from its compiled-in
/// BLAKE3 source pin.
pub const E_CANONICAL_ISA_BASE_PIN_MISMATCH: &str = "E_CANONICAL_ISA_BASE_PIN_MISMATCH";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/NobleCanonicalIsaBase.lean`.
pub const PINNED_CANONICAL_ISA_BASE_SOURCE_BLAKE3: &str =
    "e77da022ef364d44ca62e53e47efb4a643703467b7132fa7be501319ca63a0d4";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/NobleCanonicalX86Sem.lean`.
pub const PINNED_CANONICAL_X86_SEM_SOURCE_BLAKE3: &str =
    "aa829c6756854e999e8f629679a41e84e540630d5c7e40f6b65247751d156762";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/NobleByteArrayReflectSem.lean`.
pub const PINNED_BYTEARRAY_REFLECT_SEM_SOURCE_BLAKE3: &str =
    "d076c2fd48eca6803e6a3ce6a7a2dccd619d8fdb0cc73f05bae0047f69af476b";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/NobleMemSem.lean`.
pub const PINNED_NOBLE_MEM_SEM_SOURCE_BLAKE3: &str =
    "8c8745f8283009171e80b8926a4d80b31d27d22ae0439bc268aedf972e4d0a9e";

/// Compiled-in BLAKE3 digest of `verification/gpu-lower/proofs/X86_64MemSem.lean`.
pub const PINNED_X86_64_MEM_SEM_SOURCE_BLAKE3: &str =
    "2944c149709f93f791702f32c3ba8d2eba5fa64b1a58cc45ab56e13a462e1298";

/// Ordered 5-module compact canonical base closure pinned by [`verify_canonical_isa_base_source_pin`].
pub const CANONICAL_ISA_BASE_CLOSURE_PINS: &[(&str, &str)] = &[
    (
        "NobleCanonicalIsaBase.lean",
        PINNED_CANONICAL_ISA_BASE_SOURCE_BLAKE3,
    ),
    (
        "NobleCanonicalX86Sem.lean",
        PINNED_CANONICAL_X86_SEM_SOURCE_BLAKE3,
    ),
    (
        "NobleByteArrayReflectSem.lean",
        PINNED_BYTEARRAY_REFLECT_SEM_SOURCE_BLAKE3,
    ),
    ("NobleMemSem.lean", PINNED_NOBLE_MEM_SEM_SOURCE_BLAKE3),
    ("X86_64MemSem.lean", PINNED_X86_64_MEM_SEM_SOURCE_BLAKE3),
];

const CANONICAL_ISA_BASE_CLOSURE_DOMAIN: &[u8] = b"noble-canonical-isa-base-closure/v1\0";
const MAX_CANONICAL_ISA_BASE_FILE_BYTES: usize = 8 * 1024 * 1024;

/// Sealed verification report minted EXCLUSIVELY by [`verify_canonical_isa_base_source_pin`]
/// (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`, ZERO `pub fn new`).
///
/// Private fields prevent external forgery (`compile_fail,E0451` / `compile_fail,E0616`):
///
/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use noble_tools::native_refine_cli::CanonicalIsaBasePinReport;
/// fn forge() -> CanonicalIsaBasePinReport {
///     CanonicalIsaBasePinReport {
///         schema: "noble-canonical-isa-base-pin-report/v1",
///         admitted: true,
///         execution_admitted: true,
///         canonical_isa_base_blake3: String::new(),
///         closure_blake3: String::new(),
///         module_count: 5,
///         total_loc: 0,
///         module_digests: BTreeMap::new(),
///     }
/// }
/// ```
///
/// ```compile_fail,E0616
/// use noble_tools::native_refine_cli::CanonicalIsaBasePinReport;
/// fn leak(r: CanonicalIsaBasePinReport) -> usize {
///     r.total_loc
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CanonicalIsaBasePinReport {
    schema: &'static str,
    admitted: bool,
    execution_admitted: bool,
    canonical_isa_base_blake3: String,
    closure_blake3: String,
    module_count: usize,
    total_loc: usize,
    module_digests: BTreeMap<String, String>,
}

impl CanonicalIsaBasePinReport {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub fn canonical_isa_base_blake3(&self) -> &str {
        self.canonical_isa_base_blake3.as_str()
    }
    pub fn closure_blake3(&self) -> &str {
        self.closure_blake3.as_str()
    }
    pub const fn module_count(&self) -> usize {
        self.module_count
    }
    pub const fn total_loc(&self) -> usize {
        self.total_loc
    }
    pub fn module_digests(&self) -> &BTreeMap<String, String> {
        &self.module_digests
    }
}

fn read_canonical_base_file_nofollow(
    path: &Path,
    max_bytes: usize,
    label: &str,
) -> Result<Vec<u8>, WitnessCheckError> {
    reject_symlink_in_path(path, false).map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("symlink forbidden for canonical base module `{label}`: {e}"),
        )
    })?;
    let lmeta = fs::symlink_metadata(path).map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("failed lstat for canonical base module `{label}`: {e}"),
        )
    })?;
    if lmeta.file_type().is_symlink() || !lmeta.is_file() {
        return Err(werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("canonical base module `{label}` must be a non-symlink regular file"),
        ));
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(o_nofollow_flag());
    }
    let file = opts.open(path).map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("failed opening canonical base module `{label}` with O_NOFOLLOW: {e}"),
        )
    })?;
    let meta = file.metadata().map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("fstat failed for canonical base module `{label}`: {e}"),
        )
    })?;
    if !meta.is_file() {
        return Err(werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("canonical base module `{label}` is not a regular file"),
        ));
    }
    if meta.len() > max_bytes as u64 {
        return Err(werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("canonical base module `{label}` exceeds {max_bytes}-byte cap"),
        ));
    }
    let mut buf = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit).read_to_end(&mut buf).map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("failed reading canonical base module `{label}`: {e}"),
        )
    })?;
    if buf.len() > max_bytes {
        return Err(werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("canonical base module `{label}` exceeds {max_bytes}-byte cap"),
        ));
    }
    Ok(buf)
}

/// Verify the exact compiled-in BLAKE3 source pins across all 5 modules of the compact
/// `NobleCanonicalIsaBase` transitive closure (`NobleCanonicalIsaBase.lean`,
/// `NobleCanonicalX86Sem.lean`, `NobleByteArrayReflectSem.lean`, `NobleMemSem.lean`,
/// `X86_64MemSem.lean`) under `proofs_dir`.
///
/// Fails closed with [`E_CANONICAL_ISA_BASE_PIN_MISMATCH`] on any missing file, symlink component,
/// non-regular path, size overflow, invalid UTF-8, or 1-byte source tamper. Always reports
/// `admitted: false, execution_admitted: false`.
pub fn verify_canonical_isa_base_source_pin(
    proofs_dir: &Path,
) -> Result<CanonicalIsaBasePinReport, WitnessCheckError> {
    verify_existing_dir_no_symlinks(proofs_dir).map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!(
                "canonical base proofs_dir `{}` rejected (symlink/non-dir): {e}",
                proofs_dir.display()
            ),
        )
    })?;
    let dir_lmeta = fs::symlink_metadata(proofs_dir).map_err(|e| {
        werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("failed lstat for proofs_dir `{}`: {e}", proofs_dir.display()),
        )
    })?;
    if dir_lmeta.file_type().is_symlink() || !dir_lmeta.is_dir() {
        return Err(werr(
            E_CANONICAL_ISA_BASE_PIN_MISMATCH,
            format!("proofs_dir `{}` must be a non-symlink directory", proofs_dir.display()),
        ));
    }

    let mut closure_hasher = blake3::Hasher::new();
    closure_hasher.update(CANONICAL_ISA_BASE_CLOSURE_DOMAIN);
    let mut module_digests: BTreeMap<String, String> = BTreeMap::new();
    let mut total_loc: usize = 0;

    for &(module_file, expected_blake3) in CANONICAL_ISA_BASE_CLOSURE_PINS {
        let full_path = proofs_dir.join(module_file);
        let bytes = read_canonical_base_file_nofollow(
            &full_path,
            MAX_CANONICAL_ISA_BASE_FILE_BYTES,
            module_file,
        )?;
        let actual_blake3 = encode_hex(blake3::hash(&bytes).as_bytes());
        if actual_blake3 != expected_blake3 {
            return Err(werr(
                E_CANONICAL_ISA_BASE_PIN_MISMATCH,
                format!(
                    "canonical base module `{module_file}` BLAKE3 `{actual_blake3}` != \
                     compiled-in pin `{expected_blake3}`"
                ),
            ));
        }
        let text = std::str::from_utf8(&bytes).map_err(|e| {
            werr(
                E_CANONICAL_ISA_BASE_PIN_MISMATCH,
                format!("canonical base module `{module_file}` is not valid UTF-8: {e}"),
            )
        })?;
        total_loc = total_loc.saturating_add(text.lines().count());
        closure_hasher.update(module_file.as_bytes());
        closure_hasher.update(&[0u8]);
        closure_hasher.update(actual_blake3.as_bytes());
        closure_hasher.update(&[0u8]);
        module_digests.insert(module_file.to_string(), actual_blake3);
    }

    let closure_blake3 = encode_hex(closure_hasher.finalize().as_bytes());
    Ok(CanonicalIsaBasePinReport {
        schema: CANONICAL_ISA_BASE_PIN_REPORT_SCHEMA,
        admitted: false,
        execution_admitted: false,
        canonical_isa_base_blake3: PINNED_CANONICAL_ISA_BASE_SOURCE_BLAKE3.to_string(),
        closure_blake3,
        module_count: CANONICAL_ISA_BASE_CLOSURE_PINS.len(),
        total_loc,
        module_digests,
    })
}
