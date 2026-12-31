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
use std::fs;
use std::io::Read as _;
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
use noble_ssa_ast::{parse_store_world_ssa, ScalarBinOp, StoreWorldStmt};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, KernelCheckLimits,
};
use noble_verify_core::option_b_dag::{decode_hex32_strict, ByteListLayout, OptionBNoStdExprAst};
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

/// Bound synthesis mode identifier reporting explicit closed-form synthesis (replacing existential fuel).
pub const BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4: &str = "closed_form_ext4";

/// Maximum stratified `call_sw` call depth supported by `NobleNativeRefineExt4.lean` (`top -> mid -> leaf`).
pub const MAX_SYNTH_CALL_DEPTH: u8 = 2;

/// Denial code: unbounded loop (`while` / `loop`) rejected by closed-form bound synthesis.
pub const E_SYNTH_UNBOUNDED_LOOP: &str = "E_SYNTH_UNBOUNDED_LOOP";
/// Denial code: non-linear (`S * S`) loop nesting rejected by closed-form linear bound synthesis.
pub const E_SYNTH_NONLINEAR_LOOP: &str = "E_SYNTH_NONLINEAR_LOOP";
/// Denial code: `call_sw` references an uncertified or missing callee summary.
pub const E_SYNTH_UNCERTIFIED_CALLEE: &str = "E_SYNTH_UNCERTIFIED_CALLEE";
/// Denial code: `call_sw` callee fails callee-saved register or frame preservation contract.
pub const E_SYNTH_CALLEE_CLOBBER: &str = "E_SYNTH_CALLEE_CLOBBER";
/// Denial code: `call_sw` call chain exceeds stratified depth-2 ceiling.
pub const E_SYNTH_CALL_DEPTH_EXCEEDED: &str = "E_SYNTH_CALL_DEPTH_EXCEEDED";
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
