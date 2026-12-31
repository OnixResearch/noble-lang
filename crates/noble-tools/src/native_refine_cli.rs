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

use std::collections::BTreeSet;
use std::fs;
use std::io::Read as _;

use noble_pcc::cli::{cli_arg_val_checked, parse_opt_u64_checked};
use noble_pcc::pqc_lms::{decode_hex, encode_hex};
use noble_ssa_ast::parse_store_world_ssa;
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_ext::vcgen_refine_pipeline::{
    compiled_in_vcgen_pinned_base_decls, verify_native_refine_export_nostd, AnnotatedNssaSpec,
    AnnotatedSpecConfig, ConsumerNativeRefineStatement, LinearInsnBound, UntrustedLocationHints,
    VcGenRefineError, CALLEE_SAVED_VALID_MASK, E_VCGEN_BOUND_MISMATCH, E_VCGEN_SPEC_MISMATCH,
    E_VCGEN_TAMPERED_BYTES, VCGEN_REFINE_KERNEL_LIMITS, VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE,
    VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
};
use noble_witness_check::WitnessCheckError;
use serde::Serialize;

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
