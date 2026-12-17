//! Verus-verified `#![no_std]` Fast VC Proof-Object Checker Core (`r[FASTVC-CHECKER-01]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, zero `Deserialize` on
//! proof witnesses, and zero lint suppressions.
//!
//! Checks compact proof certificates (`VcProofCert`) across three theories in `< 2 ms`:
//! 1. **Farkas-lemma LIA** (`verify_farkas_lia_cert`): non-negative integer multipliers
//!    with positive integer rational denominator `scale` (or strict-negative contradiction
//!    certificate for unsatisfiable hypotheses), proving universal validity over all 64-bit
//!    unsigned variable valuations `env: [u64; num_vars]`.
//! 2. **Congruence Closure (CC)** (`verify_cc_cert`): DAG equality chains with `Refl`,
//!    `Hyp`, `Symm`, `Trans`, `CongUnary`, `CongBinary`, `CommBinary`, and `EvalConst`,
//!    proving universal equality across all 64-bit valuations and uninterpreted function models.
//! 3. **Interval & Bitmask Range Proofs** (`verify_bitmask_interval_cert`): sound abstract
//!    domain `(lo, hi, must_zero, must_one)` over 64-bit arithmetic, alignment-preserving
//!    no-overflow addition, no-underflow subtraction, bitwise `AND`/`OR`/`XOR`, and constant
//!    shifts, proved via Verus `bit_vector` lemmas.
//! 4. **Honest Evidence Separation**: local `vc_cert_checker_core` acceptance ONLY emits
//!    [`LocalVcEvidenceStatus::LocalVcCheckedUnreplayed`] (`admitted_for_release == false`,
//!    `spec_verified == false`) and can NEVER mint `spec_verified` without Lean 4.35 / `NLD1`
//!    triple-kernel replay.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// ============================================================================
// Public POD Types (closed enums, zero Deserialize, zero unsafe)
// ============================================================================

/// Closed enum of fail-closed rejection errors for [`VcProofCert`] verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcCertError {
    EmptyCertificate,
    DimensionMismatch,
    ZeroScale,
    ArithmeticOverflow,
    FarkasCoeffNotDominated,
    FarkasRhsNotBounded,
    FarkasUnsatNotStrictNegative,
    InvalidTermRef,
    NonDagTermOrder,
    InvalidVarIndex,
    InvalidHypIndex,
    StepNotPrior,
    CcRuleMismatch,
    CcGoalMismatch,
    InvalidRangeFact,
    RangeRuleMismatch,
    RangeShiftOutOfBounds,
    RangeAddOverflow,
    RangeSubUnderflow,
    RangeShlOverflow,
    RangeGoalNotImplied,
}

/// Closed enum naming which proof theory a [`VcProofCert`] belongs to.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcProofCertKind {
    FarkasLia,
    CongruenceClosure,
    IntervalBitmask,
}

/// Closed status enum for local fast-VC checks: structurally forbids `spec_verified` promotion.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalVcEvidenceStatus {
    LocalVcCheckedUnreplayed,
}

/// Honest local check receipt returned by [`verify_vc_proof_cert`].
///
/// Always carries `status == LocalVcCheckedUnreplayed`, `admitted_for_release == false`,
/// and `spec_verified == false`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalVcCheckReceipt {
    pub status: LocalVcEvidenceStatus,
    pub admitted_for_release: bool,
    pub spec_verified: bool,
    pub kind: VcProofCertKind,
    pub steps_checked: usize,
}

// --- Theory 1: Farkas-Lemma LIA ---

/// Closed mode enum for a Farkas-lemma linear combination certificate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FarkasMode {
    /// Proves `scale * (g . x) <= sum_k mult[k] * (a_k . x) <= sum_k mult[k] * b_k <= scale * goal_rhs`
    /// for positive integer `scale >= 1`.
    ImpliesGoal { scale: u64 },
    /// Proves `0 <= sum_k mult[k] * (a_k . x) <= sum_k mult[k] * b_k < 0`, establishing
    /// unsatisfiability of the hypotheses (vacuous implication of any goal).
    HypothesesUnsat,
}

/// Compact `#![no_std]` Farkas-lemma LIA proof certificate over `num_vars` 64-bit variables.
///
/// `hyp_coeffs` is a row-major `num_hyps x num_vars` matrix (`hyp_coeffs[k * num_vars + j]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FarkasLiaCert<'a> {
    pub num_vars: usize,
    pub hyp_coeffs: &'a [i64],
    pub hyp_rhs: &'a [i128],
    pub goal_coeffs: &'a [i64],
    pub goal_rhs: i128,
    pub multipliers: &'a [u64],
    pub mode: FarkasMode,
}

// --- Theory 2: Congruence Closure ---

/// Unary operators supported in congruence-closure term DAGs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcUnaryOp {
    BitNot,
    NegWrap,
    Uninterp(u16),
}

/// Binary operators supported in congruence-closure term DAGs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcBinOp {
    AddWrap,
    SubWrap,
    MulWrap,
    BitAnd,
    BitOr,
    BitXor,
    Uninterp(u16),
}

/// Single node in a DAG-ordered congruence-closure term table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcTerm {
    Var { var_idx: u16 },
    Const { value: u64 },
    Unary { op: CcUnaryOp, arg: u16 },
    Binary { op: CcBinOp, lhs: u16, rhs: u16 },
}

/// Justification rule for a single congruence-closure proof step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcStepRule {
    Refl,
    Hyp { hyp_idx: u16 },
    Symm { prev_step: u16 },
    Trans { left_step: u16, right_step: u16 },
    CongUnary { arg_step: u16 },
    CongBinary { lhs_step: u16, rhs_step: u16 },
    CommBinary,
    EvalConst,
}

/// Single derived equality step `lhs == rhs` justified by `rule`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CcProofStep {
    pub lhs: u16,
    pub rhs: u16,
    pub rule: CcStepRule,
}

/// Compact `#![no_std]` congruence-closure proof certificate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CcCert<'a> {
    pub num_vars: u16,
    pub terms: &'a [CcTerm],
    pub hyp_eqs: &'a [(u16, u16)],
    pub goal_lhs: u16,
    pub goal_rhs: u16,
    pub steps: &'a [CcProofStep],
}

// --- Theory 3: Interval & Bitmask Range Proofs ---

/// Sound 64-bit interval + known-bit abstract fact:
/// `lo <= v <= hi`, `(v & must_zero) == 0`, `(v & must_one) == must_one`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeFact {
    pub lo: u64,
    pub hi: u64,
    pub must_zero: u64,
    pub must_one: u64,
}

/// Single node in a DAG-ordered interval/bitmask expression table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeExpr {
    Var { var_idx: u16 },
    Const { value: u64 },
    Add { lhs: u16, rhs: u16 },
    Sub { lhs: u16, rhs: u16 },
    BitAnd { lhs: u16, rhs: u16 },
    BitOr { lhs: u16, rhs: u16 },
    BitXor { lhs: u16, rhs: u16 },
    ShrConst { arg: u16, shift: u8 },
    ShlConst { arg: u16, shift: u8 },
}

/// Hypothesis assigning a [`RangeFact`] to input variable `var_idx`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeHyp {
    pub var_idx: u16,
    pub fact: RangeFact,
}

/// Justification rule for a single interval/bitmask proof step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeStepRule {
    Hyp { hyp_idx: u16 },
    ConstVal,
    Weaken { prev_step: u16 },
    AddNoOverflow { lhs_step: u16, rhs_step: u16, align_bits: u8 },
    SubNoUnderflow { lhs_step: u16, rhs_step: u16 },
    BitAndRule { lhs_step: u16, rhs_step: u16 },
    BitOrRule { lhs_step: u16, rhs_step: u16 },
    BitXorRule { lhs_step: u16, rhs_step: u16 },
    ShrConstRule { arg_step: u16 },
    ShlConstRule { arg_step: u16 },
}

/// Single derived range/bitmask fact for `expr_id` justified by `rule`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeProofStep {
    pub expr_id: u16,
    pub fact: RangeFact,
    pub rule: RangeStepRule,
}

/// Compact `#![no_std]` interval & bitmask proof certificate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntervalBitmaskCert<'a> {
    pub num_vars: u16,
    pub exprs: &'a [RangeExpr],
    pub hyps: &'a [RangeHyp],
    pub goal_expr_id: u16,
    pub goal_fact: RangeFact,
    pub steps: &'a [RangeProofStep],
}

/// Unified top-level `#![no_std]` VC proof certificate checked by [`verify_vc_proof_cert`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcProofCert<'a> {
    FarkasLia(FarkasLiaCert<'a>),
    CongruenceClosure(CcCert<'a>),
    IntervalBitmask(IntervalBitmaskCert<'a>),
}

// ============================================================================
// Verus Mathematical Specifications & Soundness Proofs
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

// --- Theory 1: Farkas-Lemma LIA Specifications & Proofs ---

/// Prefix dot product `sum_{0 <= j < len} coeffs[offset + j] * env[j]`.
pub open spec fn spec_eval_lin_prefix(
    coeffs: Seq<i64>,
    offset: int,
    env: Seq<u64>,
    len: int,
) -> int
    decreases len,
{
    if len <= 0 {
        0
    } else {
        spec_eval_lin_prefix(coeffs, offset, env, len - 1)
            + (coeffs[offset + len - 1] as int) * (env[len - 1] as int)
    }
}

/// Row dot product for hypothesis `row`: `sum_{0 <= j < num_vars} hyp_coeffs[row * num_vars + j] * env[j]`.
pub open spec fn spec_eval_hyp_row(
    hyp_coeffs: Seq<i64>,
    row: int,
    num_vars: int,
    env: Seq<u64>,
) -> int {
    spec_eval_lin_prefix(hyp_coeffs, row * num_vars, env, num_vars)
}

/// All LIA hypotheses hold at valuation `env`: `forall k, a_k . env <= b_k`.
pub open spec fn spec_farkas_hyps_hold(
    num_vars: int,
    hyp_coeffs: Seq<i64>,
    hyp_rhs: Seq<i128>,
    env: Seq<u64>,
) -> bool {
    env.len() == num_vars
        && hyp_coeffs.len() == hyp_rhs.len() * num_vars
        && forall|k: int| #![trigger hyp_rhs[k]]
            0 <= k < hyp_rhs.len() ==>
                spec_eval_hyp_row(hyp_coeffs, k, num_vars, env) <= (hyp_rhs[k] as int)
}

/// Goal LIA inequality holds at valuation `env`: `g . env <= goal_rhs`.
pub open spec fn spec_farkas_goal_holds(
    goal_coeffs: Seq<i64>,
    goal_rhs: i128,
    env: Seq<u64>,
) -> bool {
    env.len() == goal_coeffs.len()
        && spec_eval_lin_prefix(goal_coeffs, 0, env, goal_coeffs.len() as int) <= (goal_rhs as int)
}

/// Column weighted sum `sum_{0 <= k < k_len} mult[k] * hyp_coeffs[k * num_vars + col]`.
pub open spec fn spec_farkas_col_sum(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    col: int,
    k_len: int,
) -> int
    decreases k_len,
{
    if k_len <= 0 {
        0
    } else {
        spec_farkas_col_sum(hyp_coeffs, mult, num_vars, col, k_len - 1)
            + (mult[k_len - 1] as int) * (hyp_coeffs[(k_len - 1) * num_vars + col] as int)
    }
}

/// Weighted RHS sum `sum_{0 <= k < k_len} mult[k] * hyp_rhs[k]`.
pub open spec fn spec_farkas_rhs_sum(
    hyp_rhs: Seq<i128>,
    mult: Seq<u64>,
    k_len: int,
) -> int
    decreases k_len,
{
    if k_len <= 0 {
        0
    } else {
        spec_farkas_rhs_sum(hyp_rhs, mult, k_len - 1)
            + (mult[k_len - 1] as int) * (hyp_rhs[k_len - 1] as int)
    }
}

/// Row-first double sum `sum_{0 <= k < k_len} mult[k] * (sum_{0 <= j < j_len} hyp_coeffs[k * num_vars + j] * env[j])`.
pub open spec fn spec_farkas_row_first(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    env: Seq<u64>,
    k_len: int,
    j_len: int,
) -> int
    decreases k_len,
{
    if k_len <= 0 {
        0
    } else {
        spec_farkas_row_first(hyp_coeffs, mult, num_vars, env, k_len - 1, j_len)
            + (mult[k_len - 1] as int) * spec_eval_lin_prefix(hyp_coeffs, (k_len - 1) * num_vars, env, j_len)
    }
}

/// Column-first double sum `sum_{0 <= j < j_len} (sum_{0 <= k < k_len} mult[k] * hyp_coeffs[k * num_vars + j]) * env[j]`.
pub open spec fn spec_farkas_col_first(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    env: Seq<u64>,
    k_len: int,
    j_len: int,
) -> int
    decreases j_len,
{
    if j_len <= 0 {
        0
    } else {
        spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len - 1)
            + spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j_len - 1, k_len) * (env[j_len - 1] as int)
    }
}

proof fn lemma_farkas_swap_step_k(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    env: Seq<u64>,
    k_len: int,
    j_len: int,
)
    requires
        k_len > 0,
        j_len >= 0,
    ensures
        spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len)
            == spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, k_len - 1, j_len)
                + (mult[k_len - 1] as int) * spec_eval_lin_prefix(hyp_coeffs, (k_len - 1) * num_vars, env, j_len),
    decreases j_len,
{
    if j_len > 0 {
        lemma_farkas_swap_step_k(hyp_coeffs, mult, num_vars, env, k_len, j_len - 1);
        let m = mult[k_len - 1] as int;
        let a = hyp_coeffs[(k_len - 1) * num_vars + (j_len - 1)] as int;
        let x = env[j_len - 1] as int;
        let prev_col = spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j_len - 1, k_len - 1);
        let prev_lin = spec_eval_lin_prefix(hyp_coeffs, (k_len - 1) * num_vars, env, j_len - 1);
        assert((prev_col + m * a) * x == prev_col * x + m * (a * x)) by (nonlinear_arith);
        assert(m * (prev_lin + a * x) == m * prev_lin + m * (a * x)) by (nonlinear_arith);
    }
}

proof fn lemma_farkas_swap_sums(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    env: Seq<u64>,
    k_len: int,
    j_len: int,
)
    requires
        k_len >= 0,
        j_len >= 0,
    ensures
        spec_farkas_row_first(hyp_coeffs, mult, num_vars, env, k_len, j_len)
            == spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len),
    decreases k_len,
{
    if k_len == 0 {
        lemma_farkas_col_first_zero(hyp_coeffs, mult, num_vars, env, j_len);
    } else {
        lemma_farkas_swap_sums(hyp_coeffs, mult, num_vars, env, k_len - 1, j_len);
        lemma_farkas_swap_step_k(hyp_coeffs, mult, num_vars, env, k_len, j_len);
    }
}

proof fn lemma_farkas_col_first_zero(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    env: Seq<u64>,
    j_len: int,
)
    requires
        j_len >= 0,
    ensures
        spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, 0, j_len) == 0,
    decreases j_len,
{
    if j_len > 0 {
        lemma_farkas_col_first_zero(hyp_coeffs, mult, num_vars, env, j_len - 1);
    }
}

proof fn lemma_farkas_row_upper(
    num_vars: int,
    hyp_coeffs: Seq<i64>,
    hyp_rhs: Seq<i128>,
    mult: Seq<u64>,
    env: Seq<u64>,
    k_len: int,
)
    requires
        0 <= k_len <= hyp_rhs.len(),
        mult.len() == hyp_rhs.len(),
        spec_farkas_hyps_hold(num_vars, hyp_coeffs, hyp_rhs, env),
    ensures
        spec_farkas_row_first(hyp_coeffs, mult, num_vars, env, k_len, num_vars)
            <= spec_farkas_rhs_sum(hyp_rhs, mult, k_len),
    decreases k_len,
{
    if k_len > 0 {
        lemma_farkas_row_upper(num_vars, hyp_coeffs, hyp_rhs, mult, env, k_len - 1);
        let k = k_len - 1;
        let lhs_k = spec_eval_hyp_row(hyp_coeffs, k, num_vars, env);
        let rhs_k = hyp_rhs[k] as int;
        let m_k = mult[k] as int;
        assert(lhs_k <= rhs_k);
        assert(m_k >= 0);
        assert(m_k * lhs_k <= m_k * rhs_k) by (nonlinear_arith)
            requires m_k >= 0, lhs_k <= rhs_k;
    }
}

proof fn lemma_farkas_col_lower_scaled(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    goal_coeffs: Seq<i64>,
    scale: int,
    num_vars: int,
    env: Seq<u64>,
    k_len: int,
    j_len: int,
)
    requires
        0 <= j_len <= num_vars,
        goal_coeffs.len() == num_vars,
        env.len() == num_vars,
        forall|j: int| #![trigger goal_coeffs[j]]
            0 <= j < j_len ==>
                spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j, k_len) >= scale * (goal_coeffs[j] as int),
    ensures
        spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len)
            >= scale * spec_eval_lin_prefix(goal_coeffs, 0, env, j_len),
    decreases j_len,
{
    if j_len > 0 {
        lemma_farkas_col_lower_scaled(hyp_coeffs, mult, goal_coeffs, scale, num_vars, env, k_len, j_len - 1);
        let j = j_len - 1;
        let c_j = spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j, k_len);
        let g_j = goal_coeffs[j] as int;
        let x_j = env[j] as int;
        let prev_g = spec_eval_lin_prefix(goal_coeffs, 0, env, j);
        assert(c_j >= scale * g_j);
        assert(x_j >= 0);
        assert(c_j * x_j >= (scale * g_j) * x_j) by (nonlinear_arith)
            requires c_j >= scale * g_j, x_j >= 0;
        assert(scale * (prev_g + g_j * x_j) == scale * prev_g + (scale * g_j) * x_j) by (nonlinear_arith);
    }
}

proof fn lemma_farkas_col_lower_nonneg(
    hyp_coeffs: Seq<i64>,
    mult: Seq<u64>,
    num_vars: int,
    env: Seq<u64>,
    k_len: int,
    j_len: int,
)
    requires
        0 <= j_len <= num_vars,
        env.len() == num_vars,
        forall|j: int| #![trigger spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j, k_len)]
            0 <= j < j_len ==>
                spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j, k_len) >= 0,
    ensures
        spec_farkas_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len) >= 0,
    decreases j_len,
{
    if j_len > 0 {
        lemma_farkas_col_lower_nonneg(hyp_coeffs, mult, num_vars, env, k_len, j_len - 1);
        let j = j_len - 1;
        let c_j = spec_farkas_col_sum(hyp_coeffs, mult, num_vars, j, k_len);
        let x_j = env[j] as int;
        assert(c_j >= 0 && x_j >= 0);
        assert(c_j * x_j >= 0) by (nonlinear_arith)
            requires c_j >= 0, x_j >= 0;
    }
}

// --- Theory 2: Congruence Closure Specifications ---

pub open spec fn spec_cc_terms_wf(num_vars: int, terms: Seq<CcTerm>) -> bool {
    forall|i: int| #![trigger terms[i]]
        0 <= i < terms.len() ==> match terms[i] {
            CcTerm::Var { var_idx } => (var_idx as int) < num_vars,
            CcTerm::Const { value: _ } => true,
            CcTerm::Unary { op: _, arg } => (arg as int) < i,
            CcTerm::Binary { op: _, lhs, rhs } => (lhs as int) < i && (rhs as int) < i,
        }
}

pub open spec fn spec_eval_cc_unary(op: CcUnaryOp, ufu: spec_fn(u16, u64) -> u64, v: u64) -> u64 {
    match op {
        CcUnaryOp::BitNot => !v,
        CcUnaryOp::NegWrap => 0u64.wrapping_sub(v),
        CcUnaryOp::Uninterp(tag) => ufu(tag, v),
    }
}

pub open spec fn spec_eval_cc_binary(
    op: CcBinOp,
    ufb: spec_fn(u16, u64, u64) -> u64,
    a: u64,
    b: u64,
) -> u64 {
    match op {
        CcBinOp::AddWrap => a.wrapping_add(b),
        CcBinOp::SubWrap => a.wrapping_sub(b),
        CcBinOp::MulWrap => a.wrapping_mul(b),
        CcBinOp::BitAnd => a & b,
        CcBinOp::BitOr => a | b,
        CcBinOp::BitXor => a ^ b,
        CcBinOp::Uninterp(tag) => ufb(tag, a, b),
    }
}

pub open spec fn spec_cc_bin_is_comm(op: CcBinOp) -> bool {
    match op {
        CcBinOp::AddWrap
        | CcBinOp::MulWrap
        | CcBinOp::BitAnd
        | CcBinOp::BitOr
        | CcBinOp::BitXor => true,
        CcBinOp::SubWrap | CcBinOp::Uninterp(_) => false,
    }
}

pub open spec fn spec_eval_cc_term(
    terms: Seq<CcTerm>,
    env: Seq<u64>,
    ufu: spec_fn(u16, u64) -> u64,
    ufb: spec_fn(u16, u64, u64) -> u64,
    tid: int,
) -> u64
    decreases tid,
{
    if tid < 0 || tid >= terms.len() {
        0u64
    } else {
        match terms[tid] {
            CcTerm::Var { var_idx } => {
                if (var_idx as int) < env.len() { env[var_idx as int] } else { 0u64 }
            },
            CcTerm::Const { value } => value,
            CcTerm::Unary { op, arg } => {
                if (arg as int) < tid {
                    spec_eval_cc_unary(op, ufu, spec_eval_cc_term(terms, env, ufu, ufb, arg as int))
                } else {
                    0u64
                }
            },
            CcTerm::Binary { op, lhs, rhs } => {
                if (lhs as int) < tid && (rhs as int) < tid {
                    let lv = spec_eval_cc_term(terms, env, ufu, ufb, lhs as int);
                    let rv = spec_eval_cc_term(terms, env, ufu, ufb, rhs as int);
                    spec_eval_cc_binary(op, ufb, lv, rv)
                } else {
                    0u64
                }
            },
        }
    }
}

pub open spec fn spec_cc_hyps_hold(
    num_vars: int,
    terms: Seq<CcTerm>,
    hyp_eqs: Seq<(u16, u16)>,
    env: Seq<u64>,
    ufu: spec_fn(u16, u64) -> u64,
    ufb: spec_fn(u16, u64, u64) -> u64,
) -> bool {
    env.len() == num_vars
        && forall|h: int| #![trigger hyp_eqs[h]]
            0 <= h < hyp_eqs.len() ==>
                spec_eval_cc_term(terms, env, ufu, ufb, hyp_eqs[h].0 as int)
                    == spec_eval_cc_term(terms, env, ufu, ufb, hyp_eqs[h].1 as int)
}

proof fn lemma_eval_cc_unary(
    terms: Seq<CcTerm>,
    env: Seq<u64>,
    ufu: spec_fn(u16, u64) -> u64,
    ufb: spec_fn(u16, u64, u64) -> u64,
    tid: int,
    op: CcUnaryOp,
    arg: u16,
)
    requires
        0 <= tid < terms.len(),
        terms[tid] == (CcTerm::Unary { op, arg }),
        (arg as int) < tid,
    ensures
        spec_eval_cc_term(terms, env, ufu, ufb, tid)
            == spec_eval_cc_unary(op, ufu, spec_eval_cc_term(terms, env, ufu, ufb, arg as int)),
{
}

proof fn lemma_eval_cc_binary(
    terms: Seq<CcTerm>,
    env: Seq<u64>,
    ufu: spec_fn(u16, u64) -> u64,
    ufb: spec_fn(u16, u64, u64) -> u64,
    tid: int,
    op: CcBinOp,
    lhs: u16,
    rhs: u16,
)
    requires
        0 <= tid < terms.len(),
        terms[tid] == (CcTerm::Binary { op, lhs, rhs }),
        (lhs as int) < tid && (rhs as int) < tid,
    ensures
        spec_eval_cc_term(terms, env, ufu, ufb, tid)
            == spec_eval_cc_binary(
                op,
                ufb,
                spec_eval_cc_term(terms, env, ufu, ufb, lhs as int),
                spec_eval_cc_term(terms, env, ufu, ufb, rhs as int),
            ),
{
}

proof fn lemma_eval_cc_const(
    terms: Seq<CcTerm>,
    env: Seq<u64>,
    ufu: spec_fn(u16, u64) -> u64,
    ufb: spec_fn(u16, u64, u64) -> u64,
    tid: int,
    value: u64,
)
    requires
        0 <= tid < terms.len(),
        terms[tid] == (CcTerm::Const { value }),
    ensures
        spec_eval_cc_term(terms, env, ufu, ufb, tid) == value,
{
}

proof fn lemma_cc_bin_comm(op: CcBinOp, ufb: spec_fn(u16, u64, u64) -> u64, a: u64, b: u64)
    requires
        spec_cc_bin_is_comm(op),
    ensures
        spec_eval_cc_binary(op, ufb, a, b) == spec_eval_cc_binary(op, ufb, b, a),
{
    match op {
        CcBinOp::AddWrap => {
            assert((a as int) + (b as int) == (b as int) + (a as int));
        },
        CcBinOp::MulWrap => {
            assert((a as int) * (b as int) == (b as int) * (a as int)) by (nonlinear_arith);
        },
        CcBinOp::BitAnd => {
            assert((a & b) == (b & a)) by (bit_vector);
        },
        CcBinOp::BitOr => {
            assert((a | b) == (b | a)) by (bit_vector);
        },
        CcBinOp::BitXor => {
            assert((a ^ b) == (b ^ a)) by (bit_vector);
        },
        CcBinOp::SubWrap | CcBinOp::Uninterp(_) => {},
    }
}

// --- Theory 3: Interval & Bitmask Specifications & Bit-Vector Lemmas ---

pub open spec fn spec_range_fact_wf(f: RangeFact) -> bool {
    f.lo <= f.hi && (f.must_zero & f.must_one) == 0u64
}

pub open spec fn spec_val_satisfies_range(v: u64, f: RangeFact) -> bool {
    f.lo <= v
        && v <= f.hi
        && (v & f.must_zero) == 0u64
        && (v & f.must_one) == f.must_one
}

pub open spec fn spec_range_implies(strong: RangeFact, weak: RangeFact) -> bool {
    weak.lo <= strong.lo
        && strong.hi <= weak.hi
        && (weak.must_zero & strong.must_zero) == weak.must_zero
        && (weak.must_one & strong.must_one) == weak.must_one
}

pub open spec fn spec_range_exprs_wf(num_vars: int, exprs: Seq<RangeExpr>) -> bool {
    forall|i: int| #![trigger exprs[i]]
        0 <= i < exprs.len() ==> match exprs[i] {
            RangeExpr::Var { var_idx } => (var_idx as int) < num_vars,
            RangeExpr::Const { value: _ } => true,
            RangeExpr::Add { lhs, rhs }
            | RangeExpr::Sub { lhs, rhs }
            | RangeExpr::BitAnd { lhs, rhs }
            | RangeExpr::BitOr { lhs, rhs }
            | RangeExpr::BitXor { lhs, rhs } => (lhs as int) < i && (rhs as int) < i,
            RangeExpr::ShrConst { arg, shift }
            | RangeExpr::ShlConst { arg, shift } => (arg as int) < i && shift < 64u8,
        }
}

pub open spec fn spec_eval_range_expr(exprs: Seq<RangeExpr>, env: Seq<u64>, eid: int) -> u64
    decreases eid,
{
    if eid < 0 || eid >= exprs.len() {
        0u64
    } else {
        match exprs[eid] {
            RangeExpr::Var { var_idx } => {
                if (var_idx as int) < env.len() { env[var_idx as int] } else { 0u64 }
            },
            RangeExpr::Const { value } => value,
            RangeExpr::Add { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_range_expr(exprs, env, lhs as int)
                        .wrapping_add(spec_eval_range_expr(exprs, env, rhs as int))
                } else { 0u64 }
            },
            RangeExpr::Sub { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_range_expr(exprs, env, lhs as int)
                        .wrapping_sub(spec_eval_range_expr(exprs, env, rhs as int))
                } else { 0u64 }
            },
            RangeExpr::BitAnd { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_range_expr(exprs, env, lhs as int)
                        & spec_eval_range_expr(exprs, env, rhs as int)
                } else { 0u64 }
            },
            RangeExpr::BitOr { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_range_expr(exprs, env, lhs as int)
                        | spec_eval_range_expr(exprs, env, rhs as int)
                } else { 0u64 }
            },
            RangeExpr::BitXor { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_range_expr(exprs, env, lhs as int)
                        ^ spec_eval_range_expr(exprs, env, rhs as int)
                } else { 0u64 }
            },
            RangeExpr::ShrConst { arg, shift } => {
                if (arg as int) < eid && shift < 64u8 {
                    spec_eval_range_expr(exprs, env, arg as int) >> (shift as u64)
                } else { 0u64 }
            },
            RangeExpr::ShlConst { arg, shift } => {
                if (arg as int) < eid && shift < 64u8 {
                    spec_eval_range_expr(exprs, env, arg as int) << (shift as u64)
                } else { 0u64 }
            },
        }
    }
}

pub open spec fn spec_range_hyps_hold(num_vars: int, hyps: Seq<RangeHyp>, env: Seq<u64>) -> bool {
    env.len() == num_vars
        && forall|h: int| #![trigger hyps[h]]
            0 <= h < hyps.len() ==>
                (hyps[h].var_idx as int) < env.len()
                    && spec_val_satisfies_range(env[hyps[h].var_idx as int], hyps[h].fact)
}

pub open spec fn spec_align_mask(bits: u8) -> u64 {
    if bits == 0u8 || bits >= 64u8 {
        0u64
    } else {
        (1u64 << (bits as u64)).wrapping_sub(1u64)
    }
}

pub open spec fn spec_shr_upper_zero_mask(shift: u8) -> u64 {
    if shift == 0u8 || shift >= 64u8 {
        0u64
    } else {
        !(u64::MAX >> (shift as u64))
    }
}

pub open spec fn spec_shl_lower_zero_mask(shift: u8) -> u64 {
    if shift == 0u8 || shift >= 64u8 {
        0u64
    } else {
        (1u64 << (shift as u64)).wrapping_sub(1u64)
    }
}

proof fn lemma_range_weaken_sound(v: u64, strong: RangeFact, weak: RangeFact)
    requires
        spec_val_satisfies_range(v, strong),
        spec_range_implies(strong, weak),
    ensures
        spec_val_satisfies_range(v, weak),
{
    let smz = strong.must_zero;
    let wmz = weak.must_zero;
    let smo = strong.must_one;
    let wmo = weak.must_one;
    assert((v & wmz) == 0u64) by (bit_vector)
        requires (v & smz) == 0u64, (wmz & smz) == wmz;
    assert((v & wmo) == wmo) by (bit_vector)
        requires (v & smo) == smo, (wmo & smo) == wmo;
}

proof fn lemma_range_const_sound(c: u64)
    ensures
        spec_val_satisfies_range(c, RangeFact { lo: c, hi: c, must_zero: !c, must_one: c }),
{
    assert((c & !c) == 0u64 && (c & c) == c) by (bit_vector);
}

proof fn lemma_range_add_sound(
    a: u64,
    b: u64,
    fa: RangeFact,
    fb: RangeFact,
    align_bits: u8,
)
    requires
        spec_val_satisfies_range(a, fa),
        spec_val_satisfies_range(b, fb),
        (fa.hi as u128) + (fb.hi as u128) <= u64::MAX as u128,
        align_bits < 64u8,
        (fa.must_zero & spec_align_mask(align_bits)) == spec_align_mask(align_bits),
        (fb.must_zero & spec_align_mask(align_bits)) == spec_align_mask(align_bits),
    ensures
        spec_val_satisfies_range(
            a.wrapping_add(b),
            RangeFact {
                lo: (fa.lo + fb.lo) as u64,
                hi: (fa.hi + fb.hi) as u64,
                must_zero: spec_align_mask(align_bits),
                must_one: 0u64,
            },
        ),
{
    let sum: u64 = a.wrapping_add(b);
    assert(sum == add(a, b));
    assert((sum & 0u64) == 0u64) by (bit_vector);
    if align_bits > 0u8 {
        let s: u64 = align_bits as u64;
        assert((1u64 << s) >= 1u64) by (bit_vector)
            requires 0u64 < s < 64u64;
        let m: u64 = sub(1u64 << s, 1u64);
        assert(m == spec_align_mask(align_bits));
        let fa_mz = fa.must_zero;
        let fb_mz = fb.must_zero;
        assert((a & m) == 0u64) by (bit_vector)
            requires (a & fa_mz) == 0u64, (fa_mz & m) == m;
        assert((b & m) == 0u64) by (bit_vector)
            requires (b & fb_mz) == 0u64, (fb_mz & m) == m;
        assert((add(a, b) & m) == 0u64) by (bit_vector)
            requires
                0u64 < s < 64u64,
                m == sub(1u64 << s, 1u64),
                (a & m) == 0u64,
                (b & m) == 0u64;
    }
}

proof fn lemma_range_sub_sound(a: u64, b: u64, fa: RangeFact, fb: RangeFact)
    requires
        spec_val_satisfies_range(a, fa),
        spec_val_satisfies_range(b, fb),
        fa.lo >= fb.hi,
    ensures
        spec_val_satisfies_range(
            a.wrapping_sub(b),
            RangeFact {
                lo: (fa.lo - fb.hi) as u64,
                hi: (fa.hi - fb.lo) as u64,
                must_zero: 0u64,
                must_one: 0u64,
            },
        ),
{
    let diff = a.wrapping_sub(b);
    assert(diff == (a - b) as u64);
    assert((diff & 0u64) == 0u64) by (bit_vector);
}

proof fn lemma_range_bitand_sound(a: u64, b: u64, fa: RangeFact, fb: RangeFact)
    requires
        spec_val_satisfies_range(a, fa),
        spec_val_satisfies_range(b, fb),
    ensures
        spec_val_satisfies_range(
            a & b,
            RangeFact {
                lo: fa.must_one & fb.must_one,
                hi: {
                    let mz = fa.must_zero | fb.must_zero;
                    let m1 = if fa.hi <= fb.hi { fa.hi } else { fb.hi };
                    let cap = !mz;
                    if m1 <= cap { m1 } else { cap }
                },
                must_zero: fa.must_zero | fb.must_zero,
                must_one: fa.must_one & fb.must_one,
            },
        ),
{
    let v = a & b;
    let fa_mz = fa.must_zero;
    let fb_mz = fb.must_zero;
    let fa_mo = fa.must_one;
    let fb_mo = fb.must_one;
    let mz = fa_mz | fb_mz;
    let mo = fa_mo & fb_mo;
    assert((v & mz) == 0u64) by (bit_vector)
        requires v == (a & b), mz == (fa_mz | fb_mz),
            (a & fa_mz) == 0u64, (b & fb_mz) == 0u64;
    assert((v & mo) == mo) by (bit_vector)
        requires v == (a & b), mo == (fa_mo & fb_mo),
            (a & fa_mo) == fa_mo, (b & fb_mo) == fb_mo;
    assert(mo <= v) by (bit_vector)
        requires (v & mo) == mo;
    assert(v <= a && v <= b) by (bit_vector)
        requires v == (a & b);
    assert(v <= !mz) by (bit_vector)
        requires (v & mz) == 0u64;
}

proof fn lemma_range_bitor_sound(a: u64, b: u64, fa: RangeFact, fb: RangeFact)
    requires
        spec_val_satisfies_range(a, fa),
        spec_val_satisfies_range(b, fb),
    ensures
        spec_val_satisfies_range(
            a | b,
            RangeFact {
                lo: {
                    let mo = fa.must_one | fb.must_one;
                    let m1 = if fa.lo >= fb.lo { fa.lo } else { fb.lo };
                    if m1 >= mo { m1 } else { mo }
                },
                hi: !(fa.must_zero & fb.must_zero),
                must_zero: fa.must_zero & fb.must_zero,
                must_one: fa.must_one | fb.must_one,
            },
        ),
{
    let v = a | b;
    let fa_mz = fa.must_zero;
    let fb_mz = fb.must_zero;
    let fa_mo = fa.must_one;
    let fb_mo = fb.must_one;
    let mz = fa_mz & fb_mz;
    let mo = fa_mo | fb_mo;
    assert((v & mz) == 0u64) by (bit_vector)
        requires v == (a | b), mz == (fa_mz & fb_mz),
            (a & fa_mz) == 0u64, (b & fb_mz) == 0u64;
    assert((v & mo) == mo) by (bit_vector)
        requires v == (a | b), mo == (fa_mo | fb_mo),
            (a & fa_mo) == fa_mo, (b & fb_mo) == fb_mo;
    assert(a <= v && b <= v) by (bit_vector)
        requires v == (a | b);
    assert(mo <= v) by (bit_vector)
        requires (v & mo) == mo;
    assert(v <= !mz) by (bit_vector)
        requires (v & mz) == 0u64;
}

proof fn lemma_range_bitxor_sound(a: u64, b: u64, fa: RangeFact, fb: RangeFact)
    requires
        spec_val_satisfies_range(a, fa),
        spec_val_satisfies_range(b, fb),
    ensures
        spec_val_satisfies_range(
            a ^ b,
            RangeFact {
                lo: (fa.must_zero & fb.must_one) | (fa.must_one & fb.must_zero),
                hi: !((fa.must_zero & fb.must_zero) | (fa.must_one & fb.must_one)),
                must_zero: (fa.must_zero & fb.must_zero) | (fa.must_one & fb.must_one),
                must_one: (fa.must_zero & fb.must_one) | (fa.must_one & fb.must_zero),
            },
        ),
{
    let v = a ^ b;
    let fa_mz = fa.must_zero;
    let fb_mz = fb.must_zero;
    let fa_mo = fa.must_one;
    let fb_mo = fb.must_one;
    let mz = (fa_mz & fb_mz) | (fa_mo & fb_mo);
    let mo = (fa_mz & fb_mo) | (fa_mo & fb_mz);
    assert((v & mz) == 0u64) by (bit_vector)
        requires v == (a ^ b),
            mz == ((fa_mz & fb_mz) | (fa_mo & fb_mo)),
            (a & fa_mz) == 0u64, (b & fb_mz) == 0u64,
            (a & fa_mo) == fa_mo, (b & fb_mo) == fb_mo;
    assert((v & mo) == mo) by (bit_vector)
        requires v == (a ^ b),
            mo == ((fa_mz & fb_mo) | (fa_mo & fb_mz)),
            (a & fa_mz) == 0u64, (b & fb_mz) == 0u64,
            (a & fa_mo) == fa_mo, (b & fb_mo) == fb_mo;
    assert(mo <= v && v <= !mz) by (bit_vector)
        requires (v & mz) == 0u64, (v & mo) == mo;
}

proof fn lemma_range_shr_sound(a: u64, fa: RangeFact, shift: u8)
    requires
        spec_val_satisfies_range(a, fa),
        shift < 64u8,
    ensures
        spec_val_satisfies_range(
            a >> (shift as u64),
            RangeFact {
                lo: fa.lo >> (shift as u64),
                hi: fa.hi >> (shift as u64),
                must_zero: (fa.must_zero >> (shift as u64)) | spec_shr_upper_zero_mask(shift),
                must_one: fa.must_one >> (shift as u64),
            },
        ),
{
    let s = shift as u64;
    let v = a >> s;
    let fa_lo = fa.lo;
    let fa_hi = fa.hi;
    let fa_mz = fa.must_zero;
    let fa_mo = fa.must_one;
    let hi_zero = if shift == 0u8 { 0u64 } else { !(u64::MAX >> s) };
    let mz = (fa_mz >> s) | hi_zero;
    let mo = fa_mo >> s;
    assert((fa_lo >> s) <= v && v <= (fa_hi >> s)) by (bit_vector)
        requires s < 64u64, fa_lo <= a <= fa_hi, v == (a >> s);
    if shift == 0u8 {
        assert((v & mz) == 0u64) by (bit_vector)
            requires s == 0u64, (a & fa_mz) == 0u64, v == (a >> s), mz == ((fa_mz >> s) | 0u64);
    } else {
        assert((v & mz) == 0u64) by (bit_vector)
            requires 0u64 < s < 64u64,
                (a & fa_mz) == 0u64,
                v == (a >> s),
                hi_zero == !(0xffff_ffff_ffff_ffffu64 >> s),
                mz == ((fa_mz >> s) | hi_zero);
    }
    assert((v & mo) == mo) by (bit_vector)
        requires s < 64u64, (a & fa_mo) == fa_mo, v == (a >> s), mo == (fa_mo >> s);
}

proof fn lemma_range_shl_sound(a: u64, fa: RangeFact, shift: u8)
    requires
        spec_val_satisfies_range(a, fa),
        shift < 64u8,
        fa.hi <= (u64::MAX >> (shift as u64)),
    ensures
        spec_val_satisfies_range(
            a << (shift as u64),
            RangeFact {
                lo: fa.lo << (shift as u64),
                hi: fa.hi << (shift as u64),
                must_zero: (fa.must_zero << (shift as u64)) | spec_shl_lower_zero_mask(shift),
                must_one: fa.must_one << (shift as u64),
            },
        ),
{
    let s = shift as u64;
    let v = a << s;
    let fa_lo = fa.lo;
    let fa_hi = fa.hi;
    let fa_mz = fa.must_zero;
    let fa_mo = fa.must_one;
    let lo_zero = if shift == 0u8 { 0u64 } else { sub(1u64 << s, 1u64) };
    if shift > 0u8 {
        assert((1u64 << s) >= 1u64) by (bit_vector)
            requires 0u64 < s < 64u64;
    }
    assert(lo_zero == spec_shl_lower_zero_mask(shift));
    let mz = (fa_mz << s) | lo_zero;
    let mo = fa_mo << s;
    assert((fa_lo << s) <= v && v <= (fa_hi << s)) by (bit_vector)
        requires s < 64u64,
            fa_lo <= a <= fa_hi,
            fa_hi <= (0xffff_ffff_ffff_ffffu64 >> s),
            v == (a << s);
    if shift == 0u8 {
        assert((v & mz) == 0u64) by (bit_vector)
            requires s == 0u64, (a & fa_mz) == 0u64, v == (a << s), mz == ((fa_mz << s) | 0u64);
    } else {
        assert((v & mz) == 0u64) by (bit_vector)
            requires 0u64 < s < 64u64,
                (a & fa_mz) == 0u64,
                v == (a << s),
                lo_zero == sub(1u64 << s, 1u64),
                mz == ((fa_mz << s) | lo_zero);
    }
    assert((v & mo) == mo) by (bit_vector)
        requires s < 64u64, (a & fa_mo) == fa_mo, v == (a << s), mo == (fa_mo << s);
}

} // verus!

// ============================================================================
// Executable Verus-Verified Proof Checkers
// ============================================================================

/// Honest local-evidence release gate: unlifted local VC checks can NEVER mint `spec_verified`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures !res,
))]
pub fn local_vc_receipt_permits_spec_verified(receipt: LocalVcCheckReceipt) -> bool {
    let _ = receipt.status;
    let _ = receipt.admitted_for_release;
    let _ = receipt.spec_verified;
    let _ = receipt.kind;
    let _ = receipt.steps_checked;
    false
}

/// Verus-verified Farkas-lemma LIA proof-certificate checker (`r[FASTVC-CHECKER-01]`).
///
/// Soundness theorem proved in Verus:
/// If `verify_farkas_lia_cert(cert)` returns `Ok(receipt)`, then for EVERY 64-bit
/// valuation `env: [u64; cert.num_vars]` satisfying all linear hypotheses, the linear
/// goal holds universally (`spec_farkas_goal_holds`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::FarkasLia
                && cert.num_vars == cert.goal_coeffs@.len()
                && cert.hyp_coeffs@.len() == cert.hyp_rhs@.len() * cert.num_vars
                && cert.multipliers@.len() == cert.hyp_rhs@.len()
                && forall|env: Seq<u64>|
                    #![trigger spec_farkas_hyps_hold(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)]
                    env.len() == cert.num_vars
                        && spec_farkas_hyps_hold(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)
                        ==> spec_farkas_goal_holds(cert.goal_coeffs@, cert.goal_rhs, env)
            },
            Err(_) => true,
        },
))]
pub fn verify_farkas_lia_cert(cert: &FarkasLiaCert<'_>) -> Result<LocalVcCheckReceipt, VcCertError> {
    let num_vars = cert.num_vars;
    let num_hyps = cert.hyp_rhs.len();
    if cert.goal_coeffs.len() != num_vars || cert.multipliers.len() != num_hyps {
        return Err(VcCertError::DimensionMismatch);
    }
    let expected_matrix_len = match num_hyps.checked_mul(num_vars) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    if cert.hyp_coeffs.len() != expected_matrix_len {
        return Err(VcCertError::DimensionMismatch);
    }

    let (is_unsat, scale) = match cert.mode {
        FarkasMode::ImpliesGoal { scale } => {
            if scale == 0u64 {
                return Err(VcCertError::ZeroScale);
            }
            (false, scale)
        }
        FarkasMode::HypothesesUnsat => (true, 0u64),
    };
    let scale_i128: i128 = scale as i128;

    // 1. Verify every variable column `j`: `sum_k mult[k] * A[k, j] >= target_j`
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars == cert.goal_coeffs@.len(),
            num_hyps == cert.hyp_rhs@.len(),
            cert.multipliers@.len() == num_hyps,
            expected_matrix_len == num_hyps * num_vars,
            cert.hyp_coeffs@.len() == expected_matrix_len,
            is_unsat == matches!(cert.mode, FarkasMode::HypothesesUnsat),
            !is_unsat ==> (scale >= 1 && scale_i128 == scale as i128),
            0 <= j <= num_vars,
            !is_unsat ==> forall|col: int| #![trigger cert.goal_coeffs@[col]]
                0 <= col < j ==>
                    spec_farkas_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, col, num_hyps as int)
                        >= (scale as int) * (cert.goal_coeffs@[col] as int),
            is_unsat ==> forall|col: int| #![trigger spec_farkas_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, col, num_hyps as int)]
                0 <= col < j ==>
                    spec_farkas_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, col, num_hyps as int) >= 0,
        decreases num_vars - j,
    ))]
    while j < num_vars {
        let mut col_acc: i128 = 0;
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_vars == cert.goal_coeffs@.len(),
                num_hyps == cert.hyp_rhs@.len(),
                cert.multipliers@.len() == num_hyps,
                expected_matrix_len == num_hyps * num_vars,
                cert.hyp_coeffs@.len() == expected_matrix_len,
                0 <= j < num_vars,
                0 <= k <= num_hyps,
                col_acc as int == spec_farkas_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, j as int, k as int),
            decreases num_hyps - k,
        ))]
        while k < num_hyps {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((k as int) * (num_vars as int) + (j as int) < (num_hyps as int) * (num_vars as int))
                    by (nonlinear_arith)
                    requires 0 <= (k as int) < (num_hyps as int), 0 <= (j as int) < (num_vars as int);
            }
            let idx = k * num_vars + j;
            let m_i128 = cert.multipliers[k] as i128;
            let a_i128 = cert.hyp_coeffs[idx] as i128;
            let prod = match m_i128.checked_mul(a_i128) {
                Some(v) => v,
                None => return Err(VcCertError::ArithmeticOverflow),
            };
            col_acc = match col_acc.checked_add(prod) {
                Some(v) => v,
                None => return Err(VcCertError::ArithmeticOverflow),
            };
            k += 1;
        }
        if is_unsat {
            if col_acc < 0 {
                return Err(VcCertError::FarkasCoeffNotDominated);
            }
        } else {
            let g_i128 = cert.goal_coeffs[j] as i128;
            let target_j = match scale_i128.checked_mul(g_i128) {
                Some(v) => v,
                None => return Err(VcCertError::ArithmeticOverflow),
            };
            if col_acc < target_j {
                return Err(VcCertError::FarkasCoeffNotDominated);
            }
        }
        j += 1;
    }

    // 2. Compute combined RHS `sum_k mult[k] * hyp_rhs[k]`
    let mut rhs_acc: i128 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_hyps == cert.hyp_rhs@.len(),
            cert.multipliers@.len() == num_hyps,
            0 <= k <= num_hyps,
            rhs_acc as int == spec_farkas_rhs_sum(cert.hyp_rhs@, cert.multipliers@, k as int),
        decreases num_hyps - k,
    ))]
    while k < num_hyps {
        let m_i128 = cert.multipliers[k] as i128;
        let b_i128 = cert.hyp_rhs[k];
        let prod = match m_i128.checked_mul(b_i128) {
            Some(v) => v,
            None => return Err(VcCertError::ArithmeticOverflow),
        };
        rhs_acc = match rhs_acc.checked_add(prod) {
            Some(v) => v,
            None => return Err(VcCertError::ArithmeticOverflow),
        };
        k += 1;
    }

    if is_unsat {
        if rhs_acc >= 0 {
            return Err(VcCertError::FarkasUnsatNotStrictNegative);
        }
    } else {
        let target_rhs = match scale_i128.checked_mul(cert.goal_rhs) {
            Some(v) => v,
            None => return Err(VcCertError::ArithmeticOverflow),
        };
        if rhs_acc > target_rhs {
            return Err(VcCertError::FarkasRhsNotBounded);
        }
    }

    // 3. Universal soundness proof over all 64-bit valuations `env`
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|env: Seq<u64>|
            #![trigger spec_farkas_hyps_hold(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)]
            env.len() == cert.num_vars
                && spec_farkas_hyps_hold(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)
            implies spec_farkas_goal_holds(cert.goal_coeffs@, cert.goal_rhs, env)
        by {
            lemma_farkas_row_upper(
                num_vars as int,
                cert.hyp_coeffs@,
                cert.hyp_rhs@,
                cert.multipliers@,
                env,
                num_hyps as int,
            );
            lemma_farkas_swap_sums(
                cert.hyp_coeffs@,
                cert.multipliers@,
                num_vars as int,
                env,
                num_hyps as int,
                num_vars as int,
            );
            let comb = spec_farkas_col_first(
                cert.hyp_coeffs@,
                cert.multipliers@,
                num_vars as int,
                env,
                num_hyps as int,
                num_vars as int,
            );
            assert(comb <= rhs_acc as int);
            if is_unsat {
                lemma_farkas_col_lower_nonneg(
                    cert.hyp_coeffs@,
                    cert.multipliers@,
                    num_vars as int,
                    env,
                    num_hyps as int,
                    num_vars as int,
                );
                assert(0 <= comb);
                assert((rhs_acc as int) < 0);
                assert(false);
            } else {
                lemma_farkas_col_lower_scaled(
                    cert.hyp_coeffs@,
                    cert.multipliers@,
                    cert.goal_coeffs@,
                    scale as int,
                    num_vars as int,
                    env,
                    num_hyps as int,
                    num_vars as int,
                );
                let g_val = spec_eval_lin_prefix(cert.goal_coeffs@, 0, env, num_vars as int);
                let s = scale as int;
                let g_r = cert.goal_rhs as int;
                assert(s * g_val <= comb);
                assert(comb <= rhs_acc as int);
                assert((rhs_acc as int) <= s * g_r);
                assert(s * g_val <= s * g_r);
                assert(g_val <= g_r) by (nonlinear_arith)
                    requires s >= 1, s * g_val <= s * g_r;
            }
        };
    }

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::FarkasLia,
        steps_checked: num_hyps,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> a == b,
))]
fn cc_unary_op_eq(a: CcUnaryOp, b: CcUnaryOp) -> bool {
    match (a, b) {
        (CcUnaryOp::BitNot, CcUnaryOp::BitNot) => true,
        (CcUnaryOp::NegWrap, CcUnaryOp::NegWrap) => true,
        (CcUnaryOp::Uninterp(x), CcUnaryOp::Uninterp(y)) => x == y,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> a == b,
))]
fn cc_bin_op_eq(a: CcBinOp, b: CcBinOp) -> bool {
    match (a, b) {
        (CcBinOp::AddWrap, CcBinOp::AddWrap) => true,
        (CcBinOp::SubWrap, CcBinOp::SubWrap) => true,
        (CcBinOp::MulWrap, CcBinOp::MulWrap) => true,
        (CcBinOp::BitAnd, CcBinOp::BitAnd) => true,
        (CcBinOp::BitOr, CcBinOp::BitOr) => true,
        (CcBinOp::BitXor, CcBinOp::BitXor) => true,
        (CcBinOp::Uninterp(x), CcBinOp::Uninterp(y)) => x == y,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_cc_bin_is_comm(op),
))]
fn cc_bin_is_comm(op: CcBinOp) -> bool {
    match op {
        CcBinOp::AddWrap
        | CcBinOp::MulWrap
        | CcBinOp::BitAnd
        | CcBinOp::BitOr
        | CcBinOp::BitXor => true,
        CcBinOp::SubWrap | CcBinOp::Uninterp(_) => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(v) => forall|ufu: spec_fn(u16, u64) -> u64| v == spec_eval_cc_unary(op, ufu, a),
            None => true,
        },
))]
fn eval_cc_unary_concrete(op: CcUnaryOp, a: u64) -> Option<u64> {
    match op {
        CcUnaryOp::BitNot => Some(!a),
        CcUnaryOp::NegWrap => Some(0u64.wrapping_sub(a)),
        CcUnaryOp::Uninterp(_) => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(v) => forall|ufb: spec_fn(u16, u64, u64) -> u64| v == spec_eval_cc_binary(op, ufb, a, b),
            None => true,
        },
))]
fn eval_cc_binary_concrete(op: CcBinOp, a: u64, b: u64) -> Option<u64> {
    match op {
        CcBinOp::AddWrap => Some(a.wrapping_add(b)),
        CcBinOp::SubWrap => Some(a.wrapping_sub(b)),
        CcBinOp::MulWrap => Some(a.wrapping_mul(b)),
        CcBinOp::BitAnd => Some(a & b),
        CcBinOp::BitOr => Some(a | b),
        CcBinOp::BitXor => Some(a ^ b),
        CcBinOp::Uninterp(_) => None,
    }
}

/// Verus-verified Congruence-Closure (CC) proof-certificate checker (`r[FASTVC-CHECKER-01]`).
///
/// Soundness theorem proved in Verus:
/// If `verify_cc_cert(cert)` returns `Ok(receipt)`, then for EVERY 64-bit valuation `env`
/// and EVERY uninterpreted function model `(ufu, ufb)` satisfying `cert.hyp_eqs`,
/// `eval(goal_lhs) == eval(goal_rhs)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::CongruenceClosure
                && spec_cc_terms_wf(cert.num_vars as int, cert.terms@)
                && (cert.goal_lhs as usize) < cert.terms@.len()
                && (cert.goal_rhs as usize) < cert.terms@.len()
                && forall|env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                    #![trigger spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                    spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb) ==>
                        spec_eval_cc_term(cert.terms@, env, ufu, ufb, cert.goal_lhs as int)
                            == spec_eval_cc_term(cert.terms@, env, ufu, ufb, cert.goal_rhs as int)
            },
            Err(_) => true,
        },
))]
pub fn verify_cc_cert(cert: &CcCert<'_>) -> Result<LocalVcCheckReceipt, VcCertError> {
    let n_terms = cert.terms.len();
    let n_steps = cert.steps.len();
    if n_terms == 0 || n_steps == 0 {
        return Err(VcCertError::EmptyCertificate);
    }
    if (cert.goal_lhs as usize) >= n_terms || (cert.goal_rhs as usize) >= n_terms {
        return Err(VcCertError::InvalidTermRef);
    }

    // 1. Validate DAG term well-formedness (`arg < i`, `var_idx < num_vars`)
    let mut ti: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_terms == cert.terms@.len(),
            0 <= ti <= n_terms,
            forall|k: int| #![trigger cert.terms@[k]]
                0 <= k < ti ==> match cert.terms@[k] {
                    CcTerm::Var { var_idx } => (var_idx as int) < (cert.num_vars as int),
                    CcTerm::Const { value: _ } => true,
                    CcTerm::Unary { op: _, arg } => (arg as int) < k,
                    CcTerm::Binary { op: _, lhs, rhs } => (lhs as int) < k && (rhs as int) < k,
                },
        decreases n_terms - ti,
    ))]
    while ti < n_terms {
        match cert.terms[ti] {
            CcTerm::Var { var_idx } => {
                if var_idx >= cert.num_vars {
                    return Err(VcCertError::InvalidVarIndex);
                }
            }
            CcTerm::Const { value: _ } => {}
            CcTerm::Unary { op: _, arg } => {
                if (arg as usize) >= ti {
                    return Err(VcCertError::NonDagTermOrder);
                }
            }
            CcTerm::Binary { op: _, lhs, rhs } => {
                if (lhs as usize) >= ti || (rhs as usize) >= ti {
                    return Err(VcCertError::NonDagTermOrder);
                }
            }
        }
        ti += 1;
    }

    // 2. Verify each proof step in topological order
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_terms == cert.terms@.len(),
            n_steps == cert.steps@.len(),
            n_terms > 0,
            n_steps > 0,
            spec_cc_terms_wf(cert.num_vars as int, cert.terms@),
            0 <= si <= n_steps,
            forall|k: int, env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                #![trigger cert.steps@[k], spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                0 <= k < si && spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb) ==>
                    spec_eval_cc_term(cert.terms@, env, ufu, ufb, cert.steps@[k].lhs as int)
                        == spec_eval_cc_term(cert.terms@, env, ufu, ufb, cert.steps@[k].rhs as int),
        decreases n_steps - si,
    ))]
    while si < n_steps {
        let step = cert.steps[si];
        let lhs_id = step.lhs as usize;
        let rhs_id = step.rhs as usize;
        if lhs_id >= n_terms || rhs_id >= n_terms {
            return Err(VcCertError::InvalidTermRef);
        }
        match step.rule {
            CcStepRule::Refl => {
                if step.lhs != step.rhs {
                    return Err(VcCertError::CcRuleMismatch);
                }
            }
            CcStepRule::Hyp { hyp_idx } => {
                let h = hyp_idx as usize;
                if h >= cert.hyp_eqs.len() {
                    return Err(VcCertError::InvalidHypIndex);
                }
                let (hl, hr) = cert.hyp_eqs[h];
                if hl != step.lhs || hr != step.rhs {
                    return Err(VcCertError::CcRuleMismatch);
                }
            }
            CcStepRule::Symm { prev_step } => {
                let ps = prev_step as usize;
                if ps >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let prev = cert.steps[ps];
                if prev.lhs != step.rhs || prev.rhs != step.lhs {
                    return Err(VcCertError::CcRuleMismatch);
                }
            }
            CcStepRule::Trans { left_step, right_step } => {
                let ls = left_step as usize;
                let rs = right_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let p1 = cert.steps[ls];
                let p2 = cert.steps[rs];
                if p1.lhs != step.lhs || p1.rhs != p2.lhs || p2.rhs != step.rhs {
                    return Err(VcCertError::CcRuleMismatch);
                }
            }
            CcStepRule::CongUnary { arg_step } => {
                let as_idx = arg_step as usize;
                if as_idx >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pa = cert.steps[as_idx];
                match (cert.terms[lhs_id], cert.terms[rhs_id]) {
                    (CcTerm::Unary { op: op1, arg: a1 }, CcTerm::Unary { op: op2, arg: a2 }) => {
                        if !cc_unary_op_eq(op1, op2) || pa.lhs != a1 || pa.rhs != a2 {
                            return Err(VcCertError::CcRuleMismatch);
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(cert.steps@[as_idx as int] == pa);
                            assert(cert.terms@[lhs_id as int] == (CcTerm::Unary { op: op1, arg: a1 }));
                            assert(cert.terms@[rhs_id as int] == (CcTerm::Unary { op: op2, arg: a2 }));
                            assert forall|env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                                #![trigger spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                                spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)
                                implies spec_eval_cc_term(cert.terms@, env, ufu, ufb, lhs_id as int)
                                    == spec_eval_cc_term(cert.terms@, env, ufu, ufb, rhs_id as int)
                            by {
                                assert(cert.steps@[as_idx as int] == pa);
                                lemma_eval_cc_unary(cert.terms@, env, ufu, ufb, lhs_id as int, op1, a1);
                                lemma_eval_cc_unary(cert.terms@, env, ufu, ufb, rhs_id as int, op2, a2);
                            };
                        }
                    }
                    _ => return Err(VcCertError::CcRuleMismatch),
                }
            }
            CcStepRule::CongBinary { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                match (cert.terms[lhs_id], cert.terms[rhs_id]) {
                    (
                        CcTerm::Binary { op: op1, lhs: l1, rhs: r1 },
                        CcTerm::Binary { op: op2, lhs: l2, rhs: r2 },
                    ) => {
                        if !cc_bin_op_eq(op1, op2) || pl.lhs != l1 || pl.rhs != l2 || pr.lhs != r1 || pr.rhs != r2 {
                            return Err(VcCertError::CcRuleMismatch);
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(cert.steps@[ls as int] == pl);
                            assert(cert.steps@[rs as int] == pr);
                            assert(cert.terms@[lhs_id as int] == (CcTerm::Binary { op: op1, lhs: l1, rhs: r1 }));
                            assert(cert.terms@[rhs_id as int] == (CcTerm::Binary { op: op2, lhs: l2, rhs: r2 }));
                            assert forall|env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                                #![trigger spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                                spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)
                                implies spec_eval_cc_term(cert.terms@, env, ufu, ufb, lhs_id as int)
                                    == spec_eval_cc_term(cert.terms@, env, ufu, ufb, rhs_id as int)
                            by {
                                assert(cert.steps@[ls as int] == pl);
                                assert(cert.steps@[rs as int] == pr);
                                lemma_eval_cc_binary(cert.terms@, env, ufu, ufb, lhs_id as int, op1, l1, r1);
                                lemma_eval_cc_binary(cert.terms@, env, ufu, ufb, rhs_id as int, op2, l2, r2);
                            };
                        }
                    }
                    _ => return Err(VcCertError::CcRuleMismatch),
                }
            }
            CcStepRule::CommBinary => {
                match (cert.terms[lhs_id], cert.terms[rhs_id]) {
                    (
                        CcTerm::Binary { op: op1, lhs: l1, rhs: r1 },
                        CcTerm::Binary { op: op2, lhs: l2, rhs: r2 },
                    ) => {
                        if !cc_bin_op_eq(op1, op2) || !cc_bin_is_comm(op1) || l1 != r2 || r1 != l2 {
                            return Err(VcCertError::CcRuleMismatch);
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(cert.terms@[lhs_id as int] == (CcTerm::Binary { op: op1, lhs: l1, rhs: r1 }));
                            assert(cert.terms@[rhs_id as int] == (CcTerm::Binary { op: op2, lhs: l2, rhs: r2 }));
                            assert forall|env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                                #![trigger spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                                spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)
                                implies spec_eval_cc_term(cert.terms@, env, ufu, ufb, lhs_id as int)
                                    == spec_eval_cc_term(cert.terms@, env, ufu, ufb, rhs_id as int)
                            by {
                                lemma_eval_cc_binary(cert.terms@, env, ufu, ufb, lhs_id as int, op1, l1, r1);
                                lemma_eval_cc_binary(cert.terms@, env, ufu, ufb, rhs_id as int, op2, l2, r2);
                                let lv = spec_eval_cc_term(cert.terms@, env, ufu, ufb, l1 as int);
                                let rv = spec_eval_cc_term(cert.terms@, env, ufu, ufb, r1 as int);
                                lemma_cc_bin_comm(op1, ufb, lv, rv);
                            };
                        }
                    }
                    _ => return Err(VcCertError::CcRuleMismatch),
                }
            }
            CcStepRule::EvalConst => {
                let expected_val = match cert.terms[rhs_id] {
                    CcTerm::Const { value } => value,
                    _ => return Err(VcCertError::CcRuleMismatch),
                };
                match cert.terms[lhs_id] {
                    CcTerm::Unary { op, arg } => {
                        let a_val = match cert.terms[arg as usize] {
                            CcTerm::Const { value } => value,
                            _ => return Err(VcCertError::CcRuleMismatch),
                        };
                        match eval_cc_unary_concrete(op, a_val) {
                            Some(v) => {
                                if v != expected_val {
                                    return Err(VcCertError::CcRuleMismatch);
                                }
                            }
                            None => return Err(VcCertError::CcRuleMismatch),
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(cert.terms@[lhs_id as int] == (CcTerm::Unary { op, arg }));
                            assert(cert.terms@[arg as int] == (CcTerm::Const { value: a_val }));
                            assert(cert.terms@[rhs_id as int] == (CcTerm::Const { value: expected_val }));
                            assert forall|env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                                #![trigger spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                                spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)
                                implies spec_eval_cc_term(cert.terms@, env, ufu, ufb, lhs_id as int)
                                    == spec_eval_cc_term(cert.terms@, env, ufu, ufb, rhs_id as int)
                            by {
                                lemma_eval_cc_unary(cert.terms@, env, ufu, ufb, lhs_id as int, op, arg);
                                lemma_eval_cc_const(cert.terms@, env, ufu, ufb, arg as int, a_val);
                                lemma_eval_cc_const(cert.terms@, env, ufu, ufb, rhs_id as int, expected_val);
                            };
                        }
                    }
                    CcTerm::Binary { op, lhs, rhs } => {
                        let l_val = match cert.terms[lhs as usize] {
                            CcTerm::Const { value } => value,
                            _ => return Err(VcCertError::CcRuleMismatch),
                        };
                        let r_val = match cert.terms[rhs as usize] {
                            CcTerm::Const { value } => value,
                            _ => return Err(VcCertError::CcRuleMismatch),
                        };
                        match eval_cc_binary_concrete(op, l_val, r_val) {
                            Some(v) => {
                                if v != expected_val {
                                    return Err(VcCertError::CcRuleMismatch);
                                }
                            }
                            None => return Err(VcCertError::CcRuleMismatch),
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(cert.terms@[lhs_id as int] == (CcTerm::Binary { op, lhs, rhs }));
                            assert(cert.terms@[lhs as int] == (CcTerm::Const { value: l_val }));
                            assert(cert.terms@[rhs as int] == (CcTerm::Const { value: r_val }));
                            assert(cert.terms@[rhs_id as int] == (CcTerm::Const { value: expected_val }));
                            assert forall|env: Seq<u64>, ufu: spec_fn(u16, u64) -> u64, ufb: spec_fn(u16, u64, u64) -> u64|
                                #![trigger spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)]
                                spec_cc_hyps_hold(cert.num_vars as int, cert.terms@, cert.hyp_eqs@, env, ufu, ufb)
                                implies spec_eval_cc_term(cert.terms@, env, ufu, ufb, lhs_id as int)
                                    == spec_eval_cc_term(cert.terms@, env, ufu, ufb, rhs_id as int)
                            by {
                                lemma_eval_cc_binary(cert.terms@, env, ufu, ufb, lhs_id as int, op, lhs, rhs);
                                lemma_eval_cc_const(cert.terms@, env, ufu, ufb, lhs as int, l_val);
                                lemma_eval_cc_const(cert.terms@, env, ufu, ufb, rhs as int, r_val);
                                lemma_eval_cc_const(cert.terms@, env, ufu, ufb, rhs_id as int, expected_val);
                            };
                        }
                    }
                    _ => return Err(VcCertError::CcRuleMismatch),
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cert.steps@[si as int] == step);
        }
        si += 1;
    }

    let last = cert.steps[n_steps - 1];
    if last.lhs != cert.goal_lhs || last.rhs != cert.goal_rhs {
        return Err(VcCertError::CcGoalMismatch);
    }

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::CongruenceClosure,
        steps_checked: n_steps,
    })
}

// --- Theory 3: Interval & Bitmask Executable Checker ---

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_range_fact_wf(f),
))]
fn range_fact_is_wf(f: RangeFact) -> bool {
    f.lo <= f.hi && (f.must_zero & f.must_one) == 0u64
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_range_implies(strong, weak),
))]
fn range_fact_implies(strong: RangeFact, weak: RangeFact) -> bool {
    weak.lo <= strong.lo
        && strong.hi <= weak.hi
        && (weak.must_zero & strong.must_zero) == weak.must_zero
        && (weak.must_one & strong.must_one) == weak.must_one
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_align_mask(bits),
))]
fn align_mask_u64(bits: u8) -> u64 {
    if bits == 0u8 || bits >= 64u8 {
        0u64
    } else {
        (1u64 << (bits as u64)).wrapping_sub(1u64)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_shr_upper_zero_mask(shift),
))]
fn shr_upper_zero_mask_u64(shift: u8) -> u64 {
    if shift == 0u8 || shift >= 64u8 {
        0u64
    } else {
        !(u64::MAX >> (shift as u64))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_shl_lower_zero_mask(shift),
))]
fn shl_lower_zero_mask_u64(shift: u8) -> u64 {
    if shift == 0u8 || shift >= 64u8 {
        0u64
    } else {
        (1u64 << (shift as u64)).wrapping_sub(1u64)
    }
}

/// Verus-verified Interval & Bitmask proof-certificate checker (`r[FASTVC-CHECKER-01]`).
///
/// Soundness theorem proved in Verus:
/// If `verify_bitmask_interval_cert(cert)` returns `Ok(receipt)`, then for EVERY 64-bit
/// valuation `env: [u64; cert.num_vars]` satisfying all input [`RangeHyp`]s, the evaluated
/// `cert.goal_expr_id` satisfies `cert.goal_fact` (both interval `[lo, hi]` and known bits).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::IntervalBitmask
                && spec_range_exprs_wf(cert.num_vars as int, cert.exprs@)
                && (cert.goal_expr_id as usize) < cert.exprs@.len()
                && forall|env: Seq<u64>|
                    #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                    spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env) ==>
                        spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, cert.goal_expr_id as int),
                            cert.goal_fact,
                        )
            },
            Err(_) => true,
        },
))]
pub fn verify_bitmask_interval_cert(
    cert: &IntervalBitmaskCert<'_>,
) -> Result<LocalVcCheckReceipt, VcCertError> {
    let n_exprs = cert.exprs.len();
    let n_steps = cert.steps.len();
    if n_exprs == 0 || n_steps == 0 {
        return Err(VcCertError::EmptyCertificate);
    }
    if (cert.goal_expr_id as usize) >= n_exprs {
        return Err(VcCertError::InvalidTermRef);
    }
    if !range_fact_is_wf(cert.goal_fact) {
        return Err(VcCertError::InvalidRangeFact);
    }

    // 1. Validate DAG expression well-formedness
    let mut ei: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_exprs == cert.exprs@.len(),
            0 <= ei <= n_exprs,
            forall|k: int| #![trigger cert.exprs@[k]]
                0 <= k < ei ==> match cert.exprs@[k] {
                    RangeExpr::Var { var_idx } => (var_idx as int) < (cert.num_vars as int),
                    RangeExpr::Const { value: _ } => true,
                    RangeExpr::Add { lhs, rhs }
                    | RangeExpr::Sub { lhs, rhs }
                    | RangeExpr::BitAnd { lhs, rhs }
                    | RangeExpr::BitOr { lhs, rhs }
                    | RangeExpr::BitXor { lhs, rhs } => (lhs as int) < k && (rhs as int) < k,
                    RangeExpr::ShrConst { arg, shift }
                    | RangeExpr::ShlConst { arg, shift } => (arg as int) < k && shift < 64u8,
                },
        decreases n_exprs - ei,
    ))]
    while ei < n_exprs {
        match cert.exprs[ei] {
            RangeExpr::Var { var_idx } => {
                if var_idx >= cert.num_vars {
                    return Err(VcCertError::InvalidVarIndex);
                }
            }
            RangeExpr::Const { value: _ } => {}
            RangeExpr::Add { lhs, rhs }
            | RangeExpr::Sub { lhs, rhs }
            | RangeExpr::BitAnd { lhs, rhs }
            | RangeExpr::BitOr { lhs, rhs }
            | RangeExpr::BitXor { lhs, rhs } => {
                if (lhs as usize) >= ei || (rhs as usize) >= ei {
                    return Err(VcCertError::NonDagTermOrder);
                }
            }
            RangeExpr::ShrConst { arg, shift } | RangeExpr::ShlConst { arg, shift } => {
                if (arg as usize) >= ei {
                    return Err(VcCertError::NonDagTermOrder);
                }
                if shift >= 64u8 {
                    return Err(VcCertError::RangeShiftOutOfBounds);
                }
            }
        }
        ei += 1;
    }

    // 2. Verify each interval/bitmask derivation step in topological order
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_exprs == cert.exprs@.len(),
            n_steps == cert.steps@.len(),
            n_exprs > 0,
            n_steps > 0,
            spec_range_exprs_wf(cert.num_vars as int, cert.exprs@),
            0 <= si <= n_steps,
            forall|k: int| #![trigger cert.steps@[k]]
                0 <= k < si ==> spec_range_fact_wf(cert.steps@[k].fact),
            forall|k: int, env: Seq<u64>|
                #![trigger cert.steps@[k], spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                0 <= k < si && spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env) ==>
                    spec_val_satisfies_range(
                        spec_eval_range_expr(cert.exprs@, env, cert.steps@[k].expr_id as int),
                        cert.steps@[k].fact,
                    ),
        decreases n_steps - si,
    ))]
    while si < n_steps {
        let step = cert.steps[si];
        let eid = step.expr_id as usize;
        if eid >= n_exprs {
            return Err(VcCertError::InvalidTermRef);
        }
        if !range_fact_is_wf(step.fact) {
            return Err(VcCertError::InvalidRangeFact);
        }
        match step.rule {
            RangeStepRule::Hyp { hyp_idx } => {
                let h = hyp_idx as usize;
                if h >= cert.hyps.len() {
                    return Err(VcCertError::InvalidHypIndex);
                }
                let hyp = cert.hyps[h];
                match cert.exprs[eid] {
                    RangeExpr::Var { var_idx } => {
                        if var_idx != hyp.var_idx {
                            return Err(VcCertError::RangeRuleMismatch);
                        }
                        if !range_fact_implies(hyp.fact, step.fact) {
                            return Err(VcCertError::RangeRuleMismatch);
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert forall|env: Seq<u64>|
                                #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                                spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                                implies spec_val_satisfies_range(
                                    spec_eval_range_expr(cert.exprs@, env, eid as int),
                                    step.fact,
                                )
                            by {
                                let v = env[var_idx as int];
                                lemma_range_weaken_sound(v, hyp.fact, step.fact);
                            };
                        }
                    }
                    _ => return Err(VcCertError::RangeRuleMismatch),
                }
            }
            RangeStepRule::ConstVal => {
                let c = match cert.exprs[eid] {
                    RangeExpr::Const { value } => value,
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                let exact = RangeFact {
                    lo: c,
                    hi: c,
                    must_zero: !c,
                    must_one: c,
                };
                if !range_fact_implies(exact, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_range_const_sound(c);
                    lemma_range_weaken_sound(c, exact, step.fact);
                }
            }
            RangeStepRule::Weaken { prev_step } => {
                let ps = prev_step as usize;
                if ps >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let prev = cert.steps[ps];
                if prev.expr_id != step.expr_id || !range_fact_implies(prev.fact, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let v = spec_eval_range_expr(cert.exprs@, env, eid as int);
                        lemma_range_weaken_sound(v, prev.fact, step.fact);
                    };
                }
            }
            RangeStepRule::AddNoOverflow { lhs_step, rhs_step, align_bits } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                if align_bits >= 64u8 {
                    return Err(VcCertError::RangeShiftOutOfBounds);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    RangeExpr::Add { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                let hi_sum = match pl.fact.hi.checked_add(pr.fact.hi) {
                    Some(v) => v,
                    None => return Err(VcCertError::RangeAddOverflow),
                };
                let lo_sum = match pl.fact.lo.checked_add(pr.fact.lo) {
                    Some(v) => v,
                    None => return Err(VcCertError::RangeAddOverflow),
                };
                let amask = align_mask_u64(align_bits);
                if (pl.fact.must_zero & amask) != amask || (pr.fact.must_zero & amask) != amask {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                let derived = RangeFact {
                    lo: lo_sum,
                    hi: hi_sum,
                    must_zero: amask,
                    must_one: 0u64,
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_range_expr(cert.exprs@, env, r_id as int);
                        lemma_range_add_sound(a, b, pl.fact, pr.fact, align_bits);
                        lemma_range_weaken_sound(a.wrapping_add(b), derived, step.fact);
                    };
                }
            }
            RangeStepRule::SubNoUnderflow { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    RangeExpr::Sub { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                if pl.fact.lo < pr.fact.hi {
                    return Err(VcCertError::RangeSubUnderflow);
                }
                let derived = RangeFact {
                    lo: pl.fact.lo - pr.fact.hi,
                    hi: pl.fact.hi - pr.fact.lo,
                    must_zero: 0u64,
                    must_one: 0u64,
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_range_expr(cert.exprs@, env, r_id as int);
                        lemma_range_sub_sound(a, b, pl.fact, pr.fact);
                        lemma_range_weaken_sound(a.wrapping_sub(b), derived, step.fact);
                    };
                }
            }
            RangeStepRule::BitAndRule { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    RangeExpr::BitAnd { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                let mz = pl.fact.must_zero | pr.fact.must_zero;
                let mo = pl.fact.must_one & pr.fact.must_one;
                let m1 = if pl.fact.hi <= pr.fact.hi { pl.fact.hi } else { pr.fact.hi };
                let cap = !mz;
                let hi = if m1 <= cap { m1 } else { cap };
                let derived = RangeFact {
                    lo: mo,
                    hi,
                    must_zero: mz,
                    must_one: mo,
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_range_expr(cert.exprs@, env, r_id as int);
                        lemma_range_bitand_sound(a, b, pl.fact, pr.fact);
                        lemma_range_weaken_sound(a & b, derived, step.fact);
                    };
                }
            }
            RangeStepRule::BitOrRule { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    RangeExpr::BitOr { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                let mz = pl.fact.must_zero & pr.fact.must_zero;
                let mo = pl.fact.must_one | pr.fact.must_one;
                let m1 = if pl.fact.lo >= pr.fact.lo { pl.fact.lo } else { pr.fact.lo };
                let lo = if m1 >= mo { m1 } else { mo };
                let derived = RangeFact {
                    lo,
                    hi: !mz,
                    must_zero: mz,
                    must_one: mo,
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_range_expr(cert.exprs@, env, r_id as int);
                        lemma_range_bitor_sound(a, b, pl.fact, pr.fact);
                        lemma_range_weaken_sound(a | b, derived, step.fact);
                    };
                }
            }
            RangeStepRule::BitXorRule { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    RangeExpr::BitXor { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                let mz = (pl.fact.must_zero & pr.fact.must_zero) | (pl.fact.must_one & pr.fact.must_one);
                let mo = (pl.fact.must_zero & pr.fact.must_one) | (pl.fact.must_one & pr.fact.must_zero);
                let derived = RangeFact {
                    lo: mo,
                    hi: !mz,
                    must_zero: mz,
                    must_one: mo,
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_range_expr(cert.exprs@, env, r_id as int);
                        lemma_range_bitxor_sound(a, b, pl.fact, pr.fact);
                        lemma_range_weaken_sound(a ^ b, derived, step.fact);
                    };
                }
            }
            RangeStepRule::ShrConstRule { arg_step } => {
                let as_idx = arg_step as usize;
                if as_idx >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pa = cert.steps[as_idx];
                let (arg_id, shift) = match cert.exprs[eid] {
                    RangeExpr::ShrConst { arg, shift } => (arg, shift),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pa.expr_id != arg_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                let derived = RangeFact {
                    lo: pa.fact.lo >> (shift as u64),
                    hi: pa.fact.hi >> (shift as u64),
                    must_zero: (pa.fact.must_zero >> (shift as u64)) | shr_upper_zero_mask_u64(shift),
                    must_one: pa.fact.must_one >> (shift as u64),
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, arg_id as int);
                        lemma_range_shr_sound(a, pa.fact, shift);
                        lemma_range_weaken_sound(a >> (shift as u64), derived, step.fact);
                    };
                }
            }
            RangeStepRule::ShlConstRule { arg_step } => {
                let as_idx = arg_step as usize;
                if as_idx >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pa = cert.steps[as_idx];
                let (arg_id, shift) = match cert.exprs[eid] {
                    RangeExpr::ShlConst { arg, shift } => (arg, shift),
                    _ => return Err(VcCertError::RangeRuleMismatch),
                };
                if pa.expr_id != arg_id {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                if pa.fact.hi > (u64::MAX >> (shift as u64)) {
                    return Err(VcCertError::RangeShlOverflow);
                }
                let derived = RangeFact {
                    lo: pa.fact.lo << (shift as u64),
                    hi: pa.fact.hi << (shift as u64),
                    must_zero: (pa.fact.must_zero << (shift as u64)) | shl_lower_zero_mask_u64(shift),
                    must_one: pa.fact.must_one << (shift as u64),
                };
                if !range_fact_implies(derived, step.fact) {
                    return Err(VcCertError::RangeRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_val_satisfies_range(
                            spec_eval_range_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_range_expr(cert.exprs@, env, arg_id as int);
                        lemma_range_shl_sound(a, pa.fact, shift);
                        lemma_range_weaken_sound(a << (shift as u64), derived, step.fact);
                    };
                }
            }
        }
        si += 1;
    }

    let last = cert.steps[n_steps - 1];
    if last.expr_id != cert.goal_expr_id || !range_fact_implies(last.fact, cert.goal_fact) {
        return Err(VcCertError::RangeGoalNotImplied);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|env: Seq<u64>|
            #![trigger spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
            spec_range_hyps_hold(cert.num_vars as int, cert.hyps@, env)
            implies spec_val_satisfies_range(
                spec_eval_range_expr(cert.exprs@, env, cert.goal_expr_id as int),
                cert.goal_fact,
            )
        by {
            let v = spec_eval_range_expr(cert.exprs@, env, cert.goal_expr_id as int);
            assert(spec_val_satisfies_range(v, last.fact));
            lemma_range_weaken_sound(v, last.fact, cert.goal_fact);
        };
    }

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::IntervalBitmask,
        steps_checked: n_steps,
    })
}

/// Top-level unified `#![no_std]` fast VC proof-certificate dispatcher (`r[FASTVC-CHECKER-01]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
            },
            Err(_) => true,
        },
))]
pub fn verify_vc_proof_cert(cert: &VcProofCert<'_>) -> Result<LocalVcCheckReceipt, VcCertError> {
    match cert {
        VcProofCert::FarkasLia(c) => verify_farkas_lia_cert(c),
        VcProofCert::CongruenceClosure(c) => verify_cc_cert(c),
        VcProofCert::IntervalBitmask(c) => verify_bitmask_interval_cert(c),
    }
}
