//! Verus-verified `#![no_std]` Fast VC Proof-Object Checker Core (`r[FASTVC-CHECKER-01]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, zero `Deserialize` on
//! proof witnesses, and zero lint suppressions.
//!
//! Checks compact proof certificates (`VcProofCert`) across seven theories in `< 2 ms`:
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
//! 4. **General Signed/Non-Negative Farkas LIA** (`verify_lia_farkas_cert`): explicit signed
//!    multipliers checked non-negative (`mult[k] >= 0`) + checked exact `i128` linear
//!    combination proving `lhs <= rhs` over non-negative `u64` or arbitrary signed `i64`
//!    valuations without overflow.
//! 5. **64-Bit Bitvector Congruence / Mask-Equivalence** (`verify_bv_congruence_cert`):
//!    `(v & mask) == val` algebraic preservation over `not`/`and`/`or`/`xor`/`shl`/`shr` and
//!    low-bit modular wrapping addition (`AddLowBitsRule`), proved via Verus `bit_vector` lemmas.
//! 6. **Disjoint Memory Slice Framing** (`verify_slice_disjoint_frame_cert`): checked
//!    non-overflowing half-open slices `[base1, base1+len1) ∩ [base2, base2+len2) = ∅` plus
//!    contained sub-writes, proving writes to slice 1 preserve every byte of slice 2.
//! 7. **Inductive Loop-Invariant Triple** (`verify_loop_inv_induct_cert`): Base + Preservation +
//!    Fuel Non-Negativity + Strict Fuel Decrease + Exit Implication checked via bounded
//!    structured `LiaFarkasCert` sub-certificates, proving multi-step inductive postcondition
//!    and finite termination bound `steps <= V(s0) + 1`.
//! 8. **Honest Evidence Separation**: local `vc_cert_checker_core` acceptance ONLY emits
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
    NegativeFarkasMultiplier,
    BvInvalidMaskFact,
    BvRuleMismatch,
    BvShiftOutOfBounds,
    BvGoalNotImplied,
    SliceBoundsOverflow,
    SliceFrameOverlap,
    SubWriteOutOfBounds,
    LoopInvalidStructure,
    LoopBaseCertMismatch,
    LoopStepCertMismatch,
    LoopVariantNonNegMismatch,
    LoopVariantDecreaseMismatch,
    LoopExitCertMismatch,
}

/// Closed enum naming which proof theory a [`VcProofCert`] belongs to.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcProofCertKind {
    FarkasLia,
    CongruenceClosure,
    IntervalBitmask,
    LiaFarkas,
    BvCongruence,
    SliceDisjointFrame,
    LoopInvInduct,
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

// --- Theory 4: General Signed / Non-Negative Farkas LIA ---

/// Closed variable domain enum for [`LiaFarkasCert`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiaVarDomain {
    /// Non-negative integer valuations (`x_j >= 0`, covering all `u64` inputs).
    NonNegativeU64,
    /// Arbitrary signed integer valuations (`x_j in Z`, covering all `i64` inputs).
    SignedI64,
}

/// Compact `#![no_std]` Farkas positivity certificate with explicit signed multipliers
/// (so negative forged weights fail closed with [`VcCertError::NegativeFarkasMultiplier`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiaFarkasCert<'a> {
    pub num_vars: usize,
    pub hyp_coeffs: &'a [i64],
    pub hyp_rhs: &'a [i128],
    pub goal_coeffs: &'a [i64],
    pub goal_rhs: i128,
    pub multipliers: &'a [i64],
    pub scale: i64,
    pub domain: LiaVarDomain,
}

// --- Theory 5: 64-Bit Bitvector Congruence / Mask-Equivalence ---

/// 64-bit bitvector congruence / mask-equivalence fact:
/// `(v & mask) == val`, with well-formedness `(val & !mask) == 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvMaskFact {
    pub mask: u64,
    pub val: u64,
}

/// Single node in a DAG-ordered 64-bit bitvector congruence expression table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvCongExpr {
    Var { var_idx: u16 },
    Const { value: u64 },
    BitNot { arg: u16 },
    BitAnd { lhs: u16, rhs: u16 },
    BitOr { lhs: u16, rhs: u16 },
    BitXor { lhs: u16, rhs: u16 },
    ShlConst { arg: u16, shift: u8 },
    ShrConst { arg: u16, shift: u8 },
    AddWrap { lhs: u16, rhs: u16 },
}

/// Hypothesis assigning a [`BvMaskFact`] to input variable `var_idx`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvCongHyp {
    pub var_idx: u16,
    pub fact: BvMaskFact,
}

/// Justification rule for a single bitvector congruence proof step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvCongRule {
    Hyp { hyp_idx: u16 },
    ConstVal,
    Weaken { prev_step: u16 },
    BitNotRule { arg_step: u16 },
    BitAndRule { lhs_step: u16, rhs_step: u16 },
    BitOrRule { lhs_step: u16, rhs_step: u16 },
    BitXorRule { lhs_step: u16, rhs_step: u16 },
    ShlConstRule { arg_step: u16 },
    ShrConstRule { arg_step: u16 },
    AddLowBitsRule { lhs_step: u16, rhs_step: u16, low_bits: u8 },
}

/// Single derived bitvector congruence fact for `expr_id` justified by `rule`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvCongStep {
    pub expr_id: u16,
    pub fact: BvMaskFact,
    pub rule: BvCongRule,
}

/// Compact `#![no_std]` 64-bit bitvector congruence / mask-equivalence certificate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvCongruenceCert<'a> {
    pub num_vars: u16,
    pub exprs: &'a [BvCongExpr],
    pub hyps: &'a [BvCongHyp],
    pub goal_expr_id: u16,
    pub goal_fact: BvMaskFact,
    pub steps: &'a [BvCongStep],
}

// --- Theory 6: Disjoint Memory Slice Framing ---

/// Half-open byte slice window `[base, base + len)` in 64-bit address space.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SliceWindow {
    pub base: u64,
    pub len: u64,
}

/// Disjoint memory slice framing witness: checked non-overflowing
/// `[write_slice.base, write_slice.base + write_slice.len) ∩ [frame_slice.base, frame_slice.base + frame_slice.len) = ∅`,
/// plus checked containment of all `sub_writes` inside `write_slice`, proving writes to
/// `write_slice` (or any sub-write) preserve every byte of `frame_slice`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SliceDisjointFrameCert<'a> {
    pub write_slice: SliceWindow,
    pub frame_slice: SliceWindow,
    pub sub_writes: &'a [SliceWindow],
}

// --- Theory 7: Inductive Loop-Invariant Triple + Fuel Bound ---

/// Inductive loop-invariant triple witness (`Base + Preservation + Fuel + Exit`),
/// checked via bounded structured [`LiaFarkasCert`] sub-certificates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopInvInductCert<'a> {
    pub num_vars: usize,
    pub domain: LiaVarDomain,
    pub pre_coeffs: &'a [i64],
    pub pre_rhs: &'a [i128],
    pub inv_coeffs: &'a [i64],
    pub inv_rhs: &'a [i128],
    pub guard_coeffs: &'a [i64],
    pub guard_rhs: &'a [i128],
    pub not_guard_coeffs: &'a [i64],
    pub not_guard_rhs: &'a [i128],
    pub step_coeffs: &'a [i64],
    pub step_rhs: &'a [i128],
    pub variant_coeffs: &'a [i64],
    pub variant_const: i128,
    pub post_coeffs: &'a [i64],
    pub post_rhs: i128,
    pub base_certs: &'a [LiaFarkasCert<'a>],
    pub step_certs: &'a [LiaFarkasCert<'a>],
    pub variant_nonneg_cert: LiaFarkasCert<'a>,
    pub variant_decrease_cert: LiaFarkasCert<'a>,
    pub exit_cert: LiaFarkasCert<'a>,
}

/// Unified top-level `#![no_std]` VC proof certificate checked by [`verify_vc_proof_cert`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcProofCert<'a> {
    FarkasLia(FarkasLiaCert<'a>),
    CongruenceClosure(CcCert<'a>),
    IntervalBitmask(IntervalBitmaskCert<'a>),
    LiaFarkas(LiaFarkasCert<'a>),
    BvCongruence(BvCongruenceCert<'a>),
    SliceDisjointFrame(SliceDisjointFrameCert<'a>),
    LoopInvInduct(LoopInvInductCert<'a>),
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

// --- Theory 4: General Signed / Non-Negative Farkas LIA Specs & Proofs ---

pub open spec fn spec_lia_domain_ok(domain: LiaVarDomain, env: Seq<int>) -> bool {
    match domain {
        LiaVarDomain::NonNegativeU64 => forall|j: int| #![trigger env[j]]
            0 <= j < env.len() ==> env[j] >= 0,
        LiaVarDomain::SignedI64 => true,
    }
}

pub open spec fn spec_eval_int_prefix(
    coeffs: Seq<i64>,
    offset: int,
    env: Seq<int>,
    len: int,
) -> int
    decreases len,
{
    if len <= 0 {
        0
    } else {
        spec_eval_int_prefix(coeffs, offset, env, len - 1)
            + (coeffs[offset + len - 1] as int) * env[len - 1]
    }
}

pub open spec fn spec_eval_int_row(
    coeffs: Seq<i64>,
    row: int,
    num_vars: int,
    env: Seq<int>,
) -> int {
    spec_eval_int_prefix(coeffs, row * num_vars, env, num_vars)
}

pub open spec fn spec_lia_sys_holds(
    num_vars: int,
    coeffs: Seq<i64>,
    rhs: Seq<i128>,
    env: Seq<int>,
) -> bool {
    env.len() == num_vars
        && coeffs.len() == rhs.len() * num_vars
        && forall|k: int| #![trigger rhs[k]]
            0 <= k < rhs.len() ==>
                spec_eval_int_row(coeffs, k, num_vars, env) <= (rhs[k] as int)
}

pub open spec fn spec_lia_goal_holds(
    goal_coeffs: Seq<i64>,
    goal_rhs: i128,
    env: Seq<int>,
) -> bool {
    env.len() == goal_coeffs.len()
        && spec_eval_int_prefix(goal_coeffs, 0, env, goal_coeffs.len() as int) <= (goal_rhs as int)
}

pub open spec fn spec_lia_col_sum(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    num_vars: int,
    col: int,
    k_len: int,
) -> int
    decreases k_len,
{
    if k_len <= 0 {
        0
    } else {
        spec_lia_col_sum(hyp_coeffs, mult, num_vars, col, k_len - 1)
            + (mult[k_len - 1] as int) * (hyp_coeffs[(k_len - 1) * num_vars + col] as int)
    }
}

pub open spec fn spec_lia_rhs_sum(
    hyp_rhs: Seq<i128>,
    mult: Seq<i64>,
    k_len: int,
) -> int
    decreases k_len,
{
    if k_len <= 0 {
        0
    } else {
        spec_lia_rhs_sum(hyp_rhs, mult, k_len - 1)
            + (mult[k_len - 1] as int) * (hyp_rhs[k_len - 1] as int)
    }
}

pub open spec fn spec_lia_row_first(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    num_vars: int,
    env: Seq<int>,
    k_len: int,
    j_len: int,
) -> int
    decreases k_len,
{
    if k_len <= 0 {
        0
    } else {
        spec_lia_row_first(hyp_coeffs, mult, num_vars, env, k_len - 1, j_len)
            + (mult[k_len - 1] as int)
                * spec_eval_int_prefix(hyp_coeffs, (k_len - 1) * num_vars, env, j_len)
    }
}

pub open spec fn spec_lia_col_first(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    num_vars: int,
    env: Seq<int>,
    k_len: int,
    j_len: int,
) -> int
    decreases j_len,
{
    if j_len <= 0 {
        0
    } else {
        spec_lia_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len - 1)
            + spec_lia_col_sum(hyp_coeffs, mult, num_vars, j_len - 1, k_len) * env[j_len - 1]
    }
}

proof fn lemma_lia_col_first_zero(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    num_vars: int,
    env: Seq<int>,
    j_len: int,
)
    requires
        j_len >= 0,
    ensures
        spec_lia_col_first(hyp_coeffs, mult, num_vars, env, 0, j_len) == 0,
    decreases j_len,
{
    if j_len > 0 {
        lemma_lia_col_first_zero(hyp_coeffs, mult, num_vars, env, j_len - 1);
    }
}

proof fn lemma_lia_swap_step_k(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    num_vars: int,
    env: Seq<int>,
    k_len: int,
    j_len: int,
)
    requires
        k_len > 0,
        j_len >= 0,
    ensures
        spec_lia_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len)
            == spec_lia_col_first(hyp_coeffs, mult, num_vars, env, k_len - 1, j_len)
                + (mult[k_len - 1] as int)
                    * spec_eval_int_prefix(hyp_coeffs, (k_len - 1) * num_vars, env, j_len),
    decreases j_len,
{
    if j_len > 0 {
        lemma_lia_swap_step_k(hyp_coeffs, mult, num_vars, env, k_len, j_len - 1);
        let m = mult[k_len - 1] as int;
        let a = hyp_coeffs[(k_len - 1) * num_vars + (j_len - 1)] as int;
        let x = env[j_len - 1];
        let prev_col = spec_lia_col_sum(hyp_coeffs, mult, num_vars, j_len - 1, k_len - 1);
        let prev_lin = spec_eval_int_prefix(hyp_coeffs, (k_len - 1) * num_vars, env, j_len - 1);
        assert((prev_col + m * a) * x == prev_col * x + m * (a * x)) by (nonlinear_arith);
        assert(m * (prev_lin + a * x) == m * prev_lin + m * (a * x)) by (nonlinear_arith);
    }
}

proof fn lemma_lia_swap_sums(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    num_vars: int,
    env: Seq<int>,
    k_len: int,
    j_len: int,
)
    requires
        k_len >= 0,
        j_len >= 0,
    ensures
        spec_lia_row_first(hyp_coeffs, mult, num_vars, env, k_len, j_len)
            == spec_lia_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len),
    decreases k_len,
{
    if k_len == 0 {
        lemma_lia_col_first_zero(hyp_coeffs, mult, num_vars, env, j_len);
    } else {
        lemma_lia_swap_sums(hyp_coeffs, mult, num_vars, env, k_len - 1, j_len);
        lemma_lia_swap_step_k(hyp_coeffs, mult, num_vars, env, k_len, j_len);
    }
}

proof fn lemma_lia_row_upper(
    num_vars: int,
    hyp_coeffs: Seq<i64>,
    hyp_rhs: Seq<i128>,
    mult: Seq<i64>,
    env: Seq<int>,
    k_len: int,
)
    requires
        0 <= k_len <= hyp_rhs.len(),
        mult.len() == hyp_rhs.len(),
        forall|k: int| #![trigger mult[k]] 0 <= k < mult.len() ==> mult[k] >= 0,
        spec_lia_sys_holds(num_vars, hyp_coeffs, hyp_rhs, env),
    ensures
        spec_lia_row_first(hyp_coeffs, mult, num_vars, env, k_len, num_vars)
            <= spec_lia_rhs_sum(hyp_rhs, mult, k_len),
    decreases k_len,
{
    if k_len > 0 {
        lemma_lia_row_upper(num_vars, hyp_coeffs, hyp_rhs, mult, env, k_len - 1);
        let k = k_len - 1;
        let lhs_k = spec_eval_int_row(hyp_coeffs, k, num_vars, env);
        let rhs_k = hyp_rhs[k] as int;
        let m_k = mult[k] as int;
        assert(lhs_k <= rhs_k);
        assert(m_k >= 0);
        assert(m_k * lhs_k <= m_k * rhs_k) by (nonlinear_arith)
            requires m_k >= 0, lhs_k <= rhs_k;
    }
}

proof fn lemma_lia_col_lower_scaled(
    hyp_coeffs: Seq<i64>,
    mult: Seq<i64>,
    goal_coeffs: Seq<i64>,
    scale: int,
    num_vars: int,
    domain: LiaVarDomain,
    env: Seq<int>,
    k_len: int,
    j_len: int,
)
    requires
        0 <= j_len <= num_vars,
        goal_coeffs.len() == num_vars,
        env.len() == num_vars,
        spec_lia_domain_ok(domain, env),
        forall|j: int| #![trigger goal_coeffs[j]]
            0 <= j < j_len ==> match domain {
                LiaVarDomain::NonNegativeU64 =>
                    spec_lia_col_sum(hyp_coeffs, mult, num_vars, j, k_len) >= scale * (goal_coeffs[j] as int),
                LiaVarDomain::SignedI64 =>
                    spec_lia_col_sum(hyp_coeffs, mult, num_vars, j, k_len) == scale * (goal_coeffs[j] as int),
            },
    ensures
        spec_lia_col_first(hyp_coeffs, mult, num_vars, env, k_len, j_len)
            >= scale * spec_eval_int_prefix(goal_coeffs, 0, env, j_len),
    decreases j_len,
{
    if j_len > 0 {
        lemma_lia_col_lower_scaled(
            hyp_coeffs, mult, goal_coeffs, scale, num_vars, domain, env, k_len, j_len - 1,
        );
        let j = j_len - 1;
        let c_j = spec_lia_col_sum(hyp_coeffs, mult, num_vars, j, k_len);
        let g_j = goal_coeffs[j] as int;
        let x_j = env[j];
        let prev_g = spec_eval_int_prefix(goal_coeffs, 0, env, j);
        match domain {
            LiaVarDomain::NonNegativeU64 => {
                assert(c_j >= scale * g_j);
                assert(x_j >= 0);
                assert(c_j * x_j >= (scale * g_j) * x_j) by (nonlinear_arith)
                    requires c_j >= scale * g_j, x_j >= 0;
            }
            LiaVarDomain::SignedI64 => {
                assert(c_j == scale * g_j);
                assert(c_j * x_j == (scale * g_j) * x_j) by (nonlinear_arith)
                    requires c_j == scale * g_j;
            }
        }
        assert(scale * (prev_g + g_j * x_j) == scale * prev_g + (scale * g_j) * x_j)
            by (nonlinear_arith);
    }
}

proof fn lemma_row_slice_in_bounds(row: int, total_rows: int, width: int)
    requires
        0 <= row < total_rows,
        width >= 0,
    ensures
        0 <= row * width,
        row * width + width <= total_rows * width,
{
    assert(0 <= row * width && row * width + width <= total_rows * width) by (nonlinear_arith)
        requires 0 <= row < total_rows, width >= 0;
}

proof fn lemma_eval_int_prefix_ext_aux(
    c1: Seq<i64>,
    off1: int,
    c2: Seq<i64>,
    off2: int,
    env1: Seq<int>,
    env2: Seq<int>,
    len: int,
    k: int,
)
    requires
        0 <= k <= len,
        0 <= off1 && off1 + len <= c1.len(),
        0 <= off2 && off2 + len <= c2.len(),
        len <= env1.len() && len <= env2.len(),
        forall|j: int| #![trigger c1[off1 + j]] 0 <= j < len ==> c1[off1 + j] == c2[off2 + j],
        forall|j: int| #![trigger env1[j]] 0 <= j < len ==> env1[j] == env2[j],
    ensures
        spec_eval_int_prefix(c1, off1, env1, k) == spec_eval_int_prefix(c2, off2, env2, k),
    decreases k,
{
    if k > 0 {
        lemma_eval_int_prefix_ext_aux(c1, off1, c2, off2, env1, env2, len, k - 1);
        assert(c1[off1 + (k - 1)] == c2[off2 + (k - 1)]);
        assert(env1[k - 1] == env2[k - 1]);
    }
}

proof fn lemma_eval_int_prefix_ext(
    c1: Seq<i64>,
    off1: int,
    c2: Seq<i64>,
    off2: int,
    env1: Seq<int>,
    env2: Seq<int>,
    len: int,
)
    requires
        0 <= len,
        0 <= off1 && off1 + len <= c1.len(),
        0 <= off2 && off2 + len <= c2.len(),
        len <= env1.len() && len <= env2.len(),
        forall|j: int| #![trigger c1[off1 + j]] 0 <= j < len ==> c1[off1 + j] == c2[off2 + j],
        forall|j: int| #![trigger env1[j]] 0 <= j < len ==> env1[j] == env2[j],
    ensures
        spec_eval_int_prefix(c1, off1, env1, len) == spec_eval_int_prefix(c2, off2, env2, len),
{
    lemma_eval_int_prefix_ext_aux(c1, off1, c2, off2, env1, env2, len, len);
}

proof fn lemma_eval_int_prefix_zero_tail(
    c: Seq<i64>,
    off: int,
    env: Seq<int>,
    base_len: int,
    total_len: int,
)
    requires
        0 <= base_len <= total_len,
        0 <= off && off + total_len <= c.len(),
        total_len <= env.len(),
        forall|j: int| #![trigger c[off + j]] base_len <= j < total_len ==> c[off + j] == 0i64,
    ensures
        spec_eval_int_prefix(c, off, env, total_len) == spec_eval_int_prefix(c, off, env, base_len),
    decreases total_len - base_len,
{
    if total_len > base_len {
        lemma_eval_int_prefix_zero_tail(c, off, env, base_len, total_len - 1);
    }
}

proof fn lemma_eval_int_prefix_split_concat(
    c: Seq<i64>,
    off: int,
    s0: Seq<int>,
    s1: Seq<int>,
    n: int,
    k: int,
)
    requires
        0 <= n,
        0 <= k <= n,
        s0.len() == n,
        s1.len() == n,
        0 <= off && off + n + k <= c.len(),
        forall|j: int| #![trigger c[off + j]] 0 <= j < n ==> c[off + j] == 0i64,
    ensures
        spec_eval_int_prefix(c, off, s0 + s1, n + k) == spec_eval_int_prefix(c, off + n, s1, k),
    decreases k,
{
    if k == 0 {
        lemma_eval_int_prefix_zero_tail(c, off, s0 + s1, 0, n);
    } else {
        lemma_eval_int_prefix_split_concat(c, off, s0, s1, n, k - 1);
        assert((s0 + s1)[n + k - 1] == s1[k - 1]);
    }
}

proof fn lemma_eval_int_prefix_neg(
    c: Seq<i64>,
    neg_c: Seq<i64>,
    env: Seq<int>,
    len: int,
)
    requires
        0 <= len <= c.len(),
        len <= neg_c.len(),
        len <= env.len(),
        forall|j: int| #![trigger c[j]] 0 <= j < len ==> (neg_c[j] as int) == -(c[j] as int),
    ensures
        spec_eval_int_prefix(neg_c, 0, env, len) == -spec_eval_int_prefix(c, 0, env, len),
    decreases len,
{
    if len > 0 {
        lemma_eval_int_prefix_neg(c, neg_c, env, len - 1);
        let a = c[len - 1] as int;
        let x = env[len - 1];
        assert((-a) * x == -(a * x)) by (nonlinear_arith);
    }
}

proof fn lemma_eval_int_prefix_diff_concat(
    goal_c: Seq<i64>,
    v_c: Seq<i64>,
    s0: Seq<int>,
    s1: Seq<int>,
    n: int,
    k: int,
)
    requires
        0 <= n,
        0 <= k <= n,
        s0.len() == n,
        s1.len() == n,
        v_c.len() == n,
        goal_c.len() == 2 * n,
        forall|j: int| #![trigger v_c[j]] 0 <= j < n ==> (goal_c[j] as int) == -(v_c[j] as int),
        forall|j: int| #![trigger v_c[j]] 0 <= j < n ==> goal_c[n + j] == v_c[j],
    ensures
        spec_eval_int_prefix(goal_c, 0, s0 + s1, n + k)
            == spec_eval_int_prefix(v_c, 0, s1, k) - spec_eval_int_prefix(v_c, 0, s0, n),
    decreases k,
{
    if k == 0 {
        lemma_eval_int_prefix_ext(goal_c, 0, goal_c, 0, s0 + s1, s0, n);
        lemma_eval_int_prefix_neg(v_c, goal_c, s0, n);
    } else {
        lemma_eval_int_prefix_diff_concat(goal_c, v_c, s0, s1, n, k - 1);
        assert((s0 + s1)[n + k - 1] == s1[k - 1]);
    }
}

// --- Theory 5: 64-Bit Bitvector Congruence Specifications & Bit-Vector Proofs ---

pub open spec fn spec_bv_mask_fact_wf(f: BvMaskFact) -> bool {
    (f.val & !f.mask) == 0u64
}

pub open spec fn spec_bv_satisfies_mask(v: u64, f: BvMaskFact) -> bool {
    (v & f.mask) == f.val
}

pub open spec fn spec_bv_mask_implies(strong: BvMaskFact, weak: BvMaskFact) -> bool {
    (weak.mask & strong.mask) == weak.mask && (strong.val & weak.mask) == weak.val
}

pub open spec fn spec_bv_low_bits_mask(bits: u8) -> u64 {
    if bits == 0u8 {
        0u64
    } else if bits >= 64u8 {
        u64::MAX
    } else {
        (1u64 << (bits as u64)).wrapping_sub(1u64)
    }
}

pub open spec fn spec_bv_exprs_wf(num_vars: int, exprs: Seq<BvCongExpr>) -> bool {
    forall|i: int| #![trigger exprs[i]]
        0 <= i < exprs.len() ==> match exprs[i] {
            BvCongExpr::Var { var_idx } => (var_idx as int) < num_vars,
            BvCongExpr::Const { value: _ } => true,
            BvCongExpr::BitNot { arg } => (arg as int) < i,
            BvCongExpr::BitAnd { lhs, rhs }
            | BvCongExpr::BitOr { lhs, rhs }
            | BvCongExpr::BitXor { lhs, rhs }
            | BvCongExpr::AddWrap { lhs, rhs } => (lhs as int) < i && (rhs as int) < i,
            BvCongExpr::ShlConst { arg, shift }
            | BvCongExpr::ShrConst { arg, shift } => (arg as int) < i && shift < 64u8,
        }
}

pub open spec fn spec_eval_bv_expr(exprs: Seq<BvCongExpr>, env: Seq<u64>, eid: int) -> u64
    decreases eid,
{
    if eid < 0 || eid >= exprs.len() {
        0u64
    } else {
        match exprs[eid] {
            BvCongExpr::Var { var_idx } => {
                if (var_idx as int) < env.len() { env[var_idx as int] } else { 0u64 }
            },
            BvCongExpr::Const { value } => value,
            BvCongExpr::BitNot { arg } => {
                if (arg as int) < eid { !spec_eval_bv_expr(exprs, env, arg as int) } else { 0u64 }
            },
            BvCongExpr::BitAnd { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_bv_expr(exprs, env, lhs as int) & spec_eval_bv_expr(exprs, env, rhs as int)
                } else { 0u64 }
            },
            BvCongExpr::BitOr { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_bv_expr(exprs, env, lhs as int) | spec_eval_bv_expr(exprs, env, rhs as int)
                } else { 0u64 }
            },
            BvCongExpr::BitXor { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_bv_expr(exprs, env, lhs as int) ^ spec_eval_bv_expr(exprs, env, rhs as int)
                } else { 0u64 }
            },
            BvCongExpr::ShlConst { arg, shift } => {
                if (arg as int) < eid && shift < 64u8 {
                    spec_eval_bv_expr(exprs, env, arg as int) << (shift as u64)
                } else { 0u64 }
            },
            BvCongExpr::ShrConst { arg, shift } => {
                if (arg as int) < eid && shift < 64u8 {
                    spec_eval_bv_expr(exprs, env, arg as int) >> (shift as u64)
                } else { 0u64 }
            },
            BvCongExpr::AddWrap { lhs, rhs } => {
                if (lhs as int) < eid && (rhs as int) < eid {
                    spec_eval_bv_expr(exprs, env, lhs as int)
                        .wrapping_add(spec_eval_bv_expr(exprs, env, rhs as int))
                } else { 0u64 }
            },
        }
    }
}

pub open spec fn spec_bv_hyps_hold(num_vars: int, hyps: Seq<BvCongHyp>, env: Seq<u64>) -> bool {
    env.len() == num_vars
        && forall|h: int| #![trigger hyps[h]]
            0 <= h < hyps.len() ==>
                (hyps[h].var_idx as int) < env.len()
                    && spec_bv_satisfies_mask(env[hyps[h].var_idx as int], hyps[h].fact)
}

proof fn lemma_bv_weaken_sound(v: u64, strong: BvMaskFact, weak: BvMaskFact)
    requires
        spec_bv_satisfies_mask(v, strong),
        spec_bv_mask_implies(strong, weak),
    ensures
        spec_bv_satisfies_mask(v, weak),
{
    let sm = strong.mask;
    let sv = strong.val;
    let wm = weak.mask;
    let wv = weak.val;
    assert((v & wm) == wv) by (bit_vector)
        requires (v & sm) == sv, (wm & sm) == wm, (sv & wm) == wv;
}

proof fn lemma_bv_const_sound(c: u64)
    ensures
        spec_bv_satisfies_mask(c, BvMaskFact { mask: u64::MAX, val: c }),
{
    assert((c & 0xffff_ffff_ffff_ffffu64) == c) by (bit_vector);
}

proof fn lemma_bv_not_sound(a: u64, fa: BvMaskFact)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_satisfies_mask(a, fa),
    ensures
        spec_bv_satisfies_mask(!a, BvMaskFact { mask: fa.mask, val: (!fa.val) & fa.mask }),
{
    let ma = fa.mask;
    let va = fa.val;
    assert(((!a) & ma) == ((!va) & ma)) by (bit_vector)
        requires (va & !ma) == 0u64, (a & ma) == va;
}

proof fn lemma_bv_and_sound(a: u64, b: u64, fa: BvMaskFact, fb: BvMaskFact)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_mask_fact_wf(fb),
        spec_bv_satisfies_mask(a, fa),
        spec_bv_satisfies_mask(b, fb),
    ensures
        spec_bv_satisfies_mask(
            a & b,
            BvMaskFact {
                mask: ((fa.mask & !fa.val) | (fb.mask & !fb.val)) | (fa.val & fb.val),
                val: fa.val & fb.val,
            },
        ),
{
    let ma = fa.mask;
    let va = fa.val;
    let mb = fb.mask;
    let vb = fb.val;
    let dm = ((ma & !va) | (mb & !vb)) | (va & vb);
    let dv = va & vb;
    assert(((a & b) & dm) == dv) by (bit_vector)
        requires
            (va & !ma) == 0u64,
            (vb & !mb) == 0u64,
            (a & ma) == va,
            (b & mb) == vb,
            dm == (((ma & !va) | (mb & !vb)) | (va & vb)),
            dv == (va & vb);
}

proof fn lemma_bv_or_sound(a: u64, b: u64, fa: BvMaskFact, fb: BvMaskFact)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_mask_fact_wf(fb),
        spec_bv_satisfies_mask(a, fa),
        spec_bv_satisfies_mask(b, fb),
    ensures
        spec_bv_satisfies_mask(
            a | b,
            BvMaskFact {
                mask: ((fa.mask & !fa.val) & (fb.mask & !fb.val)) | (fa.val | fb.val),
                val: fa.val | fb.val,
            },
        ),
{
    let ma = fa.mask;
    let va = fa.val;
    let mb = fb.mask;
    let vb = fb.val;
    let dm = ((ma & !va) & (mb & !vb)) | (va | vb);
    let dv = va | vb;
    assert(((a | b) & dm) == dv) by (bit_vector)
        requires
            (va & !ma) == 0u64,
            (vb & !mb) == 0u64,
            (a & ma) == va,
            (b & mb) == vb,
            dm == (((ma & !va) & (mb & !vb)) | (va | vb)),
            dv == (va | vb);
}

proof fn lemma_bv_xor_sound(a: u64, b: u64, fa: BvMaskFact, fb: BvMaskFact)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_mask_fact_wf(fb),
        spec_bv_satisfies_mask(a, fa),
        spec_bv_satisfies_mask(b, fb),
    ensures
        spec_bv_satisfies_mask(
            a ^ b,
            BvMaskFact {
                mask: fa.mask & fb.mask,
                val: (fa.val ^ fb.val) & (fa.mask & fb.mask),
            },
        ),
{
    let ma = fa.mask;
    let va = fa.val;
    let mb = fb.mask;
    let vb = fb.val;
    let dm = ma & mb;
    let dv = (va ^ vb) & dm;
    assert(((a ^ b) & dm) == dv) by (bit_vector)
        requires
            (va & !ma) == 0u64,
            (vb & !mb) == 0u64,
            (a & ma) == va,
            (b & mb) == vb,
            dm == (ma & mb),
            dv == ((va ^ vb) & dm);
}

proof fn lemma_bv_shl_sound(a: u64, fa: BvMaskFact, shift: u8)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_satisfies_mask(a, fa),
        shift < 64u8,
    ensures
        spec_bv_satisfies_mask(
            a << (shift as u64),
            BvMaskFact {
                mask: (fa.mask << (shift as u64)) | spec_shl_lower_zero_mask(shift),
                val: fa.val << (shift as u64),
            },
        ),
{
    let s = shift as u64;
    let ma = fa.mask;
    let va = fa.val;
    let lo_z = if shift == 0u8 { 0u64 } else { sub(1u64 << s, 1u64) };
    if shift > 0u8 {
        assert((1u64 << s) >= 1u64) by (bit_vector)
            requires 0u64 < s < 64u64;
    }
    assert(lo_z == spec_shl_lower_zero_mask(shift));
    if shift == 0u8 {
        assert(((a << s) & ((ma << s) | 0u64)) == (va << s)) by (bit_vector)
            requires s == 0u64, (va & !ma) == 0u64, (a & ma) == va;
    } else {
        assert(((a << s) & ((ma << s) | lo_z)) == (va << s)) by (bit_vector)
            requires
                0u64 < s < 64u64,
                lo_z == sub(1u64 << s, 1u64),
                (va & !ma) == 0u64,
                (a & ma) == va;
    }
}

proof fn lemma_bv_shr_sound(a: u64, fa: BvMaskFact, shift: u8)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_satisfies_mask(a, fa),
        shift < 64u8,
    ensures
        spec_bv_satisfies_mask(
            a >> (shift as u64),
            BvMaskFact {
                mask: (fa.mask >> (shift as u64)) | spec_shr_upper_zero_mask(shift),
                val: fa.val >> (shift as u64),
            },
        ),
{
    let s = shift as u64;
    let ma = fa.mask;
    let va = fa.val;
    let hi_z = if shift == 0u8 { 0u64 } else { !(0xffff_ffff_ffff_ffffu64 >> s) };
    assert(hi_z == spec_shr_upper_zero_mask(shift));
    if shift == 0u8 {
        assert(((a >> s) & ((ma >> s) | 0u64)) == (va >> s)) by (bit_vector)
            requires s == 0u64, (va & !ma) == 0u64, (a & ma) == va;
    } else {
        assert(((a >> s) & ((ma >> s) | hi_z)) == (va >> s)) by (bit_vector)
            requires
                0u64 < s < 64u64,
                hi_z == !(0xffff_ffff_ffff_ffffu64 >> s),
                (va & !ma) == 0u64,
                (a & ma) == va;
    }
}

proof fn lemma_wrapping_add_eq_bv_add(a: u64, b: u64)
    ensures
        a.wrapping_add(b) == add(a, b),
{
    let a128: u128 = a as u128;
    let b128: u128 = b as u128;
    let s128: u128 = add(a128, b128);
    assert(add(a, b) == (s128 & 0xffff_ffff_ffff_ffffu128) as u64) by (bit_vector)
        requires a128 == a as u128, b128 == b as u128, s128 == add(a128, b128);
    assert((s128 & 0xffff_ffff_ffff_ffffu128) == s128 % 0x1_0000_0000_0000_0000u128) by (bit_vector);
    assert(s128 as int == (a as int) + (b as int));
}

proof fn lemma_bv_add_low_bits_sound(
    a: u64,
    b: u64,
    fa: BvMaskFact,
    fb: BvMaskFact,
    low_bits: u8,
)
    requires
        spec_bv_mask_fact_wf(fa),
        spec_bv_mask_fact_wf(fb),
        spec_bv_satisfies_mask(a, fa),
        spec_bv_satisfies_mask(b, fb),
        low_bits <= 64u8,
        (fa.mask & spec_bv_low_bits_mask(low_bits)) == spec_bv_low_bits_mask(low_bits),
        (fb.mask & spec_bv_low_bits_mask(low_bits)) == spec_bv_low_bits_mask(low_bits),
    ensures
        spec_bv_satisfies_mask(
            a.wrapping_add(b),
            BvMaskFact {
                mask: spec_bv_low_bits_mask(low_bits),
                val: fa.val.wrapping_add(fb.val) & spec_bv_low_bits_mask(low_bits),
            },
        ),
{
    let ma = fa.mask;
    let va = fa.val;
    let mb = fb.mask;
    let vb = fb.val;
    lemma_wrapping_add_eq_bv_add(a, b);
    lemma_wrapping_add_eq_bv_add(va, vb);
    if low_bits == 0u8 {
        assert((add(a, b) & 0u64) == (add(va, vb) & 0u64)) by (bit_vector);
    } else if low_bits == 64u8 {
        assert(ma == 0xffff_ffff_ffff_ffffu64) by (bit_vector)
            requires (ma & 0xffff_ffff_ffff_ffffu64) == 0xffff_ffff_ffff_ffffu64;
        assert(mb == 0xffff_ffff_ffff_ffffu64) by (bit_vector)
            requires (mb & 0xffff_ffff_ffff_ffffu64) == 0xffff_ffff_ffff_ffffu64;
        assert(a == va && b == vb) by (bit_vector)
            requires (a & 0xffff_ffff_ffff_ffffu64) == va, (b & 0xffff_ffff_ffff_ffffu64) == vb;
        assert((add(a, b) & 0xffff_ffff_ffff_ffffu64) == (add(va, vb) & 0xffff_ffff_ffff_ffffu64))
            by (bit_vector)
            requires a == va, b == vb;
    } else {
        let s = low_bits as u64;
        assert((1u64 << s) >= 1u64) by (bit_vector)
            requires 0u64 < s < 64u64;
        let lm = sub(1u64 << s, 1u64);
        assert(lm == spec_bv_low_bits_mask(low_bits));
        assert((a & lm) == (va & lm)) by (bit_vector)
            requires (a & ma) == va, (ma & lm) == lm;
        assert((b & lm) == (vb & lm)) by (bit_vector)
            requires (b & mb) == vb, (mb & lm) == lm;
        assert((add(a, b) & lm) == (add(va, vb) & lm)) by (bit_vector)
            requires
                0u64 < s < 64u64,
                lm == sub(1u64 << s, 1u64),
                (a & lm) == (va & lm),
                (b & lm) == (vb & lm);
    }
}

// --- Theory 6: Disjoint Memory Slice Framing Specifications ---

pub open spec fn spec_slice_no_overflow(w: SliceWindow) -> bool {
    (w.base as int) + (w.len as int) <= (u64::MAX as int)
}

pub open spec fn spec_addr_in_slice(addr: u64, w: SliceWindow) -> bool {
    (w.base as int) <= (addr as int) && (addr as int) < (w.base as int) + (w.len as int)
}

pub open spec fn spec_writes_only_in_slice(
    mem0: spec_fn(u64) -> u8,
    mem1: spec_fn(u64) -> u8,
    w: SliceWindow,
) -> bool {
    forall|addr: u64| !spec_addr_in_slice(addr, w) ==> mem1(addr) == mem0(addr)
}

pub open spec fn spec_slice_preserved(
    mem0: spec_fn(u64) -> u8,
    mem1: spec_fn(u64) -> u8,
    f: SliceWindow,
) -> bool {
    forall|addr: u64| spec_addr_in_slice(addr, f) ==> mem1(addr) == mem0(addr)
}

// --- Theory 7: Inductive Loop-Invariant Triple Specifications & Proofs ---

pub open spec fn spec_loop_variant_val(
    variant_coeffs: Seq<i64>,
    variant_const: i128,
    env: Seq<int>,
) -> int {
    spec_eval_int_prefix(variant_coeffs, 0, env, variant_coeffs.len() as int) + (variant_const as int)
}

pub open spec fn spec_loop_reaches_exit(
    num_vars: int,
    domain: LiaVarDomain,
    guard_coeffs: Seq<i64>,
    guard_rhs: Seq<i128>,
    not_guard_coeffs: Seq<i64>,
    not_guard_rhs: Seq<i128>,
    step_coeffs: Seq<i64>,
    step_rhs: Seq<i128>,
    s0: Seq<int>,
    s_final: Seq<int>,
    steps: nat,
) -> bool
    decreases steps,
{
    if steps == 0 {
        s_final == s0
            && spec_lia_sys_holds(num_vars, not_guard_coeffs, not_guard_rhs, s0)
    } else {
        exists|s1: Seq<int>|
            s1.len() == num_vars
                && spec_lia_domain_ok(domain, s1)
                && spec_lia_sys_holds(num_vars, guard_coeffs, guard_rhs, s0)
                && spec_lia_sys_holds(2 * num_vars, step_coeffs, step_rhs, s0 + s1)
                && spec_loop_reaches_exit(
                    num_vars,
                    domain,
                    guard_coeffs,
                    guard_rhs,
                    not_guard_coeffs,
                    not_guard_rhs,
                    step_coeffs,
                    step_rhs,
                    s1,
                    s_final,
                    (steps - 1) as nat,
                )
    }
}

proof fn lemma_loop_inv_induct_multi_step(
    num_vars: int,
    domain: LiaVarDomain,
    inv_coeffs: Seq<i64>,
    inv_rhs: Seq<i128>,
    guard_coeffs: Seq<i64>,
    guard_rhs: Seq<i128>,
    not_guard_coeffs: Seq<i64>,
    not_guard_rhs: Seq<i128>,
    step_coeffs: Seq<i64>,
    step_rhs: Seq<i128>,
    variant_coeffs: Seq<i64>,
    variant_const: i128,
    post_coeffs: Seq<i64>,
    post_rhs: i128,
    s0: Seq<int>,
    s_final: Seq<int>,
    steps: nat,
)
    requires
        num_vars > 0,
        variant_coeffs.len() == num_vars,
        post_coeffs.len() == num_vars,
        s0.len() == num_vars,
        spec_lia_domain_ok(domain, s0),
        spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s0),
        spec_loop_reaches_exit(
            num_vars,
            domain,
            guard_coeffs,
            guard_rhs,
            not_guard_coeffs,
            not_guard_rhs,
            step_coeffs,
            step_rhs,
            s0,
            s_final,
            steps,
        ),
        forall|s: Seq<int>, sp: Seq<int>|
            s.len() == num_vars && sp.len() == num_vars
                && spec_lia_domain_ok(domain, s)
                && spec_lia_domain_ok(domain, sp)
                && spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s)
                && spec_lia_sys_holds(num_vars, guard_coeffs, guard_rhs, s)
                && spec_lia_sys_holds(2 * num_vars, step_coeffs, step_rhs, s + sp)
            ==> spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, sp),
        forall|s: Seq<int>|
            s.len() == num_vars
                && spec_lia_domain_ok(domain, s)
                && spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s)
                && spec_lia_sys_holds(num_vars, guard_coeffs, guard_rhs, s)
            ==> spec_loop_variant_val(variant_coeffs, variant_const, s) >= 0,
        forall|s: Seq<int>, sp: Seq<int>|
            s.len() == num_vars && sp.len() == num_vars
                && spec_lia_domain_ok(domain, s)
                && spec_lia_domain_ok(domain, sp)
                && spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s)
                && spec_lia_sys_holds(num_vars, guard_coeffs, guard_rhs, s)
                && spec_lia_sys_holds(2 * num_vars, step_coeffs, step_rhs, s + sp)
            ==> spec_loop_variant_val(variant_coeffs, variant_const, sp)
                <= spec_loop_variant_val(variant_coeffs, variant_const, s) - 1,
        forall|s: Seq<int>|
            s.len() == num_vars
                && spec_lia_domain_ok(domain, s)
                && spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s)
                && spec_lia_sys_holds(num_vars, not_guard_coeffs, not_guard_rhs, s)
            ==> spec_lia_goal_holds(post_coeffs, post_rhs, s),
    ensures
        spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s_final),
        spec_lia_goal_holds(post_coeffs, post_rhs, s_final),
        steps > 0 ==> (steps as int) <= spec_loop_variant_val(variant_coeffs, variant_const, s0) + 1,
    decreases steps,
{
    if steps == 0 {
        assert(s_final == s0);
    } else {
        let s1: Seq<int> = choose|s1: Seq<int>|
            s1.len() == num_vars
                && spec_lia_domain_ok(domain, s1)
                && spec_lia_sys_holds(num_vars, guard_coeffs, guard_rhs, s0)
                && spec_lia_sys_holds(2 * num_vars, step_coeffs, step_rhs, s0 + s1)
                && spec_loop_reaches_exit(
                    num_vars,
                    domain,
                    guard_coeffs,
                    guard_rhs,
                    not_guard_coeffs,
                    not_guard_rhs,
                    step_coeffs,
                    step_rhs,
                    s1,
                    s_final,
                    (steps - 1) as nat,
                );
        assert(spec_lia_sys_holds(num_vars, inv_coeffs, inv_rhs, s1));
        assert(spec_loop_variant_val(variant_coeffs, variant_const, s0) >= 0);
        assert(spec_loop_variant_val(variant_coeffs, variant_const, s1)
            <= spec_loop_variant_val(variant_coeffs, variant_const, s0) - 1);
        lemma_loop_inv_induct_multi_step(
            num_vars,
            domain,
            inv_coeffs,
            inv_rhs,
            guard_coeffs,
            guard_rhs,
            not_guard_coeffs,
            not_guard_rhs,
            step_coeffs,
            step_rhs,
            variant_coeffs,
            variant_const,
            post_coeffs,
            post_rhs,
            s1,
            s_final,
            (steps - 1) as nat,
        );
    }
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

// --- Theory 4: General Signed / Non-Negative Farkas LIA Executable Checker ---

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> a == b,
))]
fn lia_domain_eq(a: LiaVarDomain, b: LiaVarDomain) -> bool {
    match (a, b) {
        (LiaVarDomain::NonNegativeU64, LiaVarDomain::NonNegativeU64) => true,
        (LiaVarDomain::SignedI64, LiaVarDomain::SignedI64) => true,
        (LiaVarDomain::NonNegativeU64, LiaVarDomain::SignedI64)
        | (LiaVarDomain::SignedI64, LiaVarDomain::NonNegativeU64) => false,
    }
}

/// Verus-verified general Farkas positivity checker (`verify_lia_farkas_cert`).
///
/// Rejects negative Farkas multipliers (`NegativeFarkasMultiplier`), non-positive scale
/// (`ZeroScale`), and any `i128` overflow (`ArithmeticOverflow`). Proves universal validity
/// over all valuations in `cert.domain` (`NonNegativeU64` or arbitrary `SignedI64`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::LiaFarkas
                && cert.num_vars == cert.goal_coeffs@.len()
                && cert.hyp_coeffs@.len() == cert.hyp_rhs@.len() * cert.num_vars
                && cert.multipliers@.len() == cert.hyp_rhs@.len()
                && forall|env: Seq<int>|
                    #![trigger spec_lia_sys_holds(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)]
                    env.len() == cert.num_vars
                        && spec_lia_domain_ok(cert.domain, env)
                        && spec_lia_sys_holds(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)
                        ==> spec_lia_goal_holds(cert.goal_coeffs@, cert.goal_rhs, env)
            },
            Err(_) => true,
        },
))]
pub fn verify_lia_farkas_cert(cert: &LiaFarkasCert<'_>) -> Result<LocalVcCheckReceipt, VcCertError> {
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
    if cert.scale <= 0i64 {
        return Err(VcCertError::ZeroScale);
    }
    let scale_i128: i128 = cert.scale as i128;

    // 1. Explicitly reject any negative Farkas multiplier fail-closed.
    let mut mk: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_hyps == cert.multipliers@.len(),
            0 <= mk <= num_hyps,
            forall|k: int| #![trigger cert.multipliers@[k]]
                0 <= k < mk ==> cert.multipliers@[k] >= 0,
        decreases num_hyps - mk,
    ))]
    while mk < num_hyps {
        if cert.multipliers[mk] < 0i64 {
            return Err(VcCertError::NegativeFarkasMultiplier);
        }
        mk += 1;
    }

    // 2. Verify every variable column `j`: `sum_k mult[k] * A[k, j]` vs `scale * goal[j]`.
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars == cert.goal_coeffs@.len(),
            num_hyps == cert.hyp_rhs@.len(),
            cert.multipliers@.len() == num_hyps,
            expected_matrix_len == num_hyps * num_vars,
            cert.hyp_coeffs@.len() == expected_matrix_len,
            cert.scale >= 1 && scale_i128 == cert.scale as i128,
            forall|k: int| #![trigger cert.multipliers@[k]]
                0 <= k < num_hyps ==> cert.multipliers@[k] >= 0,
            0 <= j <= num_vars,
            forall|col: int| #![trigger cert.goal_coeffs@[col]]
                0 <= col < j ==> match cert.domain {
                    LiaVarDomain::NonNegativeU64 =>
                        spec_lia_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, col, num_hyps as int)
                            >= (cert.scale as int) * (cert.goal_coeffs@[col] as int),
                    LiaVarDomain::SignedI64 =>
                        spec_lia_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, col, num_hyps as int)
                            == (cert.scale as int) * (cert.goal_coeffs@[col] as int),
                },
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
                col_acc as int == spec_lia_col_sum(cert.hyp_coeffs@, cert.multipliers@, num_vars as int, j as int, k as int),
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
        let g_i128 = cert.goal_coeffs[j] as i128;
        let target_j = match scale_i128.checked_mul(g_i128) {
            Some(v) => v,
            None => return Err(VcCertError::ArithmeticOverflow),
        };
        match cert.domain {
            LiaVarDomain::NonNegativeU64 => {
                if col_acc < target_j {
                    return Err(VcCertError::FarkasCoeffNotDominated);
                }
            }
            LiaVarDomain::SignedI64 => {
                if col_acc != target_j {
                    return Err(VcCertError::FarkasCoeffNotDominated);
                }
            }
        }
        j += 1;
    }

    // 3. Compute checked RHS linear combination `sum_k mult[k] * hyp_rhs[k] <= scale * goal_rhs`.
    let mut rhs_acc: i128 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_hyps == cert.hyp_rhs@.len(),
            cert.multipliers@.len() == num_hyps,
            0 <= k <= num_hyps,
            rhs_acc as int == spec_lia_rhs_sum(cert.hyp_rhs@, cert.multipliers@, k as int),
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
    let target_rhs = match scale_i128.checked_mul(cert.goal_rhs) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    if rhs_acc > target_rhs {
        return Err(VcCertError::FarkasRhsNotBounded);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|env: Seq<int>|
            #![trigger spec_lia_sys_holds(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)]
            env.len() == cert.num_vars
                && spec_lia_domain_ok(cert.domain, env)
                && spec_lia_sys_holds(cert.num_vars as int, cert.hyp_coeffs@, cert.hyp_rhs@, env)
            implies spec_lia_goal_holds(cert.goal_coeffs@, cert.goal_rhs, env)
        by {
            lemma_lia_row_upper(
                num_vars as int,
                cert.hyp_coeffs@,
                cert.hyp_rhs@,
                cert.multipliers@,
                env,
                num_hyps as int,
            );
            lemma_lia_swap_sums(
                cert.hyp_coeffs@,
                cert.multipliers@,
                num_vars as int,
                env,
                num_hyps as int,
                num_vars as int,
            );
            lemma_lia_col_lower_scaled(
                cert.hyp_coeffs@,
                cert.multipliers@,
                cert.goal_coeffs@,
                cert.scale as int,
                num_vars as int,
                cert.domain,
                env,
                num_hyps as int,
                num_vars as int,
            );
            let comb = spec_lia_col_first(
                cert.hyp_coeffs@,
                cert.multipliers@,
                num_vars as int,
                env,
                num_hyps as int,
                num_vars as int,
            );
            let g_val = spec_eval_int_prefix(cert.goal_coeffs@, 0, env, num_vars as int);
            let s = cert.scale as int;
            let g_r = cert.goal_rhs as int;
            assert(s * g_val <= comb);
            assert(comb <= rhs_acc as int);
            assert((rhs_acc as int) <= s * g_r);
            assert(g_val <= g_r) by (nonlinear_arith)
                requires s >= 1, s * g_val <= s * g_r;
        };
    }

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::LiaFarkas,
        steps_checked: num_hyps,
    })
}

// --- Theory 5: 64-Bit Bitvector Congruence Executable Checker ---

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_bv_mask_fact_wf(f),
))]
fn bv_mask_fact_is_wf(f: BvMaskFact) -> bool {
    (f.val & !f.mask) == 0u64
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_bv_mask_implies(strong, weak),
))]
fn bv_mask_fact_implies(strong: BvMaskFact, weak: BvMaskFact) -> bool {
    (weak.mask & strong.mask) == weak.mask && (strong.val & weak.mask) == weak.val
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_bv_low_bits_mask(bits),
))]
fn bv_low_bits_mask_u64(bits: u8) -> u64 {
    if bits == 0u8 {
        0u64
    } else if bits >= 64u8 {
        u64::MAX
    } else {
        (1u64 << (bits as u64)).wrapping_sub(1u64)
    }
}

/// Verus-verified 64-bit bitvector congruence / mask-equivalence checker (`verify_bv_congruence_cert`).
///
/// Soundness theorem proved in Verus:
/// If `verify_bv_congruence_cert(cert)` returns `Ok(receipt)`, then for EVERY 64-bit
/// valuation `env` satisfying all [`BvCongHyp`]s, `(eval(goal_expr_id) & goal_fact.mask) == goal_fact.val`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::BvCongruence
                && spec_bv_exprs_wf(cert.num_vars as int, cert.exprs@)
                && (cert.goal_expr_id as usize) < cert.exprs@.len()
                && forall|env: Seq<u64>|
                    #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                    spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env) ==>
                        spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, cert.goal_expr_id as int),
                            cert.goal_fact,
                        )
            },
            Err(_) => true,
        },
))]
pub fn verify_bv_congruence_cert(
    cert: &BvCongruenceCert<'_>,
) -> Result<LocalVcCheckReceipt, VcCertError> {
    let n_exprs = cert.exprs.len();
    let n_steps = cert.steps.len();
    if n_exprs == 0 || n_steps == 0 {
        return Err(VcCertError::EmptyCertificate);
    }
    if (cert.goal_expr_id as usize) >= n_exprs {
        return Err(VcCertError::InvalidTermRef);
    }
    if !bv_mask_fact_is_wf(cert.goal_fact) {
        return Err(VcCertError::BvInvalidMaskFact);
    }

    // 1. Validate DAG expression well-formedness.
    let mut ei: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_exprs == cert.exprs@.len(),
            0 <= ei <= n_exprs,
            forall|k: int| #![trigger cert.exprs@[k]]
                0 <= k < ei ==> match cert.exprs@[k] {
                    BvCongExpr::Var { var_idx } => (var_idx as int) < (cert.num_vars as int),
                    BvCongExpr::Const { value: _ } => true,
                    BvCongExpr::BitNot { arg } => (arg as int) < k,
                    BvCongExpr::BitAnd { lhs, rhs }
                    | BvCongExpr::BitOr { lhs, rhs }
                    | BvCongExpr::BitXor { lhs, rhs }
                    | BvCongExpr::AddWrap { lhs, rhs } => (lhs as int) < k && (rhs as int) < k,
                    BvCongExpr::ShlConst { arg, shift }
                    | BvCongExpr::ShrConst { arg, shift } => (arg as int) < k && shift < 64u8,
                },
        decreases n_exprs - ei,
    ))]
    while ei < n_exprs {
        match cert.exprs[ei] {
            BvCongExpr::Var { var_idx } => {
                if var_idx >= cert.num_vars {
                    return Err(VcCertError::InvalidVarIndex);
                }
            }
            BvCongExpr::Const { value: _ } => {}
            BvCongExpr::BitNot { arg } => {
                if (arg as usize) >= ei {
                    return Err(VcCertError::NonDagTermOrder);
                }
            }
            BvCongExpr::BitAnd { lhs, rhs }
            | BvCongExpr::BitOr { lhs, rhs }
            | BvCongExpr::BitXor { lhs, rhs }
            | BvCongExpr::AddWrap { lhs, rhs } => {
                if (lhs as usize) >= ei || (rhs as usize) >= ei {
                    return Err(VcCertError::NonDagTermOrder);
                }
            }
            BvCongExpr::ShlConst { arg, shift } | BvCongExpr::ShrConst { arg, shift } => {
                if (arg as usize) >= ei {
                    return Err(VcCertError::NonDagTermOrder);
                }
                if shift >= 64u8 {
                    return Err(VcCertError::BvShiftOutOfBounds);
                }
            }
        }
        ei += 1;
    }

    // 2. Verify each bitvector congruence derivation step in topological order.
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_exprs == cert.exprs@.len(),
            n_steps == cert.steps@.len(),
            n_exprs > 0,
            n_steps > 0,
            spec_bv_exprs_wf(cert.num_vars as int, cert.exprs@),
            0 <= si <= n_steps,
            forall|k: int| #![trigger cert.steps@[k]]
                0 <= k < si ==> spec_bv_mask_fact_wf(cert.steps@[k].fact),
            forall|k: int, env: Seq<u64>|
                #![trigger cert.steps@[k], spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                0 <= k < si && spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env) ==>
                    spec_bv_satisfies_mask(
                        spec_eval_bv_expr(cert.exprs@, env, cert.steps@[k].expr_id as int),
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
        if !bv_mask_fact_is_wf(step.fact) {
            return Err(VcCertError::BvInvalidMaskFact);
        }
        match step.rule {
            BvCongRule::Hyp { hyp_idx } => {
                let h = hyp_idx as usize;
                if h >= cert.hyps.len() {
                    return Err(VcCertError::InvalidHypIndex);
                }
                let hyp = cert.hyps[h];
                if !bv_mask_fact_is_wf(hyp.fact) {
                    return Err(VcCertError::BvInvalidMaskFact);
                }
                match cert.exprs[eid] {
                    BvCongExpr::Var { var_idx } => {
                        if var_idx != hyp.var_idx || !bv_mask_fact_implies(hyp.fact, step.fact) {
                            return Err(VcCertError::BvRuleMismatch);
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert forall|env: Seq<u64>|
                                #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                                spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                                implies spec_bv_satisfies_mask(
                                    spec_eval_bv_expr(cert.exprs@, env, eid as int),
                                    step.fact,
                                )
                            by {
                                let v = env[var_idx as int];
                                lemma_bv_weaken_sound(v, hyp.fact, step.fact);
                            };
                        }
                    }
                    _ => return Err(VcCertError::BvRuleMismatch),
                }
            }
            BvCongRule::ConstVal => {
                let c = match cert.exprs[eid] {
                    BvCongExpr::Const { value } => value,
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                let exact = BvMaskFact {
                    mask: u64::MAX,
                    val: c,
                };
                if !bv_mask_fact_implies(exact, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_bv_const_sound(c);
                    lemma_bv_weaken_sound(c, exact, step.fact);
                }
            }
            BvCongRule::Weaken { prev_step } => {
                let ps = prev_step as usize;
                if ps >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let prev = cert.steps[ps];
                if prev.expr_id != step.expr_id || !bv_mask_fact_implies(prev.fact, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let v = spec_eval_bv_expr(cert.exprs@, env, eid as int);
                        lemma_bv_weaken_sound(v, prev.fact, step.fact);
                    };
                }
            }
            BvCongRule::BitNotRule { arg_step } => {
                let as_idx = arg_step as usize;
                if as_idx >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pa = cert.steps[as_idx];
                let arg_id = match cert.exprs[eid] {
                    BvCongExpr::BitNot { arg } => arg,
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pa.expr_id != arg_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let derived = BvMaskFact {
                    mask: pa.fact.mask,
                    val: (!pa.fact.val) & pa.fact.mask,
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, arg_id as int);
                        lemma_bv_not_sound(a, pa.fact);
                        lemma_bv_weaken_sound(!a, derived, step.fact);
                    };
                }
            }
            BvCongRule::BitAndRule { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    BvCongExpr::BitAnd { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let derived = BvMaskFact {
                    mask: ((pl.fact.mask & !pl.fact.val) | (pr.fact.mask & !pr.fact.val))
                        | (pl.fact.val & pr.fact.val),
                    val: pl.fact.val & pr.fact.val,
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_bv_expr(cert.exprs@, env, r_id as int);
                        lemma_bv_and_sound(a, b, pl.fact, pr.fact);
                        lemma_bv_weaken_sound(a & b, derived, step.fact);
                    };
                }
            }
            BvCongRule::BitOrRule { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    BvCongExpr::BitOr { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let derived = BvMaskFact {
                    mask: ((pl.fact.mask & !pl.fact.val) & (pr.fact.mask & !pr.fact.val))
                        | (pl.fact.val | pr.fact.val),
                    val: pl.fact.val | pr.fact.val,
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_bv_expr(cert.exprs@, env, r_id as int);
                        lemma_bv_or_sound(a, b, pl.fact, pr.fact);
                        lemma_bv_weaken_sound(a | b, derived, step.fact);
                    };
                }
            }
            BvCongRule::BitXorRule { lhs_step, rhs_step } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    BvCongExpr::BitXor { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let dm = pl.fact.mask & pr.fact.mask;
                let derived = BvMaskFact {
                    mask: dm,
                    val: (pl.fact.val ^ pr.fact.val) & dm,
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_bv_expr(cert.exprs@, env, r_id as int);
                        lemma_bv_xor_sound(a, b, pl.fact, pr.fact);
                        lemma_bv_weaken_sound(a ^ b, derived, step.fact);
                    };
                }
            }
            BvCongRule::ShlConstRule { arg_step } => {
                let as_idx = arg_step as usize;
                if as_idx >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pa = cert.steps[as_idx];
                let (arg_id, shift) = match cert.exprs[eid] {
                    BvCongExpr::ShlConst { arg, shift } => (arg, shift),
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pa.expr_id != arg_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let derived = BvMaskFact {
                    mask: (pa.fact.mask << (shift as u64)) | shl_lower_zero_mask_u64(shift),
                    val: pa.fact.val << (shift as u64),
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, arg_id as int);
                        lemma_bv_shl_sound(a, pa.fact, shift);
                        lemma_bv_weaken_sound(a << (shift as u64), derived, step.fact);
                    };
                }
            }
            BvCongRule::ShrConstRule { arg_step } => {
                let as_idx = arg_step as usize;
                if as_idx >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                let pa = cert.steps[as_idx];
                let (arg_id, shift) = match cert.exprs[eid] {
                    BvCongExpr::ShrConst { arg, shift } => (arg, shift),
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pa.expr_id != arg_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let derived = BvMaskFact {
                    mask: (pa.fact.mask >> (shift as u64)) | shr_upper_zero_mask_u64(shift),
                    val: pa.fact.val >> (shift as u64),
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, arg_id as int);
                        lemma_bv_shr_sound(a, pa.fact, shift);
                        lemma_bv_weaken_sound(a >> (shift as u64), derived, step.fact);
                    };
                }
            }
            BvCongRule::AddLowBitsRule { lhs_step, rhs_step, low_bits } => {
                let ls = lhs_step as usize;
                let rs = rhs_step as usize;
                if ls >= si || rs >= si {
                    return Err(VcCertError::StepNotPrior);
                }
                if low_bits > 64u8 {
                    return Err(VcCertError::BvShiftOutOfBounds);
                }
                let pl = cert.steps[ls];
                let pr = cert.steps[rs];
                let (l_id, r_id) = match cert.exprs[eid] {
                    BvCongExpr::AddWrap { lhs, rhs } => (lhs, rhs),
                    _ => return Err(VcCertError::BvRuleMismatch),
                };
                if pl.expr_id != l_id || pr.expr_id != r_id {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let lm = bv_low_bits_mask_u64(low_bits);
                if (pl.fact.mask & lm) != lm || (pr.fact.mask & lm) != lm {
                    return Err(VcCertError::BvRuleMismatch);
                }
                let derived = BvMaskFact {
                    mask: lm,
                    val: pl.fact.val.wrapping_add(pr.fact.val) & lm,
                };
                if !bv_mask_fact_implies(derived, step.fact) {
                    return Err(VcCertError::BvRuleMismatch);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|env: Seq<u64>|
                        #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
                        spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
                        implies spec_bv_satisfies_mask(
                            spec_eval_bv_expr(cert.exprs@, env, eid as int),
                            step.fact,
                        )
                    by {
                        let a = spec_eval_bv_expr(cert.exprs@, env, l_id as int);
                        let b = spec_eval_bv_expr(cert.exprs@, env, r_id as int);
                        lemma_bv_add_low_bits_sound(a, b, pl.fact, pr.fact, low_bits);
                        lemma_bv_weaken_sound(a.wrapping_add(b), derived, step.fact);
                    };
                }
            }
        }
        si += 1;
    }

    let last = cert.steps[n_steps - 1];
    if last.expr_id != cert.goal_expr_id || !bv_mask_fact_implies(last.fact, cert.goal_fact) {
        return Err(VcCertError::BvGoalNotImplied);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|env: Seq<u64>|
            #![trigger spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)]
            spec_bv_hyps_hold(cert.num_vars as int, cert.hyps@, env)
            implies spec_bv_satisfies_mask(
                spec_eval_bv_expr(cert.exprs@, env, cert.goal_expr_id as int),
                cert.goal_fact,
            )
        by {
            let v = spec_eval_bv_expr(cert.exprs@, env, cert.goal_expr_id as int);
            assert(spec_bv_satisfies_mask(v, last.fact));
            lemma_bv_weaken_sound(v, last.fact, cert.goal_fact);
        };
    }

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::BvCongruence,
        steps_checked: n_steps,
    })
}

// --- Theory 6: Disjoint Memory Slice Framing Executable Checker ---

/// Verus-verified disjoint memory slice framing checker (`verify_slice_disjoint_frame_cert`).
///
/// Soundness theorem proved in Verus:
/// If `verify_slice_disjoint_frame_cert(cert)` returns `Ok(receipt)`, then `write_slice` and
/// `frame_slice` do not overflow `u64`, have empty intersection, every `sub_write` is contained
/// in `write_slice` (hence disjoint from `frame_slice`), and any memory transition writing only
/// within `write_slice` (or any `sub_write`) preserves every byte of `frame_slice`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::SliceDisjointFrame
                && spec_slice_no_overflow(cert.write_slice)
                && spec_slice_no_overflow(cert.frame_slice)
                && (forall|addr: u64|
                    !(spec_addr_in_slice(addr, cert.write_slice)
                        && spec_addr_in_slice(addr, cert.frame_slice)))
                && (forall|mem0: spec_fn(u64) -> u8, mem1: spec_fn(u64) -> u8|
                    spec_writes_only_in_slice(mem0, mem1, cert.write_slice)
                        ==> spec_slice_preserved(mem0, mem1, cert.frame_slice))
                && (forall|i: int| #![trigger cert.sub_writes@[i]]
                    0 <= i < cert.sub_writes@.len() ==>
                        spec_slice_no_overflow(cert.sub_writes@[i])
                            && (forall|addr: u64|
                                spec_addr_in_slice(addr, cert.sub_writes@[i]) ==>
                                    spec_addr_in_slice(addr, cert.write_slice)
                                        && !spec_addr_in_slice(addr, cert.frame_slice)))
            },
            Err(_) => true,
        },
))]
pub fn verify_slice_disjoint_frame_cert(
    cert: &SliceDisjointFrameCert<'_>,
) -> Result<LocalVcCheckReceipt, VcCertError> {
    let w_end = match cert.write_slice.base.checked_add(cert.write_slice.len) {
        Some(v) => v,
        None => return Err(VcCertError::SliceBoundsOverflow),
    };
    let f_end = match cert.frame_slice.base.checked_add(cert.frame_slice.len) {
        Some(v) => v,
        None => return Err(VcCertError::SliceBoundsOverflow),
    };
    let disjoint = cert.write_slice.len == 0u64
        || cert.frame_slice.len == 0u64
        || w_end <= cert.frame_slice.base
        || f_end <= cert.write_slice.base;
    if !disjoint {
        return Err(VcCertError::SliceFrameOverlap);
    }

    let n_subs = cert.sub_writes.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n_subs == cert.sub_writes@.len(),
            w_end as int == (cert.write_slice.base as int) + (cert.write_slice.len as int),
            f_end as int == (cert.frame_slice.base as int) + (cert.frame_slice.len as int),
            spec_slice_no_overflow(cert.write_slice),
            spec_slice_no_overflow(cert.frame_slice),
            forall|addr: u64|
                !(spec_addr_in_slice(addr, cert.write_slice)
                    && spec_addr_in_slice(addr, cert.frame_slice)),
            0 <= i <= n_subs,
            forall|k: int| #![trigger cert.sub_writes@[k]]
                0 <= k < i ==>
                    spec_slice_no_overflow(cert.sub_writes@[k])
                        && (forall|addr: u64|
                            spec_addr_in_slice(addr, cert.sub_writes@[k]) ==>
                                spec_addr_in_slice(addr, cert.write_slice)
                                    && !spec_addr_in_slice(addr, cert.frame_slice)),
        decreases n_subs - i,
    ))]
    while i < n_subs {
        let sw = cert.sub_writes[i];
        let sw_end = match sw.base.checked_add(sw.len) {
            Some(v) => v,
            None => return Err(VcCertError::SliceBoundsOverflow),
        };
        if sw.len > 0u64 && (sw.base < cert.write_slice.base || sw_end > w_end) {
            return Err(VcCertError::SubWriteOutOfBounds);
        }
        i += 1;
    }

    let steps_checked = match n_subs.checked_add(1) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::SliceDisjointFrame,
        steps_checked,
    })
}

// --- Theory 7: Inductive Loop-Invariant Triple Executable Checker ---

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> a@ == b@,
))]
fn slice_eq_i64(a: &[i64], b: &[i64]) -> bool {
    let n = a.len();
    if b.len() != n {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len() && n == b@.len(),
            0 <= i <= n,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> a@ == b@,
))]
fn slice_eq_i128(a: &[i128], b: &[i128]) -> bool {
    let n = a.len();
    if b.len() != n {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len() && n == b@.len(),
            0 <= i <= n,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        num_vars > 0,
        c1@.len() == r1@.len() * num_vars,
        c2@.len() == r2@.len() * num_vars,
    ensures
        res ==> (
            hyps_c@.len() == hyps_r@.len() * num_vars
            && forall|env: Seq<int>|
                env.len() == num_vars
                    && spec_lia_sys_holds(num_vars as int, c1@, r1@, env)
                    && spec_lia_sys_holds(num_vars as int, c2@, r2@, env)
                ==> spec_lia_sys_holds(num_vars as int, hyps_c@, hyps_r@, env)
        ),
))]
fn check_concat_two_lia_hyps(
    num_vars: usize,
    c1: &[i64],
    r1: &[i128],
    c2: &[i64],
    r2: &[i128],
    hyps_c: &[i64],
    hyps_r: &[i128],
) -> bool {
    let m1 = r1.len();
    let m2 = r2.len();
    let total_rows = match m1.checked_add(m2) {
        Some(v) => v,
        None => return false,
    };
    let expected_c_len = match total_rows.checked_mul(num_vars) {
        Some(v) => v,
        None => return false,
    };
    if hyps_r.len() != total_rows || hyps_c.len() != expected_c_len {
        return false;
    }
    let c1_len = c1.len();
    let c2_len = c2.len();
    let _ = (c1_len, c2_len);
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            m1 == r1@.len(),
            m2 == r2@.len(),
            total_rows == m1 + m2,
            c1_len == m1 * num_vars && c1@.len() == c1_len,
            c2_len == m2 * num_vars && c2@.len() == c2_len,
            hyps_r@.len() == total_rows,
            expected_c_len == total_rows * num_vars,
            hyps_c@.len() == expected_c_len,
            0 <= k <= m1,
            forall|row: int| #![trigger hyps_r@[row]] 0 <= row < k ==> hyps_r@[row] == r1@[row],
            forall|row: int, col: int| #![trigger hyps_c@[row * num_vars + col]] 0 <= row < k && 0 <= col < num_vars ==>
                hyps_c@[row * num_vars + col] == c1@[row * num_vars + col],
        decreases m1 - k,
    ))]
    while k < m1 {
        if hyps_r[k] != r1[k] {
            return false;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_vars > 0,
                0 <= k < m1,
                c1_len == m1 * num_vars && c1@.len() == c1_len,
                expected_c_len == total_rows * num_vars,
                hyps_c@.len() == expected_c_len,
                total_rows == m1 + m2,
                0 <= j <= num_vars,
                forall|col: int| #![trigger hyps_c@[k * num_vars + col]] 0 <= col < j ==>
                    hyps_c@[k * num_vars + col] == c1@[k * num_vars + col],
            decreases num_vars - j,
        ))]
        while j < num_vars {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_row_slice_in_bounds(k as int, m1 as int, num_vars as int);
                lemma_row_slice_in_bounds(k as int, total_rows as int, num_vars as int);
            }
            let idx = k * num_vars + j;
            if hyps_c[idx] != c1[idx] {
                return false;
            }
            j += 1;
        }
        k += 1;
    }

    let mut k2: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            m1 == r1@.len(),
            m2 == r2@.len(),
            total_rows == m1 + m2,
            c1_len == m1 * num_vars && c1@.len() == c1_len,
            c2_len == m2 * num_vars && c2@.len() == c2_len,
            hyps_r@.len() == total_rows,
            expected_c_len == total_rows * num_vars,
            hyps_c@.len() == expected_c_len,
            forall|row: int| #![trigger hyps_r@[row]] 0 <= row < m1 ==> hyps_r@[row] == r1@[row],
            forall|row: int, col: int| #![trigger hyps_c@[row * num_vars + col]] 0 <= row < m1 && 0 <= col < num_vars ==>
                hyps_c@[row * num_vars + col] == c1@[row * num_vars + col],
            0 <= k2 <= m2,
            forall|row: int| #![trigger r2@[row]] 0 <= row < k2 ==> hyps_r@[m1 + row] == r2@[row],
            forall|row: int, col: int| #![trigger c2@[row * num_vars + col]] 0 <= row < k2 && 0 <= col < num_vars ==>
                hyps_c@[(m1 + row) * num_vars + col] == c2@[row * num_vars + col],
        decreases m2 - k2,
    ))]
    while k2 < m2 {
        let out_row = m1 + k2;
        if hyps_r[out_row] != r2[k2] {
            return false;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_vars > 0,
                0 <= k2 < m2,
                out_row == m1 + k2,
                total_rows == m1 + m2,
                c2_len == m2 * num_vars && c2@.len() == c2_len,
                expected_c_len == total_rows * num_vars,
                hyps_c@.len() == expected_c_len,
                0 <= j <= num_vars,
                forall|col: int| #![trigger c2@[k2 * num_vars + col]] 0 <= col < j ==>
                    hyps_c@[out_row * num_vars + col] == c2@[k2 * num_vars + col],
            decreases num_vars - j,
        ))]
        while j < num_vars {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_row_slice_in_bounds(out_row as int, total_rows as int, num_vars as int);
                lemma_row_slice_in_bounds(k2 as int, m2 as int, num_vars as int);
            }
            if hyps_c[out_row * num_vars + j] != c2[k2 * num_vars + j] {
                return false;
            }
            j += 1;
        }
        k2 += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|env: Seq<int>|
            env.len() == num_vars
                && spec_lia_sys_holds(num_vars as int, c1@, r1@, env)
                && spec_lia_sys_holds(num_vars as int, c2@, r2@, env)
            implies spec_lia_sys_holds(num_vars as int, hyps_c@, hyps_r@, env)
        by {
            assert forall|row: int| #![trigger hyps_r@[row]]
                0 <= row < hyps_r@.len()
                implies spec_eval_int_row(hyps_c@, row, num_vars as int, env) <= (hyps_r@[row] as int)
            by {
                lemma_row_slice_in_bounds(row, total_rows as int, num_vars as int);
                if row < m1 as int {
                    lemma_row_slice_in_bounds(row, m1 as int, num_vars as int);
                    lemma_eval_int_prefix_ext(
                        hyps_c@, row * (num_vars as int),
                        c1@, row * (num_vars as int),
                        env, env, num_vars as int,
                    );
                    assert(spec_eval_int_row(c1@, row, num_vars as int, env) <= (r1@[row] as int));
                } else {
                    let r_idx = row - (m1 as int);
                    lemma_row_slice_in_bounds(r_idx, m2 as int, num_vars as int);
                    lemma_eval_int_prefix_ext(
                        hyps_c@, row * (num_vars as int),
                        c2@, r_idx * (num_vars as int),
                        env, env, num_vars as int,
                    );
                    assert(spec_eval_int_row(c2@, r_idx, num_vars as int, env) <= (r2@[r_idx] as int));
                }
            };
        };
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        num_vars > 0,
        two_n == 2 * num_vars,
        inv_c@.len() == inv_r@.len() * num_vars,
        guard_c@.len() == guard_r@.len() * num_vars,
        step_c@.len() == step_r@.len() * two_n,
    ensures
        res ==> (
            hyps_c@.len() == hyps_r@.len() * two_n
            && forall|s: Seq<int>, sp: Seq<int>|
                s.len() == num_vars && sp.len() == num_vars
                    && spec_lia_sys_holds(num_vars as int, inv_c@, inv_r@, s)
                    && spec_lia_sys_holds(num_vars as int, guard_c@, guard_r@, s)
                    && spec_lia_sys_holds(two_n as int, step_c@, step_r@, s + sp)
                ==> spec_lia_sys_holds(two_n as int, hyps_c@, hyps_r@, s + sp)
        ),
))]
fn check_step_lia_hyps(
    num_vars: usize,
    two_n: usize,
    inv_c: &[i64],
    inv_r: &[i128],
    guard_c: &[i64],
    guard_r: &[i128],
    step_c: &[i64],
    step_r: &[i128],
    hyps_c: &[i64],
    hyps_r: &[i128],
) -> bool {
    let m_inv = inv_r.len();
    let m_guard = guard_r.len();
    let m_step = step_r.len();
    let m_ig = match m_inv.checked_add(m_guard) {
        Some(v) => v,
        None => return false,
    };
    let total_rows = match m_ig.checked_add(m_step) {
        Some(v) => v,
        None => return false,
    };
    let expected_c_len = match total_rows.checked_mul(two_n) {
        Some(v) => v,
        None => return false,
    };
    if hyps_r.len() != total_rows || hyps_c.len() != expected_c_len {
        return false;
    }
    let inv_c_len = inv_c.len();
    let guard_c_len = guard_c.len();
    let step_c_len = step_c.len();
    let _ = (inv_c_len, guard_c_len, step_c_len);

    // First `m_inv` rows: `[inv_c[row, 0..n], 0..0]`
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            two_n == 2 * num_vars,
            m_inv == inv_r@.len(),
            m_ig == m_inv + m_guard,
            total_rows == m_ig + m_step,
            inv_c_len == m_inv * num_vars && inv_c@.len() == inv_c_len,
            guard_c_len == m_guard * num_vars && guard_c@.len() == guard_c_len,
            step_c_len == m_step * two_n && step_c@.len() == step_c_len,
            hyps_r@.len() == total_rows,
            expected_c_len == total_rows * two_n,
            hyps_c@.len() == expected_c_len,
            0 <= k <= m_inv,
            forall|row: int| #![trigger hyps_r@[row]] 0 <= row < k ==> hyps_r@[row] == inv_r@[row],
            forall|row: int, col: int| #![trigger hyps_c@[row * two_n + col]] 0 <= row < k && 0 <= col < num_vars ==>
                hyps_c@[row * two_n + col] == inv_c@[row * num_vars + col],
            forall|row: int, col: int| #![trigger hyps_c@[row * two_n + col]] 0 <= row < k && num_vars <= col < two_n ==>
                hyps_c@[row * two_n + col] == 0i64,
        decreases m_inv - k,
    ))]
    while k < m_inv {
        if hyps_r[k] != inv_r[k] {
            return false;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_vars > 0,
                two_n == 2 * num_vars,
                0 <= k < m_inv,
                m_inv <= total_rows,
                inv_c_len == m_inv * num_vars && inv_c@.len() == inv_c_len,
                expected_c_len == total_rows * two_n,
                hyps_c@.len() == expected_c_len,
                0 <= j <= num_vars,
                forall|col: int| #![trigger hyps_c@[k * two_n + col]] 0 <= col < j ==>
                    hyps_c@[k * two_n + col] == inv_c@[k * num_vars + col],
                forall|col: int| #![trigger hyps_c@[k * two_n + num_vars + col]] 0 <= col < j ==>
                    hyps_c@[k * two_n + num_vars + col] == 0i64,
            decreases num_vars - j,
        ))]
        while j < num_vars {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_row_slice_in_bounds(k as int, total_rows as int, two_n as int);
                lemma_row_slice_in_bounds(k as int, m_inv as int, num_vars as int);
            }
            if hyps_c[k * two_n + j] != inv_c[k * num_vars + j] {
                return false;
            }
            if hyps_c[k * two_n + num_vars + j] != 0i64 {
                return false;
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| #![trigger hyps_c@[k * two_n + col]]
                num_vars <= col < two_n implies hyps_c@[k * two_n + col] == 0i64
            by {
                let c2 = col - (num_vars as int);
                assert(0 <= c2 < num_vars);
                assert(k * two_n + col == k * two_n + num_vars + c2);
            };
        }
        k += 1;
    }

    // Next `m_guard` rows: `[guard_c[row, 0..n], 0..0]`
    let mut kg: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            two_n == 2 * num_vars,
            m_inv == inv_r@.len(),
            m_guard == guard_r@.len(),
            m_ig == m_inv + m_guard,
            total_rows == m_ig + m_step,
            inv_c_len == m_inv * num_vars && inv_c@.len() == inv_c_len,
            guard_c_len == m_guard * num_vars && guard_c@.len() == guard_c_len,
            step_c_len == m_step * two_n && step_c@.len() == step_c_len,
            hyps_r@.len() == total_rows,
            expected_c_len == total_rows * two_n,
            hyps_c@.len() == expected_c_len,
            forall|row: int| #![trigger hyps_r@[row]] 0 <= row < m_inv ==> hyps_r@[row] == inv_r@[row],
            forall|row: int, col: int| #![trigger hyps_c@[row * two_n + col]] 0 <= row < m_inv && 0 <= col < num_vars ==>
                hyps_c@[row * two_n + col] == inv_c@[row * num_vars + col],
            forall|row: int, col: int| #![trigger hyps_c@[row * two_n + col]] 0 <= row < m_inv && num_vars <= col < two_n ==>
                hyps_c@[row * two_n + col] == 0i64,
            0 <= kg <= m_guard,
            forall|row: int| #![trigger guard_r@[row]] 0 <= row < kg ==> hyps_r@[m_inv + row] == guard_r@[row],
            forall|row: int, col: int| #![trigger hyps_c@[(m_inv + row) * two_n + col]] 0 <= row < kg && 0 <= col < num_vars ==>
                hyps_c@[(m_inv + row) * two_n + col] == guard_c@[row * num_vars + col],
            forall|row: int, col: int| #![trigger hyps_c@[(m_inv + row) * two_n + col]] 0 <= row < kg && num_vars <= col < two_n ==>
                hyps_c@[(m_inv + row) * two_n + col] == 0i64,
        decreases m_guard - kg,
    ))]
    while kg < m_guard {
        let out_row = m_inv + kg;
        if hyps_r[out_row] != guard_r[kg] {
            return false;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_vars > 0,
                two_n == 2 * num_vars,
                0 <= kg < m_guard,
                out_row == m_inv + kg,
                out_row < total_rows,
                guard_c_len == m_guard * num_vars && guard_c@.len() == guard_c_len,
                expected_c_len == total_rows * two_n,
                hyps_c@.len() == expected_c_len,
                0 <= j <= num_vars,
                forall|col: int| #![trigger hyps_c@[out_row * two_n + col]] 0 <= col < j ==>
                    hyps_c@[out_row * two_n + col] == guard_c@[kg * num_vars + col],
                forall|col: int| #![trigger hyps_c@[out_row * two_n + num_vars + col]] 0 <= col < j ==>
                    hyps_c@[out_row * two_n + num_vars + col] == 0i64,
            decreases num_vars - j,
        ))]
        while j < num_vars {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_row_slice_in_bounds(out_row as int, total_rows as int, two_n as int);
                lemma_row_slice_in_bounds(kg as int, m_guard as int, num_vars as int);
            }
            if hyps_c[out_row * two_n + j] != guard_c[kg * num_vars + j] {
                return false;
            }
            if hyps_c[out_row * two_n + num_vars + j] != 0i64 {
                return false;
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| #![trigger hyps_c@[out_row * two_n + col]]
                num_vars <= col < two_n implies hyps_c@[out_row * two_n + col] == 0i64
            by {
                let c2 = col - (num_vars as int);
                assert(0 <= c2 < num_vars);
                assert(out_row * two_n + col == out_row * two_n + num_vars + c2);
            };
        }
        kg += 1;
    }

    // Final `m_step` rows: `step_c[row, 0..2n]`
    let mut ks: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            two_n == 2 * num_vars,
            m_inv == inv_r@.len(),
            m_guard == guard_r@.len(),
            m_step == step_r@.len(),
            m_ig == m_inv + m_guard,
            total_rows == m_ig + m_step,
            inv_c_len == m_inv * num_vars && inv_c@.len() == inv_c_len,
            guard_c_len == m_guard * num_vars && guard_c@.len() == guard_c_len,
            step_c_len == m_step * two_n && step_c@.len() == step_c_len,
            hyps_r@.len() == total_rows,
            expected_c_len == total_rows * two_n,
            hyps_c@.len() == expected_c_len,
            forall|row: int| #![trigger hyps_r@[row]] 0 <= row < m_inv ==> hyps_r@[row] == inv_r@[row],
            forall|row: int, col: int| #![trigger hyps_c@[row * two_n + col]] 0 <= row < m_inv && 0 <= col < num_vars ==>
                hyps_c@[row * two_n + col] == inv_c@[row * num_vars + col],
            forall|row: int, col: int| #![trigger hyps_c@[row * two_n + col]] 0 <= row < m_inv && num_vars <= col < two_n ==>
                hyps_c@[row * two_n + col] == 0i64,
            forall|row: int| #![trigger guard_r@[row]] 0 <= row < m_guard ==> hyps_r@[m_inv + row] == guard_r@[row],
            forall|row: int, col: int| #![trigger hyps_c@[(m_inv + row) * two_n + col]] 0 <= row < m_guard && 0 <= col < num_vars ==>
                hyps_c@[(m_inv + row) * two_n + col] == guard_c@[row * num_vars + col],
            forall|row: int, col: int| #![trigger hyps_c@[(m_inv + row) * two_n + col]] 0 <= row < m_guard && num_vars <= col < two_n ==>
                hyps_c@[(m_inv + row) * two_n + col] == 0i64,
            0 <= ks <= m_step,
            forall|row: int| #![trigger step_r@[row]] 0 <= row < ks ==> hyps_r@[m_ig + row] == step_r@[row],
            forall|row: int, col: int| #![trigger hyps_c@[(m_ig + row) * two_n + col]] 0 <= row < ks && 0 <= col < two_n ==>
                hyps_c@[(m_ig + row) * two_n + col] == step_c@[row * two_n + col],
        decreases m_step - ks,
    ))]
    while ks < m_step {
        let out_row = m_ig + ks;
        if hyps_r[out_row] != step_r[ks] {
            return false;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                two_n == 2 * num_vars,
                0 <= ks < m_step,
                out_row == m_ig + ks,
                out_row < total_rows,
                step_c_len == m_step * two_n && step_c@.len() == step_c_len,
                expected_c_len == total_rows * two_n,
                hyps_c@.len() == expected_c_len,
                0 <= j <= two_n,
                forall|col: int| #![trigger hyps_c@[out_row * two_n + col]] 0 <= col < j ==>
                    hyps_c@[out_row * two_n + col] == step_c@[ks * two_n + col],
            decreases two_n - j,
        ))]
        while j < two_n {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_row_slice_in_bounds(out_row as int, total_rows as int, two_n as int);
                lemma_row_slice_in_bounds(ks as int, m_step as int, two_n as int);
            }
            if hyps_c[out_row * two_n + j] != step_c[ks * two_n + j] {
                return false;
            }
            j += 1;
        }
        ks += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: Seq<int>, sp: Seq<int>|
            s.len() == num_vars && sp.len() == num_vars
                && spec_lia_sys_holds(num_vars as int, inv_c@, inv_r@, s)
                && spec_lia_sys_holds(num_vars as int, guard_c@, guard_r@, s)
                && spec_lia_sys_holds(two_n as int, step_c@, step_r@, s + sp)
            implies spec_lia_sys_holds(two_n as int, hyps_c@, hyps_r@, s + sp)
        by {
            let env2 = s + sp;
            assert forall|row: int| #![trigger hyps_r@[row]]
                0 <= row < hyps_r@.len()
                implies spec_eval_int_row(hyps_c@, row, two_n as int, env2) <= (hyps_r@[row] as int)
            by {
                lemma_row_slice_in_bounds(row, total_rows as int, two_n as int);
                if row < m_inv as int {
                    lemma_row_slice_in_bounds(row, m_inv as int, num_vars as int);
                    lemma_eval_int_prefix_zero_tail(
                        hyps_c@, row * (two_n as int), env2, num_vars as int, two_n as int,
                    );
                    lemma_eval_int_prefix_ext(
                        hyps_c@, row * (two_n as int),
                        inv_c@, row * (num_vars as int),
                        env2, s, num_vars as int,
                    );
                    assert(spec_eval_int_row(inv_c@, row, num_vars as int, s) <= (inv_r@[row] as int));
                } else if row < m_ig as int {
                    let g_idx = row - (m_inv as int);
                    assert(row == (m_inv as int) + g_idx);
                    lemma_row_slice_in_bounds(g_idx, m_guard as int, num_vars as int);
                    assert forall|col: int| #![trigger hyps_c@[row * (two_n as int) + col]]
                        num_vars <= col < two_n
                        implies hyps_c@[row * (two_n as int) + col] == 0i64
                    by {
                        assert(hyps_c@[((m_inv as int) + g_idx) * (two_n as int) + col] == 0i64);
                    };
                    assert forall|col: int| #![trigger env2[col]]
                        0 <= col < num_vars
                        implies hyps_c@[row * (two_n as int) + col] == guard_c@[g_idx * (num_vars as int) + col]
                            && env2[col] == s[col]
                    by {
                        assert(hyps_c@[((m_inv as int) + g_idx) * (two_n as int) + col] == guard_c@[g_idx * (num_vars as int) + col]);
                    };
                    lemma_eval_int_prefix_zero_tail(
                        hyps_c@, row * (two_n as int), env2, num_vars as int, two_n as int,
                    );
                    lemma_eval_int_prefix_ext(
                        hyps_c@, row * (two_n as int),
                        guard_c@, g_idx * (num_vars as int),
                        env2, s, num_vars as int,
                    );
                    assert(spec_eval_int_row(guard_c@, g_idx, num_vars as int, s) <= (guard_r@[g_idx] as int));
                } else {
                    let s_idx = row - (m_ig as int);
                    assert(row == (m_ig as int) + s_idx);
                    lemma_row_slice_in_bounds(s_idx, m_step as int, two_n as int);
                    assert forall|col: int| #![trigger env2[col]]
                        0 <= col < two_n
                        implies hyps_c@[row * (two_n as int) + col] == step_c@[s_idx * (two_n as int) + col]
                            && env2[col] == env2[col]
                    by {
                        assert(hyps_c@[((m_ig as int) + s_idx) * (two_n as int) + col] == step_c@[s_idx * (two_n as int) + col]);
                    };
                    lemma_eval_int_prefix_ext(
                        hyps_c@, row * (two_n as int),
                        step_c@, s_idx * (two_n as int),
                        env2, env2, two_n as int,
                    );
                    assert(spec_eval_int_row(step_c@, s_idx, two_n as int, env2) <= (step_r@[s_idx] as int));
                }
            };
        };
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        num_vars > 0,
        row < total_rows,
        inv_c@.len() == total_rows * num_vars,
    ensures
        res ==> (
            goal_c@.len() == num_vars
            && forall|j: int| 0 <= j < num_vars ==> goal_c@[j] == inv_c@[row * num_vars + j]
        ),
))]
fn check_goal_matches_row(
    num_vars: usize,
    total_rows: usize,
    inv_c: &[i64],
    row: usize,
    goal_c: &[i64],
) -> bool {
    let _ = total_rows;
    if goal_c.len() != num_vars {
        return false;
    }
    let inv_c_len = inv_c.len();
    let _ = inv_c_len;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            row < total_rows,
            inv_c_len == total_rows * num_vars,
            inv_c@.len() == inv_c_len,
            goal_c@.len() == num_vars,
            0 <= j <= num_vars,
            forall|col: int| 0 <= col < j ==> goal_c@[col] == inv_c@[row * num_vars + col],
        decreases num_vars - j,
    ))]
    while j < num_vars {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_row_slice_in_bounds(row as int, total_rows as int, num_vars as int);
        }
        if goal_c[j] != inv_c[row * num_vars + j] {
            return false;
        }
        j += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        num_vars > 0,
        two_n == 2 * num_vars,
        row < total_rows,
        inv_c@.len() == total_rows * num_vars,
    ensures
        res ==> (
            goal_c@.len() == two_n
            && (forall|j: int| #![trigger goal_c@[j]] 0 <= j < num_vars ==> goal_c@[j] == 0i64)
            && (forall|j: int| #![trigger goal_c@[num_vars + j]] 0 <= j < num_vars ==> goal_c@[num_vars + j] == inv_c@[row * num_vars + j])
        ),
))]
fn check_goal_matches_next_row(
    num_vars: usize,
    two_n: usize,
    total_rows: usize,
    inv_c: &[i64],
    row: usize,
    goal_c: &[i64],
) -> bool {
    let _ = total_rows;
    if goal_c.len() != two_n {
        return false;
    }
    let inv_c_len = inv_c.len();
    let _ = inv_c_len;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            two_n == 2 * num_vars,
            row < total_rows,
            inv_c_len == total_rows * num_vars,
            inv_c@.len() == inv_c_len,
            goal_c@.len() == two_n,
            0 <= j <= num_vars,
            forall|col: int| #![trigger goal_c@[col]] 0 <= col < j ==> goal_c@[col] == 0i64,
            forall|col: int| #![trigger goal_c@[num_vars + col]] 0 <= col < j ==> goal_c@[num_vars + col] == inv_c@[row * num_vars + col],
        decreases num_vars - j,
    ))]
    while j < num_vars {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_row_slice_in_bounds(row as int, total_rows as int, num_vars as int);
        }
        if goal_c[j] != 0i64 || goal_c[num_vars + j] != inv_c[row * num_vars + j] {
            return false;
        }
        j += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        num_vars > 0,
        v_c@.len() == num_vars,
    ensures
        res ==> (
            goal_c@.len() == num_vars
            && forall|j: int| 0 <= j < num_vars ==> (goal_c@[j] as int) == -(v_c@[j] as int)
        ),
))]
fn check_goal_is_neg_variant(num_vars: usize, v_c: &[i64], goal_c: &[i64]) -> bool {
    if goal_c.len() != num_vars {
        return false;
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            v_c@.len() == num_vars,
            goal_c@.len() == num_vars,
            0 <= j <= num_vars,
            forall|col: int| 0 <= col < j ==> (goal_c@[col] as int) == -(v_c@[col] as int),
        decreases num_vars - j,
    ))]
    while j < num_vars {
        let vj = v_c[j];
        if vj == i64::MIN {
            return false;
        }
        let neg_v = -vj;
        if goal_c[j] != neg_v {
            return false;
        }
        j += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        num_vars > 0,
        two_n == 2 * num_vars,
        v_c@.len() == num_vars,
    ensures
        res ==> (
            goal_c@.len() == two_n
            && (forall|j: int| 0 <= j < num_vars ==> (goal_c@[j] as int) == -(v_c@[j] as int))
            && (forall|j: int| 0 <= j < num_vars ==> goal_c@[num_vars + j] == v_c@[j])
        ),
))]
fn check_goal_is_variant_diff(
    num_vars: usize,
    two_n: usize,
    v_c: &[i64],
    goal_c: &[i64],
) -> bool {
    if goal_c.len() != two_n {
        return false;
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            num_vars > 0,
            two_n == 2 * num_vars,
            v_c@.len() == num_vars,
            goal_c@.len() == two_n,
            0 <= j <= num_vars,
            forall|col: int| 0 <= col < j ==> (goal_c@[col] as int) == -(v_c@[col] as int),
            forall|col: int| 0 <= col < j ==> goal_c@[num_vars + col] == v_c@[col],
        decreases num_vars - j,
    ))]
    while j < num_vars {
        let vj = v_c[j];
        if vj == i64::MIN {
            return false;
        }
        let neg_v = -vj;
        if goal_c[j] != neg_v || goal_c[num_vars + j] != vj {
            return false;
        }
        j += 1;
    }
    true
}

/// Verus-verified inductive loop-invariant triple + fuel-bound checker (`verify_loop_inv_induct_cert`).
///
/// Checks Base (`Pre ==> Inv`), Preservation (`Inv ∧ Guard ∧ Step ==> Inv'`), Fuel Non-Negativity
/// (`Inv ∧ Guard ==> V(s) >= 0`), Strict Fuel Decrease (`Inv ∧ Guard ∧ Step ==> V(s') <= V(s) - 1`),
/// and Exit (`Inv ∧ NotGuard ==> Post`) via bounded structured `LiaFarkasCert` sub-certificates,
/// proving multi-step inductive postcondition and finite termination bound `steps <= V(s0) + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(receipt) => {
                receipt.status == LocalVcEvidenceStatus::LocalVcCheckedUnreplayed
                && !receipt.admitted_for_release
                && !receipt.spec_verified
                && receipt.kind == VcProofCertKind::LoopInvInduct
                && cert.num_vars > 0
                && cert.variant_coeffs@.len() == cert.num_vars
                && cert.post_coeffs@.len() == cert.num_vars
                && forall|s0: Seq<int>, s_final: Seq<int>, steps: nat|
                    s0.len() == cert.num_vars
                        && spec_lia_domain_ok(cert.domain, s0)
                        && spec_lia_sys_holds(cert.num_vars as int, cert.pre_coeffs@, cert.pre_rhs@, s0)
                        && spec_loop_reaches_exit(
                            cert.num_vars as int,
                            cert.domain,
                            cert.guard_coeffs@,
                            cert.guard_rhs@,
                            cert.not_guard_coeffs@,
                            cert.not_guard_rhs@,
                            cert.step_coeffs@,
                            cert.step_rhs@,
                            s0,
                            s_final,
                            steps,
                        )
                    ==> (
                        spec_lia_sys_holds(cert.num_vars as int, cert.inv_coeffs@, cert.inv_rhs@, s_final)
                        && spec_lia_goal_holds(cert.post_coeffs@, cert.post_rhs, s_final)
                        && (steps > 0 ==> (steps as int) <= spec_loop_variant_val(cert.variant_coeffs@, cert.variant_const, s0) + 1)
                    )
            },
            Err(_) => true,
        },
))]
pub fn verify_loop_inv_induct_cert(
    cert: &LoopInvInductCert<'_>,
) -> Result<LocalVcCheckReceipt, VcCertError> {
    let n = cert.num_vars;
    if n == 0 {
        return Err(VcCertError::LoopInvalidStructure);
    }
    let two_n = match n.checked_mul(2) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    let m_pre = cert.pre_rhs.len();
    let m_inv = cert.inv_rhs.len();
    let m_guard = cert.guard_rhs.len();
    let m_not_guard = cert.not_guard_rhs.len();
    let m_step = cert.step_rhs.len();
    if m_inv == 0 || cert.base_certs.len() != m_inv || cert.step_certs.len() != m_inv {
        return Err(VcCertError::LoopInvalidStructure);
    }
    if cert.variant_coeffs.len() != n || cert.post_coeffs.len() != n {
        return Err(VcCertError::DimensionMismatch);
    }
    let exp_pre = match m_pre.checked_mul(n) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    let exp_inv = match m_inv.checked_mul(n) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    let exp_guard = match m_guard.checked_mul(n) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    let exp_ng = match m_not_guard.checked_mul(n) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    let exp_step = match m_step.checked_mul(two_n) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };
    if cert.pre_coeffs.len() != exp_pre
        || cert.inv_coeffs.len() != exp_inv
        || cert.guard_coeffs.len() != exp_guard
        || cert.not_guard_coeffs.len() != exp_ng
        || cert.step_coeffs.len() != exp_step
    {
        return Err(VcCertError::DimensionMismatch);
    }

    // 1. Base case: for every invariant row `r`, check `Pre(s) ==> Inv_r(s)`.
    let mut r_base: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == cert.num_vars && n > 0,
            m_pre == cert.pre_rhs@.len(),
            m_inv == cert.inv_rhs@.len(),
            cert.pre_coeffs@.len() == m_pre * n,
            cert.inv_coeffs@.len() == m_inv * n,
            cert.base_certs@.len() == m_inv,
            0 <= r_base <= m_inv,
            forall|row: int, s: Seq<int>|
                0 <= row < r_base
                    && s.len() == n
                    && spec_lia_domain_ok(cert.domain, s)
                    && spec_lia_sys_holds(n as int, cert.pre_coeffs@, cert.pre_rhs@, s)
                ==> spec_eval_int_row(cert.inv_coeffs@, row, n as int, s) <= (cert.inv_rhs@[row] as int),
        decreases m_inv - r_base,
    ))]
    while r_base < m_inv {
        let bc = &cert.base_certs[r_base];
        if bc.num_vars != n
            || !lia_domain_eq(bc.domain, cert.domain)
            || !slice_eq_i64(bc.hyp_coeffs, cert.pre_coeffs)
            || !slice_eq_i128(bc.hyp_rhs, cert.pre_rhs)
            || !check_goal_matches_row(n, m_inv, cert.inv_coeffs, r_base, bc.goal_coeffs)
            || bc.goal_rhs != cert.inv_rhs[r_base]
        {
            return Err(VcCertError::LoopBaseCertMismatch);
        }
        let _ = verify_lia_farkas_cert(bc)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|s: Seq<int>|
                s.len() == n
                    && spec_lia_domain_ok(cert.domain, s)
                    && spec_lia_sys_holds(n as int, cert.pre_coeffs@, cert.pre_rhs@, s)
                implies spec_eval_int_row(cert.inv_coeffs@, r_base as int, n as int, s)
                    <= (cert.inv_rhs@[r_base as int] as int)
            by {
                assert(spec_lia_sys_holds(bc.num_vars as int, bc.hyp_coeffs@, bc.hyp_rhs@, s));
                assert(spec_lia_goal_holds(bc.goal_coeffs@, bc.goal_rhs, s));
                lemma_row_slice_in_bounds(r_base as int, m_inv as int, n as int);
                lemma_eval_int_prefix_ext(
                    cert.inv_coeffs@, (r_base as int) * (n as int),
                    bc.goal_coeffs@, 0,
                    s, s, n as int,
                );
            };
        }
        r_base += 1;
    }

    // 2. Preservation: for every invariant row `r`, check `Inv(s) ∧ Guard(s) ∧ Step(s, s') ==> Inv_r(s')`.
    let mut r_step: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == cert.num_vars && n > 0 && two_n == 2 * n,
            m_inv == cert.inv_rhs@.len(),
            m_guard == cert.guard_rhs@.len(),
            m_step == cert.step_rhs@.len(),
            cert.inv_coeffs@.len() == m_inv * n,
            cert.guard_coeffs@.len() == m_guard * n,
            cert.step_coeffs@.len() == m_step * two_n,
            cert.step_certs@.len() == m_inv,
            0 <= r_step <= m_inv,
            forall|row: int, s: Seq<int>, sp: Seq<int>|
                0 <= row < r_step
                    && s.len() == n && sp.len() == n
                    && spec_lia_domain_ok(cert.domain, s)
                    && spec_lia_domain_ok(cert.domain, sp)
                    && spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s)
                    && spec_lia_sys_holds(n as int, cert.guard_coeffs@, cert.guard_rhs@, s)
                    && spec_lia_sys_holds(two_n as int, cert.step_coeffs@, cert.step_rhs@, s + sp)
                ==> spec_eval_int_row(cert.inv_coeffs@, row, n as int, sp) <= (cert.inv_rhs@[row] as int),
        decreases m_inv - r_step,
    ))]
    while r_step < m_inv {
        let sc = &cert.step_certs[r_step];
        if sc.num_vars != two_n
            || !lia_domain_eq(sc.domain, cert.domain)
            || !check_step_lia_hyps(
                n,
                two_n,
                cert.inv_coeffs,
                cert.inv_rhs,
                cert.guard_coeffs,
                cert.guard_rhs,
                cert.step_coeffs,
                cert.step_rhs,
                sc.hyp_coeffs,
                sc.hyp_rhs,
            )
            || !check_goal_matches_next_row(n, two_n, m_inv, cert.inv_coeffs, r_step, sc.goal_coeffs)
            || sc.goal_rhs != cert.inv_rhs[r_step]
        {
            return Err(VcCertError::LoopStepCertMismatch);
        }
        let _ = verify_lia_farkas_cert(sc)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|s: Seq<int>, sp: Seq<int>|
                s.len() == n && sp.len() == n
                    && spec_lia_domain_ok(cert.domain, s)
                    && spec_lia_domain_ok(cert.domain, sp)
                    && spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s)
                    && spec_lia_sys_holds(n as int, cert.guard_coeffs@, cert.guard_rhs@, s)
                    && spec_lia_sys_holds(two_n as int, cert.step_coeffs@, cert.step_rhs@, s + sp)
                implies spec_eval_int_row(cert.inv_coeffs@, r_step as int, n as int, sp)
                    <= (cert.inv_rhs@[r_step as int] as int)
            by {
                let env2 = s + sp;
                assert(env2.len() == two_n);
                assert(spec_lia_domain_ok(cert.domain, env2)) by {
                    match cert.domain {
                        LiaVarDomain::NonNegativeU64 => {
                            assert forall|j: int| #![trigger env2[j]] 0 <= j < env2.len() implies env2[j] >= 0 by {
                                if j < n as int {
                                    assert(env2[j] == s[j]);
                                } else {
                                    assert(env2[j] == sp[j - (n as int)]);
                                }
                            };
                        }
                        LiaVarDomain::SignedI64 => {}
                    }
                };
                assert(spec_lia_sys_holds(sc.num_vars as int, sc.hyp_coeffs@, sc.hyp_rhs@, env2));
                assert(spec_lia_goal_holds(sc.goal_coeffs@, sc.goal_rhs, env2));
                lemma_row_slice_in_bounds(r_step as int, m_inv as int, n as int);
                lemma_eval_int_prefix_split_concat(sc.goal_coeffs@, 0, s, sp, n as int, n as int);
                lemma_eval_int_prefix_ext(
                    cert.inv_coeffs@, (r_step as int) * (n as int),
                    sc.goal_coeffs@, n as int,
                    sp, sp, n as int,
                );
            };
        }
        r_step += 1;
    }

    // 3. Variant non-negativity: `Inv(s) ∧ Guard(s) ==> -variant_coeffs . s <= variant_const`.
    let vn = &cert.variant_nonneg_cert;
    if vn.num_vars != n
        || !lia_domain_eq(vn.domain, cert.domain)
        || !check_concat_two_lia_hyps(
            n,
            cert.inv_coeffs,
            cert.inv_rhs,
            cert.guard_coeffs,
            cert.guard_rhs,
            vn.hyp_coeffs,
            vn.hyp_rhs,
        )
        || !check_goal_is_neg_variant(n, cert.variant_coeffs, vn.goal_coeffs)
        || vn.goal_rhs != cert.variant_const
    {
        return Err(VcCertError::LoopVariantNonNegMismatch);
    }
    let _ = verify_lia_farkas_cert(vn)?;

    // 4. Variant strict decrease: `Inv(s) ∧ Guard(s) ∧ Step(s, s') ==> V(s') - V(s) <= -1`.
    let vd = &cert.variant_decrease_cert;
    if vd.num_vars != two_n
        || !lia_domain_eq(vd.domain, cert.domain)
        || !check_step_lia_hyps(
            n,
            two_n,
            cert.inv_coeffs,
            cert.inv_rhs,
            cert.guard_coeffs,
            cert.guard_rhs,
            cert.step_coeffs,
            cert.step_rhs,
            vd.hyp_coeffs,
            vd.hyp_rhs,
        )
        || !check_goal_is_variant_diff(n, two_n, cert.variant_coeffs, vd.goal_coeffs)
        || vd.goal_rhs != -1i128
    {
        return Err(VcCertError::LoopVariantDecreaseMismatch);
    }
    let _ = verify_lia_farkas_cert(vd)?;

    // 5. Exit implication: `Inv(s) ∧ NotGuard(s) ==> Post(s)`.
    let ex = &cert.exit_cert;
    if ex.num_vars != n
        || !lia_domain_eq(ex.domain, cert.domain)
        || !check_concat_two_lia_hyps(
            n,
            cert.inv_coeffs,
            cert.inv_rhs,
            cert.not_guard_coeffs,
            cert.not_guard_rhs,
            ex.hyp_coeffs,
            ex.hyp_rhs,
        )
        || !slice_eq_i64(ex.goal_coeffs, cert.post_coeffs)
        || ex.goal_rhs != cert.post_rhs
    {
        return Err(VcCertError::LoopExitCertMismatch);
    }
    let _ = verify_lia_farkas_cert(ex)?;

    // 6. Compose Base + Preservation + Fuel + Exit into multi-step inductive soundness!
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: Seq<int>|
            s.len() == n
                && spec_lia_domain_ok(cert.domain, s)
                && spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s)
                && spec_lia_sys_holds(n as int, cert.guard_coeffs@, cert.guard_rhs@, s)
            implies spec_loop_variant_val(cert.variant_coeffs@, cert.variant_const, s) >= 0
        by {
            assert(spec_lia_sys_holds(vn.num_vars as int, vn.hyp_coeffs@, vn.hyp_rhs@, s));
            assert(spec_lia_goal_holds(vn.goal_coeffs@, vn.goal_rhs, s));
            lemma_eval_int_prefix_neg(cert.variant_coeffs@, vn.goal_coeffs@, s, n as int);
        };

        assert forall|s: Seq<int>, sp: Seq<int>|
            s.len() == n && sp.len() == n
                && spec_lia_domain_ok(cert.domain, s)
                && spec_lia_domain_ok(cert.domain, sp)
                && spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s)
                && spec_lia_sys_holds(n as int, cert.guard_coeffs@, cert.guard_rhs@, s)
                && spec_lia_sys_holds(two_n as int, cert.step_coeffs@, cert.step_rhs@, s + sp)
            implies spec_loop_variant_val(cert.variant_coeffs@, cert.variant_const, sp)
                <= spec_loop_variant_val(cert.variant_coeffs@, cert.variant_const, s) - 1
        by {
            let env2 = s + sp;
            assert(env2.len() == two_n);
            assert(spec_lia_domain_ok(cert.domain, env2)) by {
                match cert.domain {
                    LiaVarDomain::NonNegativeU64 => {
                        assert forall|j: int| #![trigger env2[j]] 0 <= j < env2.len() implies env2[j] >= 0 by {
                            if j < n as int {
                                assert(env2[j] == s[j]);
                            } else {
                                assert(env2[j] == sp[j - (n as int)]);
                            }
                        };
                    }
                    LiaVarDomain::SignedI64 => {}
                }
            };
            assert(spec_lia_sys_holds(vd.num_vars as int, vd.hyp_coeffs@, vd.hyp_rhs@, env2));
            assert(spec_lia_goal_holds(vd.goal_coeffs@, vd.goal_rhs, env2));
            lemma_eval_int_prefix_diff_concat(vd.goal_coeffs@, cert.variant_coeffs@, s, sp, n as int, n as int);
        };

        assert forall|s: Seq<int>|
            s.len() == n
                && spec_lia_domain_ok(cert.domain, s)
                && spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s)
                && spec_lia_sys_holds(n as int, cert.not_guard_coeffs@, cert.not_guard_rhs@, s)
            implies spec_lia_goal_holds(cert.post_coeffs@, cert.post_rhs, s)
        by {
            assert(spec_lia_sys_holds(ex.num_vars as int, ex.hyp_coeffs@, ex.hyp_rhs@, s));
            assert(spec_lia_goal_holds(ex.goal_coeffs@, ex.goal_rhs, s));
        };

        assert forall|s0: Seq<int>, s_final: Seq<int>, steps: nat|
            s0.len() == n
                && spec_lia_domain_ok(cert.domain, s0)
                && spec_lia_sys_holds(n as int, cert.pre_coeffs@, cert.pre_rhs@, s0)
                && spec_loop_reaches_exit(
                    n as int,
                    cert.domain,
                    cert.guard_coeffs@,
                    cert.guard_rhs@,
                    cert.not_guard_coeffs@,
                    cert.not_guard_rhs@,
                    cert.step_coeffs@,
                    cert.step_rhs@,
                    s0,
                    s_final,
                    steps,
                )
            implies (
                spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s_final)
                && spec_lia_goal_holds(cert.post_coeffs@, cert.post_rhs, s_final)
                && (steps > 0 ==> (steps as int) <= spec_loop_variant_val(cert.variant_coeffs@, cert.variant_const, s0) + 1)
            )
        by {
            assert(spec_lia_sys_holds(n as int, cert.inv_coeffs@, cert.inv_rhs@, s0));
            lemma_loop_inv_induct_multi_step(
                n as int,
                cert.domain,
                cert.inv_coeffs@,
                cert.inv_rhs@,
                cert.guard_coeffs@,
                cert.guard_rhs@,
                cert.not_guard_coeffs@,
                cert.not_guard_rhs@,
                cert.step_coeffs@,
                cert.step_rhs@,
                cert.variant_coeffs@,
                cert.variant_const,
                cert.post_coeffs@,
                cert.post_rhs,
                s0,
                s_final,
                steps,
            );
        };
    }

    let steps_checked = match m_inv.checked_mul(2).and_then(|v| v.checked_add(3)) {
        Some(v) => v,
        None => return Err(VcCertError::ArithmeticOverflow),
    };

    Ok(LocalVcCheckReceipt {
        status: LocalVcEvidenceStatus::LocalVcCheckedUnreplayed,
        admitted_for_release: false,
        spec_verified: false,
        kind: VcProofCertKind::LoopInvInduct,
        steps_checked,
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
        VcProofCert::LiaFarkas(c) => verify_lia_farkas_cert(c),
        VcProofCert::BvCongruence(c) => verify_bv_congruence_cert(c),
        VcProofCert::SliceDisjointFrame(c) => verify_slice_disjoint_frame_cert(c),
        VcProofCert::LoopInvInduct(c) => verify_loop_inv_induct_cert(c),
    }
}
