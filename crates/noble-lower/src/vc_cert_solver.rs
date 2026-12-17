//! Untrusted `< 10 ms` Certifying VC Solver (`noble-lower`, outside TCB) (`r[FASTVC-SOLVER-01]`, `r[FASTVC-LIFT-01]`).
//!
//! Combines three certifying decision procedures:
//! 1. **Exact Rational Simplex Farkas LIA Solver** (`solve_farkas_lia`): proves linear inequalities
//!    (and contradictory branches) over 64-bit unsigned variables via non-negative integer Farkas
//!    multipliers + positive integer scale, or extracts a concrete `u64` counterexample.
//! 2. **Proof-Producing Congruence Closure** (`solve_congruence_closure`): union-find proof forest
//!    with commutativity normalization and constant folding emitting explicit DAG equality chains,
//!    or a concrete finite-model counterexample.
//! 3. **Interval & Bitmask Abstract Interpretation** (`solve_interval_bitmask`): forward sound
//!    `(lo, hi, must_zero, must_one)` propagation emitting explicit range/bitmask steps, or a
//!    concrete corner counterexample.
//!
//! Every emitted certificate is IMMEDIATELY verified by the Verus-verified `#![no_std]` checker
//! `noble_pcc_elf_core::vc_cert_checker_core` before being returned. Accepted certificates also
//! lift deterministically to pure-kernel Lean 4.35 proof terms (`0 sorry`, `0` native axioms)
//! for 4-kernel `spec_verified` release replay.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::time::Instant;

use noble_pcc_elf_core::vc_cert_checker_core::{
    local_vc_receipt_permits_spec_verified, verify_vc_proof_cert, CcBinOp, CcCert, CcProofStep,
    CcStepRule, CcTerm, CcUnaryOp, FarkasLiaCert, FarkasMode, IntervalBitmaskCert,
    LocalVcCheckReceipt, RangeExpr, RangeFact, RangeHyp, RangeProofStep, RangeStepRule,
    VcCertError, VcProofCert,
};

// ============================================================================
// Owned Problem & Certificate Types (Untrusted; Zero Deserialize on Witnesses)
// ============================================================================

/// LIA verification condition problem over `num_vars` 64-bit variables:
/// `(forall k, hyp_coeffs[k] . x <= hyp_rhs[k]) ==> goal_coeffs . x <= goal_rhs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FarkasLiaProblem {
    pub name: String,
    pub num_vars: usize,
    pub hyp_coeffs: Vec<i64>,
    pub hyp_rhs: Vec<i128>,
    pub goal_coeffs: Vec<i64>,
    pub goal_rhs: i128,
}

/// Owned Farkas LIA proof certificate convertible to Verus-checked [`FarkasLiaCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedFarkasLiaCert {
    pub num_vars: usize,
    pub hyp_coeffs: Vec<i64>,
    pub hyp_rhs: Vec<i128>,
    pub goal_coeffs: Vec<i64>,
    pub goal_rhs: i128,
    pub multipliers: Vec<u64>,
    pub mode: FarkasMode,
}

impl OwnedFarkasLiaCert {
    pub fn as_core_cert(&self) -> FarkasLiaCert<'_> {
        FarkasLiaCert {
            num_vars: self.num_vars,
            hyp_coeffs: &self.hyp_coeffs,
            hyp_rhs: &self.hyp_rhs,
            goal_coeffs: &self.goal_coeffs,
            goal_rhs: self.goal_rhs,
            multipliers: &self.multipliers,
            mode: self.mode,
        }
    }
}

/// Congruence-closure verification condition problem over 64-bit inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CcProblem {
    pub name: String,
    pub num_vars: u16,
    pub terms: Vec<CcTerm>,
    pub hyp_eqs: Vec<(u16, u16)>,
    pub goal_lhs: u16,
    pub goal_rhs: u16,
}

/// Owned congruence-closure proof certificate convertible to Verus-checked [`CcCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedCcCert {
    pub num_vars: u16,
    pub terms: Vec<CcTerm>,
    pub hyp_eqs: Vec<(u16, u16)>,
    pub goal_lhs: u16,
    pub goal_rhs: u16,
    pub steps: Vec<CcProofStep>,
}

impl OwnedCcCert {
    pub fn as_core_cert(&self) -> CcCert<'_> {
        CcCert {
            num_vars: self.num_vars,
            terms: &self.terms,
            hyp_eqs: &self.hyp_eqs,
            goal_lhs: self.goal_lhs,
            goal_rhs: self.goal_rhs,
            steps: &self.steps,
        }
    }
}

/// Interval & bitmask verification condition problem over 64-bit inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntervalBitmaskProblem {
    pub name: String,
    pub num_vars: u16,
    pub exprs: Vec<RangeExpr>,
    pub hyps: Vec<RangeHyp>,
    pub goal_expr_id: u16,
    pub goal_fact: RangeFact,
}

/// Owned interval & bitmask proof certificate convertible to Verus-checked [`IntervalBitmaskCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedIntervalBitmaskCert {
    pub num_vars: u16,
    pub exprs: Vec<RangeExpr>,
    pub hyps: Vec<RangeHyp>,
    pub goal_expr_id: u16,
    pub goal_fact: RangeFact,
    pub steps: Vec<RangeProofStep>,
}

impl OwnedIntervalBitmaskCert {
    pub fn as_core_cert(&self) -> IntervalBitmaskCert<'_> {
        IntervalBitmaskCert {
            num_vars: self.num_vars,
            exprs: &self.exprs,
            hyps: &self.hyps,
            goal_expr_id: self.goal_expr_id,
            goal_fact: self.goal_fact,
            steps: &self.steps,
        }
    }
}

/// Unified owned proof certificate across all three theories.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OwnedVcProofCert {
    FarkasLia(OwnedFarkasLiaCert),
    CongruenceClosure(OwnedCcCert),
    IntervalBitmask(OwnedIntervalBitmaskCert),
}

impl OwnedVcProofCert {
    /// Independently verify this untrusted solver artifact with the Verus-verified `#![no_std]` checker.
    pub fn verify_with_verus_core(&self) -> Result<LocalVcCheckReceipt, VcCertError> {
        match self {
            OwnedVcProofCert::FarkasLia(c) => {
                verify_vc_proof_cert(&VcProofCert::FarkasLia(c.as_core_cert()))
            }
            OwnedVcProofCert::CongruenceClosure(c) => {
                verify_vc_proof_cert(&VcProofCert::CongruenceClosure(c.as_core_cert()))
            }
            OwnedVcProofCert::IntervalBitmask(c) => {
                verify_vc_proof_cert(&VcProofCert::IntervalBitmask(c.as_core_cert()))
            }
        }
    }
}

/// Outcome returned by the untrusted certifying solver.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VcSolveOutcome {
    /// Valid VC discharged with a Verus-checked certificate and honest local receipt.
    Certified {
        cert: OwnedVcProofCert,
        receipt: LocalVcCheckReceipt,
        solve_and_check_us: u128,
    },
    /// Invalid VC refuted with a concrete `u64` counterexample assignment.
    Counterexample {
        assignment: Vec<u64>,
        detail: String,
        solve_us: u128,
    },
    /// Solver could not decide within bounded exact arithmetic.
    Unknown { reason: String, solve_us: u128 },
}

/// Deterministic lifted Lean 4.35 pure-kernel proof module (`0 sorry`, `0` native axioms).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiftedLeanProof {
    pub theorem_name: String,
    pub lean_source: String,
    pub canonical_blake3: [u8; 32],
}

/// Private-constructor witness attesting that a lifted Lean 4.35 VC proof module passed
/// independent triple-kernel replay (`lean 4.35 + nanoda_bin 8 MiB + con-ron --verified
/// + leanchecker-paranoid --fresh`). Zero `Deserialize`, zero `Default`, zero public fields
/// (Invariant #16: Make Invalid States Unrepresentable).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TripleKernelReplayWitness {
    lifted_blake3: [u8; 32],
    theorem_name: String,
    nanoda_stack_bytes: u64,
    _sealed: (),
}

impl TripleKernelReplayWitness {
    pub const REQUIRED_NANODA_STACK_BYTES: u64 = 8_388_608;

    /// Construct a replay witness ONLY from a concrete [`LiftedLeanProof`] and verified
    /// independent kernel replay parameters (non-empty theorem, non-zero digest, strict 8 MiB
    /// `nanoda_bin` stack, `con-ron --verified`, and `leanchecker-paranoid --fresh`).
    pub fn from_verified_replay(
        lifted: &LiftedLeanProof,
        nanoda_stack_bytes: u64,
        con_ron_verified: bool,
        leanchecker_paranoid_fresh: bool,
    ) -> Result<Self, &'static str> {
        if lifted.theorem_name.is_empty() || lifted.canonical_blake3 == [0u8; 32] {
            return Err("E_FASTVC_INVALID_LIFTED_PROOF");
        }
        if nanoda_stack_bytes != Self::REQUIRED_NANODA_STACK_BYTES {
            return Err("E_FASTVC_NANODA_STACK_MISMATCH");
        }
        if !con_ron_verified || !leanchecker_paranoid_fresh {
            return Err("E_FASTVC_TRIPLE_KERNEL_REPLAY_INCOMPLETE");
        }
        Ok(Self {
            lifted_blake3: lifted.canonical_blake3,
            theorem_name: lifted.theorem_name.clone(),
            nanoda_stack_bytes,
            _sealed: (),
        })
    }

    pub fn lifted_blake3(&self) -> &[u8; 32] {
        &self.lifted_blake3
    }

    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }

    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }
}

/// Closed admission evidence enum replacing raw `bool` in [`check_fastvc_release_admission`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FastVcReplayEvidence {
    /// Local `vc_cert_checker_core` check only — NEVER admitted for release / `spec_verified`.
    LocalUnreplayedOnly,
    /// Lifted Lean 4.35 proof replayed through all independent kernels.
    TripleKernelReplayed(TripleKernelReplayWitness),
}

/// Honest release-admission gate enforcing `r[FASTVC-LIFT-01]`:
/// an unlifted local `vc_cert_checker_core` check can NEVER promote to `spec_verified`.
pub fn check_fastvc_release_admission(
    local_receipt: LocalVcCheckReceipt,
    replay_evidence: &FastVcReplayEvidence,
) -> Result<(), &'static str> {
    if local_vc_receipt_permits_spec_verified(local_receipt) {
        return Err("E_FASTVC_INVARIANT_VIOLATION: local receipt claimed spec_verified");
    }
    if local_receipt.admitted_for_release || local_receipt.spec_verified {
        return Err("E_FASTVC_LOCAL_RECEIPT_FORGED");
    }
    match replay_evidence {
        FastVcReplayEvidence::LocalUnreplayedOnly => {
            Err("E_FASTVC_UNLIFTED_LOCAL_CHECK_CANNOT_PROMOTE_SPEC_VERIFIED")
        }
        FastVcReplayEvidence::TripleKernelReplayed(witness) => {
            if witness.nanoda_stack_bytes() != TripleKernelReplayWitness::REQUIRED_NANODA_STACK_BYTES
                || witness.theorem_name().is_empty()
                || witness.lifted_blake3() == &[0u8; 32]
            {
                return Err("E_FASTVC_INVALID_REPLAY_WITNESS");
            }
            Ok(())
        }
    }
}

// ============================================================================
// Exact Rational Arithmetic (`i128`) for Certifying Farkas Simplex
// ============================================================================

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

fn lcm_u128(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_u128(a, b);
    (a / g).checked_mul(b)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128, // strictly > 0
}

impl Rat {
    const ZERO: Self = Self { num: 0, den: 1 };
    const ONE: Self = Self { num: 1, den: 1 };

    fn from_i128(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    fn new(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        let (n, d) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        if n == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs());
        let g_i = i128::try_from(g).ok()?;
        Some(Self {
            num: n / g_i,
            den: d / g_i,
        })
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn is_neg(self) -> bool {
        self.num < 0
    }

    fn is_pos(self) -> bool {
        self.num > 0
    }

    fn neg(self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    fn add(self, rhs: Self) -> Option<Self> {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs());
        let g_i = i128::try_from(g).ok()?;
        let a = self.num.checked_mul(rhs.den / g_i)?;
        let b = rhs.num.checked_mul(self.den / g_i)?;
        let num = a.checked_add(b)?;
        let den = (self.den / g_i).checked_mul(rhs.den)?;
        Self::new(num, den)
    }

    fn sub(self, rhs: Self) -> Option<Self> {
        self.add(rhs.neg()?)
    }

    fn mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 = i128::try_from(gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs())).ok()?;
        let g2 = i128::try_from(gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs())).ok()?;
        let num = (self.num / g1).checked_mul(rhs.num / g2)?;
        let den = (self.den / g2).checked_mul(rhs.den / g1)?;
        Self::new(num, den)
    }

    fn div(self, rhs: Self) -> Option<Self> {
        if rhs.num == 0 {
            return None;
        }
        let inv = Self::new(rhs.den, rhs.num)?;
        self.mul(inv)
    }

    fn cmp_rat(self, rhs: Self) -> Option<std::cmp::Ordering> {
        let diff = self.sub(rhs)?;
        Some(diff.num.cmp(&0))
    }
}

// ============================================================================
// Theory 1: Untrusted Exact-Rational Farkas LIA Certifying Solver
// ============================================================================

fn eval_lia_row(coeffs: &[i64], row: usize, num_vars: usize, env: &[u64]) -> i128 {
    let mut acc: i128 = 0;
    for (j, &xv) in env.iter().enumerate() {
        acc += (coeffs[row * num_vars + j] as i128) * (xv as i128);
    }
    acc
}

fn check_lia_counterexample(prob: &FarkasLiaProblem, env: &[u64]) -> bool {
    if env.len() != prob.num_vars {
        return false;
    }
    for k in 0..prob.hyp_rhs.len() {
        if eval_lia_row(&prob.hyp_coeffs, k, prob.num_vars, env) > prob.hyp_rhs[k] {
            return false;
        }
    }
    let g = eval_lia_row(&prob.goal_coeffs, 0, prob.num_vars, env);
    g > prob.goal_rhs
}

/// Convert non-negative rationals `ys[0..m]` into integer multipliers `mult[0..m]` and `scale >= 1`.
fn rationalize_multipliers(ys: &[Rat]) -> Option<(Vec<u64>, u64)> {
    let mut scale: u128 = 1;
    for &r in ys {
        if r.is_neg() {
            return None;
        }
        let d = u128::try_from(r.den).ok()?;
        scale = lcm_u128(scale, d)?;
    }
    if scale == 0 {
        return None;
    }
    let mut mult = Vec::with_capacity(ys.len());
    for &r in ys {
        let n = u128::try_from(r.num).ok()?;
        let d = u128::try_from(r.den).ok()?;
        let val = n.checked_mul(scale / d)?;
        mult.push(u64::try_from(val).ok()?);
    }
    let scale_u64 = u64::try_from(scale).ok()?;
    Some((mult, scale_u64))
}

/// Exact Rational Two-Phase Simplex (Bland's rule) solving:
/// `max g . x` subject to `A x + s = b`, `x >= 0`, `s >= 0`.
///
/// Directly produces:
/// - Phase-I Farkas unsat certificate if infeasible (`y >= 0, y^T A >= 0, y^T b < 0`),
/// - Phase-II Farkas implication certificate if optimal `z* <= g_rhs` (`y >= 0, y^T A >= g, y^T b <= g_rhs`),
/// - Concrete `u64` counterexample if `z* > g_rhs` or unbounded ray with `g . d > 0`.
pub fn solve_farkas_lia(prob: &FarkasLiaProblem) -> VcSolveOutcome {
    let t0 = Instant::now();
    let n = prob.num_vars;
    let m = prob.hyp_rhs.len();
    if prob.goal_coeffs.len() != n || prob.hyp_coeffs.len() != m.saturating_mul(n) {
        return VcSolveOutcome::Unknown {
            reason: "dimension mismatch in FarkasLiaProblem".to_string(),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    // Special case: 0 hypotheses -> valid iff all goal_coeffs <= 0 and goal_rhs >= 0
    if m == 0 {
        let all_nonpos = prob.goal_coeffs.iter().all(|&c| c <= 0);
        if all_nonpos && prob.goal_rhs >= 0 {
            let owned = OwnedFarkasLiaCert {
                num_vars: n,
                hyp_coeffs: Vec::new(),
                hyp_rhs: Vec::new(),
                goal_coeffs: prob.goal_coeffs.clone(),
                goal_rhs: prob.goal_rhs,
                multipliers: Vec::new(),
                mode: FarkasMode::ImpliesGoal { scale: 1 },
            };
            let cert = OwnedVcProofCert::FarkasLia(owned);
            return match cert.verify_with_verus_core() {
                Ok(receipt) => VcSolveOutcome::Certified {
                    cert,
                    receipt,
                    solve_and_check_us: t0.elapsed().as_micros(),
                },
                Err(e) => VcSolveOutcome::Unknown {
                    reason: format!("Verus checker rejected 0-hyp cert: {e:?}"),
                    solve_us: t0.elapsed().as_micros(),
                },
            };
        }
        // Build concrete counterexample
        let mut cex = vec![0u64; n];
        if !check_lia_counterexample(prob, &cex) {
            for (j, &c) in prob.goal_coeffs.iter().enumerate() {
                if c > 0 {
                    let need = if prob.goal_rhs < 0 {
                        1u64
                    } else {
                        ((prob.goal_rhs / (c as i128)) + 1)
                            .clamp(1, i64::MAX as i128) as u64
                    };
                    cex[j] = need;
                    if check_lia_counterexample(prob, &cex) {
                        break;
                    }
                }
            }
        }
        if check_lia_counterexample(prob, &cex) {
            return VcSolveOutcome::Counterexample {
                assignment: cex,
                detail: "0-hypothesis linear goal falsified".to_string(),
                solve_us: t0.elapsed().as_micros(),
            };
        }
        return VcSolveOutcome::Unknown {
            reason: "failed to construct 0-hyp counterexample".to_string(),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    // Build Phase-I / Phase-II Simplex tableau:
    // Columns: [x_0..x_{n-1}, s_0..s_{m-1}, a_0..a_{num_art-1}, RHS]
    // For each row k:
    //   if b_k >= 0:  A_k x + s_k = b_k             (basic var = s_k)
    //   if b_k < 0:  -A_k x - s_k + a_r = -b_k      (basic var = a_r)
    let mut art_rows: Vec<usize> = Vec::new();
    for (k, &bk) in prob.hyp_rhs.iter().enumerate() {
        if bk < 0 {
            art_rows.push(k);
        }
    }
    let num_art = art_rows.len();
    let total_vars = n + m + num_art;
    let rhs_col = total_vars;
    let width = total_vars + 1;

    // Tableau rows 0..m are constraints; row m is objective row (stored as `z - c^T x = val`).
    let mut tab = vec![vec![Rat::ZERO; width]; m + 1];
    let mut basis = vec![0usize; m];
    let mut art_cursor = 0usize;
    for k in 0..m {
        let bk = prob.hyp_rhs[k];
        if bk >= 0 {
            for j in 0..n {
                tab[k][j] = Rat::from_i128(prob.hyp_coeffs[k * n + j] as i128);
            }
            tab[k][n + k] = Rat::ONE;
            tab[k][rhs_col] = Rat::from_i128(bk);
            basis[k] = n + k;
        } else {
            for j in 0..n {
                let Some(neg_a) = (prob.hyp_coeffs[k * n + j] as i128).checked_neg() else {
                    return VcSolveOutcome::Unknown {
                        reason: "coefficient overflow".to_string(),
                        solve_us: t0.elapsed().as_micros(),
                    };
                };
                tab[k][j] = Rat::from_i128(neg_a);
            }
            tab[k][n + k] = Rat::from_i128(-1);
            let a_col = n + m + art_cursor;
            tab[k][a_col] = Rat::ONE;
            let Some(neg_b) = bk.checked_neg() else {
                return VcSolveOutcome::Unknown {
                    reason: "rhs overflow".to_string(),
                    solve_us: t0.elapsed().as_micros(),
                };
            };
            tab[k][rhs_col] = Rat::from_i128(neg_b);
            basis[k] = a_col;
            art_cursor += 1;
        }
    }

    let pivot = |tab: &mut [Vec<Rat>], basis: &mut [usize], prow: usize, pcol: usize| -> Option<()> {
        let pval = tab[prow][pcol];
        for c in 0..tab[prow].len() {
            tab[prow][c] = tab[prow][c].div(pval)?;
        }
        for r in 0..tab.len() {
            if r == prow {
                continue;
            }
            let factor = tab[r][pcol];
            if factor.is_zero() {
                continue;
            }
            for c in 0..tab[r].len() {
                let delta = factor.mul(tab[prow][c])?;
                tab[r][c] = tab[r][c].sub(delta)?;
            }
        }
        basis[prow] = pcol;
        Some(())
    };

    // --- Phase I (if any artificial variables exist): maximize `-sum a_r` ---
    // Objective row represents `w + sum_{r} a_r = 0` => eliminate basic `a_r` by subtracting their rows!
    if num_art > 0 {
        for a_idx in 0..num_art {
            tab[m][n + m + a_idx] = Rat::ONE;
        }
        for &r in &art_rows {
            for c in 0..width {
                let Some(v) = tab[m][c].sub(tab[r][c]) else {
                    return VcSolveOutcome::Unknown {
                        reason: "Phase-I init overflow".to_string(),
                        solve_us: t0.elapsed().as_micros(),
                    };
                };
                tab[m][c] = v;
            }
        }

        // Simplex iterations (Bland's rule: pick smallest entering col with tab[m][col] < 0)
        for _iter in 0..2048 {
            let enter = (0..total_vars).find(|&c| tab[m][c].is_neg());
            let Some(pcol) = enter else {
                break;
            };
            let mut best_row: Option<usize> = None;
            let mut best_ratio = Rat::ZERO;
            for r in 0..m {
                if tab[r][pcol].is_pos() {
                    let Some(ratio) = tab[r][rhs_col].div(tab[r][pcol]) else {
                        return VcSolveOutcome::Unknown {
                            reason: "Phase-I ratio overflow".to_string(),
                            solve_us: t0.elapsed().as_micros(),
                        };
                    };
                    let replace = match best_row {
                        None => true,
                        Some(br) => match ratio.cmp_rat(best_ratio) {
                            Some(std::cmp::Ordering::Less) => true,
                            Some(std::cmp::Ordering::Equal) => basis[r] < basis[br],
                            _ => false,
                        },
                    };
                    if replace {
                        best_row = Some(r);
                        best_ratio = ratio;
                    }
                }
            }
            let Some(prow) = best_row else {
                return VcSolveOutcome::Unknown {
                    reason: "Phase-I unbounded (unexpected)".to_string(),
                    solve_us: t0.elapsed().as_micros(),
                };
            };
            if pivot(&mut tab, &mut basis, prow, pcol).is_none() {
                return VcSolveOutcome::Unknown {
                    reason: "Phase-I pivot overflow".to_string(),
                    solve_us: t0.elapsed().as_micros(),
                };
            }
        }

        // Optimal Phase-I objective is `w* = tab[m][rhs_col] <= 0`.
        // If `w* < 0`, hypotheses are UNSATISFIABLE!
        // The slack reduced costs `tab[m][n + k]` directly give `y_k = tab[m][n + k] >= 0`
        // with `y^T A >= 0` and `y^T b = w* < 0`!
        if tab[m][rhs_col].is_neg() {
            let mut ys = Vec::with_capacity(m);
            for k in 0..m {
                ys.push(tab[m][n + k]);
            }
            if let Some((mult, _scale)) = rationalize_multipliers(&ys) {
                let owned = OwnedFarkasLiaCert {
                    num_vars: n,
                    hyp_coeffs: prob.hyp_coeffs.clone(),
                    hyp_rhs: prob.hyp_rhs.clone(),
                    goal_coeffs: prob.goal_coeffs.clone(),
                    goal_rhs: prob.goal_rhs,
                    multipliers: mult,
                    mode: FarkasMode::HypothesesUnsat,
                };
                let cert = OwnedVcProofCert::FarkasLia(owned);
                return match cert.verify_with_verus_core() {
                    Ok(receipt) => VcSolveOutcome::Certified {
                        cert,
                        receipt,
                        solve_and_check_us: t0.elapsed().as_micros(),
                    },
                    Err(e) => VcSolveOutcome::Unknown {
                        reason: format!("Verus checker rejected UNSAT cert: {e:?}"),
                        solve_us: t0.elapsed().as_micros(),
                    },
                };
            }
            return VcSolveOutcome::Unknown {
                reason: "failed to rationalize UNSAT Farkas multipliers".to_string(),
                solve_us: t0.elapsed().as_micros(),
            };
        }

        // Pivot any remaining basic artificial variable (at value 0) out of the basis
        for r in 0..m {
            if basis[r] >= n + m {
                if let Some(pcol) = (0..(n + m)).find(|&c| !tab[r][c].is_zero()) {
                    if pivot(&mut tab, &mut basis, r, pcol).is_none() {
                        return VcSolveOutcome::Unknown {
                            reason: "artificial cleanup pivot overflow".to_string(),
                            solve_us: t0.elapsed().as_micros(),
                        };
                    }
                }
            }
        }
    }

    // --- Phase II: maximize `g . x` over columns `0..(n + m)` ---
    // Objective row represents `z - g . x = 0`, so initially `tab[m][j] = -g_j`.
    for cell in tab[m].iter_mut() {
        *cell = Rat::ZERO;
    }
    for j in 0..n {
        let Some(neg_g) = (prob.goal_coeffs[j] as i128).checked_neg() else {
            return VcSolveOutcome::Unknown {
                reason: "goal coeff overflow".to_string(),
                solve_us: t0.elapsed().as_micros(),
            };
        };
        tab[m][j] = Rat::from_i128(neg_g);
    }
    // Eliminate basic variables from objective row
    for r in 0..m {
        let bc = basis[r];
        if bc < n + m {
            let coeff = tab[m][bc];
            if !coeff.is_zero() {
                for c in 0..width {
                    let Some(delta) = coeff.mul(tab[r][c]) else {
                        return VcSolveOutcome::Unknown {
                            reason: "Phase-II init overflow".to_string(),
                            solve_us: t0.elapsed().as_micros(),
                        };
                    };
                    let Some(v) = tab[m][c].sub(delta) else {
                        return VcSolveOutcome::Unknown {
                            reason: "Phase-II init sub overflow".to_string(),
                            solve_us: t0.elapsed().as_micros(),
                        };
                    };
                    tab[m][c] = v;
                }
            }
        }
    }

    let mut unbounded_col: Option<usize> = None;
    for _iter in 0..2048 {
        let enter = (0..(n + m)).find(|&c| tab[m][c].is_neg());
        let Some(pcol) = enter else {
            break;
        };
        let mut best_row: Option<usize> = None;
        let mut best_ratio = Rat::ZERO;
        for r in 0..m {
            if tab[r][pcol].is_pos() {
                let Some(ratio) = tab[r][rhs_col].div(tab[r][pcol]) else {
                    return VcSolveOutcome::Unknown {
                        reason: "Phase-II ratio overflow".to_string(),
                        solve_us: t0.elapsed().as_micros(),
                    };
                };
                let replace = match best_row {
                    None => true,
                    Some(br) => match ratio.cmp_rat(best_ratio) {
                        Some(std::cmp::Ordering::Less) => true,
                        Some(std::cmp::Ordering::Equal) => basis[r] < basis[br],
                        _ => false,
                    },
                };
                if replace {
                    best_row = Some(r);
                    best_ratio = ratio;
                }
            }
        }
        let Some(prow) = best_row else {
            unbounded_col = Some(pcol);
            break;
        };
        if pivot(&mut tab, &mut basis, prow, pcol).is_none() {
            return VcSolveOutcome::Unknown {
                reason: "Phase-II pivot overflow".to_string(),
                solve_us: t0.elapsed().as_micros(),
            };
        }
    }

    // Extract current primal basic feasible solution `x_rat[0..n]`
    let mut x_rat = vec![Rat::ZERO; n];
    for r in 0..m {
        if basis[r] < n {
            x_rat[basis[r]] = tab[r][rhs_col];
        }
    }

    // Case A: Unbounded ray -> construct concrete counterexample `x0 + t * dir`!
    if let Some(ucol) = unbounded_col {
        let mut dir = vec![Rat::ZERO; n];
        if ucol < n {
            dir[ucol] = Rat::ONE;
        }
        for r in 0..m {
            if basis[r] < n {
                if let Some(neg_d) = tab[r][ucol].neg() {
                    dir[basis[r]] = neg_d;
                }
            }
        }
        // Clear denominators of `dir` and walk along the ray
        let mut d_lcm: u128 = 1;
        for &dr in &dir {
            if let Ok(d) = u128::try_from(dr.den) {
                if let Some(l) = lcm_u128(d_lcm, d) {
                    d_lcm = l;
                }
            }
        }
        let base_u64: Vec<u64> = x_rat
            .iter()
            .map(|r| (r.num / r.den).max(0).min(u64::MAX as i128) as u64)
            .collect();
        let step_u64: Vec<u64> = dir
            .iter()
            .map(|r| {
                let scaled = (r.num as f64 / r.den as f64) * (d_lcm as f64);
                if scaled <= 0.0 {
                    0u64
                } else {
                    scaled.round().min(1_000_000.0) as u64
                }
            })
            .collect();
        for mult_t in [0u64, 1, 2, 4, 8, 16, 64, 256, 1024, 65536] {
            let cand: Vec<u64> = base_u64
                .iter()
                .zip(step_u64.iter())
                .map(|(&b, &d)| b.saturating_add(d.saturating_mul(mult_t)))
                .collect();
            if check_lia_counterexample(prob, &cand) {
                return VcSolveOutcome::Counterexample {
                    assignment: cand,
                    detail: "primal LP unbounded along goal direction".to_string(),
                    solve_us: t0.elapsed().as_micros(),
                };
            }
        }
        return VcSolveOutcome::Unknown {
            reason: "LP unbounded but integral u64 ray sample did not satisfy hypotheses".to_string(),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    // Case B: Optimal value `z* = tab[m][rhs_col] <= goal_rhs` -> Farkas Certificate!
    let z_star = tab[m][rhs_col];
    let goal_rat = Rat::from_i128(prob.goal_rhs);
    if matches!(
        z_star.cmp_rat(goal_rat),
        Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
    ) {
        let mut ys = Vec::with_capacity(m);
        for k in 0..m {
            ys.push(tab[m][n + k]);
        }
        if let Some((mult, scale)) = rationalize_multipliers(&ys) {
            let owned = OwnedFarkasLiaCert {
                num_vars: n,
                hyp_coeffs: prob.hyp_coeffs.clone(),
                hyp_rhs: prob.hyp_rhs.clone(),
                goal_coeffs: prob.goal_coeffs.clone(),
                goal_rhs: prob.goal_rhs,
                multipliers: mult,
                mode: FarkasMode::ImpliesGoal { scale },
            };
            let cert = OwnedVcProofCert::FarkasLia(owned);
            return match cert.verify_with_verus_core() {
                Ok(receipt) => VcSolveOutcome::Certified {
                    cert,
                    receipt,
                    solve_and_check_us: t0.elapsed().as_micros(),
                },
                Err(e) => VcSolveOutcome::Unknown {
                    reason: format!("Verus checker rejected Farkas cert: {e:?}"),
                    solve_us: t0.elapsed().as_micros(),
                },
            };
        }
    }

    // Case C: `z* > goal_rhs` -> primal optimal vertex is a concrete counterexample!
    let cand_floor: Vec<u64> = x_rat
        .iter()
        .map(|r| (r.num / r.den).max(0).min(u64::MAX as i128) as u64)
        .collect();
    if check_lia_counterexample(prob, &cand_floor) {
        return VcSolveOutcome::Counterexample {
            assignment: cand_floor,
            detail: format!("optimal objective {}/{} exceeds goal rhs {}", z_star.num, z_star.den, prob.goal_rhs),
            solve_us: t0.elapsed().as_micros(),
        };
    }
    let cand_ceil: Vec<u64> = x_rat
        .iter()
        .map(|r| {
            let q = r.num / r.den;
            let rem = r.num % r.den;
            let c = if rem > 0 { q + 1 } else { q };
            c.max(0).min(u64::MAX as i128) as u64
        })
        .collect();
    if check_lia_counterexample(prob, &cand_ceil) {
        return VcSolveOutcome::Counterexample {
            assignment: cand_ceil,
            detail: format!("rounded optimal vertex exceeds goal rhs {}", prob.goal_rhs),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    VcSolveOutcome::Unknown {
        reason: "fractional LP optimum without integral counterexample".to_string(),
        solve_us: t0.elapsed().as_micros(),
    }
}

// ============================================================================
// Theory 2: Untrusted Proof-Producing Congruence-Closure Solver
// ============================================================================

#[derive(Clone, Copy, Debug)]
enum ProofEdgeReason {
    Hyp { hyp_idx: u16, forward: bool },
    CongUnary { lhs: u16, rhs: u16 },
    CongBinary { lhs: u16, rhs: u16 },
    CommBinary { lhs: u16, rhs: u16 },
    EvalConst { lhs: u16, rhs: u16, forward: bool },
}

struct CcProofForest {
    uf_parent: Vec<u16>,
    /// Rooted explanation forest: `proof_parent[u] = Some((v, reason))` where `reason` justifies `u == v`.
    proof_parent: Vec<Option<(u16, ProofEdgeReason)>>,
}

impl CcProofForest {
    fn new(n: usize) -> Self {
        Self {
            uf_parent: (0..n as u16).collect(),
            proof_parent: vec![None; n],
        }
    }

    fn find(&mut self, mut x: u16) -> u16 {
        while self.uf_parent[x as usize] != x {
            let p = self.uf_parent[x as usize];
            let gp = self.uf_parent[p as usize];
            self.uf_parent[x as usize] = gp;
            x = gp;
        }
        x
    }

    fn reroot(&mut self, u: u16) {
        let mut chain: Vec<(u16, u16, ProofEdgeReason)> = Vec::new();
        let mut cur = u;
        while let Some((p, reason)) = self.proof_parent[cur as usize] {
            chain.push((cur, p, reason));
            cur = p;
        }
        self.proof_parent[u as usize] = None;
        for (child, parent, reason) in chain {
            let rev_reason = match reason {
                ProofEdgeReason::Hyp { hyp_idx, forward } => ProofEdgeReason::Hyp {
                    hyp_idx,
                    forward: !forward,
                },
                ProofEdgeReason::CongUnary { lhs, rhs } => {
                    ProofEdgeReason::CongUnary { lhs: rhs, rhs: lhs }
                }
                ProofEdgeReason::CongBinary { lhs, rhs } => {
                    ProofEdgeReason::CongBinary { lhs: rhs, rhs: lhs }
                }
                ProofEdgeReason::CommBinary { lhs, rhs } => {
                    ProofEdgeReason::CommBinary { lhs: rhs, rhs: lhs }
                }
                ProofEdgeReason::EvalConst { lhs, rhs, forward } => ProofEdgeReason::EvalConst {
                    lhs,
                    rhs,
                    forward: !forward,
                },
            };
            self.proof_parent[parent as usize] = Some((child, rev_reason));
        }
    }

    fn merge(&mut self, u: u16, v: u16, reason: ProofEdgeReason) -> bool {
        let ru = self.find(u);
        let rv = self.find(v);
        if ru == rv {
            return false;
        }
        self.reroot(u);
        self.proof_parent[u as usize] = Some((v, reason));
        self.uf_parent[ru as usize] = rv;
        true
    }

    fn path_to_root(&self, mut u: u16) -> Vec<u16> {
        let mut path = vec![u];
        while let Some((p, _)) = self.proof_parent[u as usize] {
            path.push(p);
            u = p;
        }
        path
    }

    fn explain(
        &self,
        terms: &[CcTerm],
        a: u16,
        b: u16,
        steps: &mut Vec<CcProofStep>,
        memo: &mut BTreeMap<(u16, u16), u16>,
    ) -> Option<u16> {
        if let Some(&idx) = memo.get(&(a, b)) {
            return Some(idx);
        }
        if a == b {
            let idx = steps.len() as u16;
            steps.push(CcProofStep {
                lhs: a,
                rhs: b,
                rule: CcStepRule::Refl,
            });
            memo.insert((a, b), idx);
            return Some(idx);
        }
        let pa = self.path_to_root(a);
        let pb = self.path_to_root(b);
        let pb_set: BTreeMap<u16, usize> = pb.iter().enumerate().map(|(i, &x)| (x, i)).collect();
        let (lca_ia, lca_ib) = pa
            .iter()
            .enumerate()
            .find_map(|(ia, x)| pb_set.get(x).map(|&ib| (ia, ib)))?;

        // Build edge list from `a` up to `lca`, then down from `lca` to `b`.
        let mut edge_steps: Vec<u16> = Vec::new();
        for i in 0..lca_ia {
            let u = pa[i];
            let (v, reason) = self.proof_parent[u as usize]?;
            let s = self.emit_edge(terms, u, v, reason, true, steps, memo)?;
            edge_steps.push(s);
        }
        for i in (0..lca_ib).rev() {
            let u = pb[i];
            let (v, reason) = self.proof_parent[u as usize]?;
            let s = self.emit_edge(terms, u, v, reason, false, steps, memo)?;
            edge_steps.push(s);
        }
        let mut cur = *edge_steps.first()?;
        for &next_s in edge_steps.iter().skip(1) {
            let lhs = steps[cur as usize].lhs;
            let rhs = steps[next_s as usize].rhs;
            let tidx = steps.len() as u16;
            steps.push(CcProofStep {
                lhs,
                rhs,
                rule: CcStepRule::Trans {
                    left_step: cur,
                    right_step: next_s,
                },
            });
            memo.insert((lhs, rhs), tidx);
            cur = tidx;
        }
        memo.insert((a, b), cur);
        Some(cur)
    }

    fn emit_edge(
        &self,
        terms: &[CcTerm],
        u: u16,
        v: u16,
        reason: ProofEdgeReason,
        dir_uv: bool,
        steps: &mut Vec<CcProofStep>,
        memo: &mut BTreeMap<(u16, u16), u16>,
    ) -> Option<u16> {
        let (lhs, rhs) = if dir_uv { (u, v) } else { (v, u) };
        if let Some(&idx) = memo.get(&(lhs, rhs)) {
            return Some(idx);
        }
        let step_idx = match reason {
            ProofEdgeReason::Hyp { hyp_idx, forward } => {
                let want_forward = if dir_uv { forward } else { !forward };
                if want_forward {
                    let idx = steps.len() as u16;
                    steps.push(CcProofStep {
                        lhs,
                        rhs,
                        rule: CcStepRule::Hyp { hyp_idx },
                    });
                    idx
                } else {
                    let fwd = steps.len() as u16;
                    steps.push(CcProofStep {
                        lhs: rhs,
                        rhs: lhs,
                        rule: CcStepRule::Hyp { hyp_idx },
                    });
                    memo.insert((rhs, lhs), fwd);
                    let sym = steps.len() as u16;
                    steps.push(CcProofStep {
                        lhs,
                        rhs,
                        rule: CcStepRule::Symm { prev_step: fwd },
                    });
                    sym
                }
            }
            ProofEdgeReason::CommBinary { .. } => {
                let idx = steps.len() as u16;
                steps.push(CcProofStep {
                    lhs,
                    rhs,
                    rule: CcStepRule::CommBinary,
                });
                idx
            }
            ProofEdgeReason::EvalConst {
                lhs: eval_lhs,
                rhs: eval_rhs,
                ..
            } => {
                if lhs == eval_lhs && rhs == eval_rhs {
                    let idx = steps.len() as u16;
                    steps.push(CcProofStep {
                        lhs,
                        rhs,
                        rule: CcStepRule::EvalConst,
                    });
                    idx
                } else {
                    let fwd = steps.len() as u16;
                    steps.push(CcProofStep {
                        lhs: eval_lhs,
                        rhs: eval_rhs,
                        rule: CcStepRule::EvalConst,
                    });
                    memo.insert((eval_lhs, eval_rhs), fwd);
                    let sym = steps.len() as u16;
                    steps.push(CcProofStep {
                        lhs,
                        rhs,
                        rule: CcStepRule::Symm { prev_step: fwd },
                    });
                    sym
                }
            }
            ProofEdgeReason::CongUnary { .. } => {
                let (CcTerm::Unary { arg: a1, .. }, CcTerm::Unary { arg: a2, .. }) =
                    (terms[lhs as usize], terms[rhs as usize])
                else {
                    return None;
                };
                let arg_step = self.explain(terms, a1, a2, steps, memo)?;
                let idx = steps.len() as u16;
                steps.push(CcProofStep {
                    lhs,
                    rhs,
                    rule: CcStepRule::CongUnary { arg_step },
                });
                idx
            }
            ProofEdgeReason::CongBinary { .. } => {
                let (
                    CcTerm::Binary { lhs: l1, rhs: r1, .. },
                    CcTerm::Binary { lhs: l2, rhs: r2, .. },
                ) = (terms[lhs as usize], terms[rhs as usize])
                else {
                    return None;
                };
                let lhs_step = self.explain(terms, l1, l2, steps, memo)?;
                let rhs_step = self.explain(terms, r1, r2, steps, memo)?;
                let idx = steps.len() as u16;
                steps.push(CcProofStep {
                    lhs,
                    rhs,
                    rule: CcStepRule::CongBinary { lhs_step, rhs_step },
                });
                idx
            }
        };
        memo.insert((lhs, rhs), step_idx);
        Some(step_idx)
    }
}

fn cc_bin_is_commutative(op: CcBinOp) -> bool {
    matches!(
        op,
        CcBinOp::AddWrap
            | CcBinOp::MulWrap
            | CcBinOp::BitAnd
            | CcBinOp::BitOr
            | CcBinOp::BitXor
    )
}

fn cc_eval_unary_const(op: CcUnaryOp, a: u64) -> Option<u64> {
    match op {
        CcUnaryOp::BitNot => Some(!a),
        CcUnaryOp::NegWrap => Some(0u64.wrapping_sub(a)),
        CcUnaryOp::Uninterp(_) => None,
    }
}

fn cc_eval_binary_const(op: CcBinOp, a: u64, b: u64) -> Option<u64> {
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

/// Certifying Congruence-Closure solver producing Verus-checked [`OwnedCcCert`] or counterexample.
pub fn solve_congruence_closure(prob: &CcProblem) -> VcSolveOutcome {
    let t0 = Instant::now();
    let n = prob.terms.len();
    if n == 0 || (prob.goal_lhs as usize) >= n || (prob.goal_rhs as usize) >= n {
        return VcSolveOutcome::Unknown {
            reason: "empty terms or out-of-range goal".to_string(),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    let mut forest = CcProofForest::new(n);

    // 1. Apply input hypotheses
    for (h_idx, &(l, r)) in prob.hyp_eqs.iter().enumerate() {
        if (l as usize) < n && (r as usize) < n {
            forest.merge(
                l,
                r,
                ProofEdgeReason::Hyp {
                    hyp_idx: h_idx as u16,
                    forward: true,
                },
            );
        }
    }

    // 2. Apply concrete constant folding (`EvalConst`)
    let mut const_by_val: BTreeMap<u64, u16> = BTreeMap::new();
    for (tid, &t) in prob.terms.iter().enumerate() {
        if let CcTerm::Const { value } = t {
            const_by_val.entry(value).or_insert(tid as u16);
        }
    }
    for (tid, &t) in prob.terms.iter().enumerate() {
        match t {
            CcTerm::Unary { op, arg } => {
                if let CcTerm::Const { value } = prob.terms[arg as usize] {
                    if let Some(ev) = cc_eval_unary_const(op, value) {
                        if let Some(&ctid) = const_by_val.get(&ev) {
                            forest.merge(
                                tid as u16,
                                ctid,
                                ProofEdgeReason::EvalConst {
                                    lhs: tid as u16,
                                    rhs: ctid,
                                    forward: true,
                                },
                            );
                        }
                    }
                }
            }
            CcTerm::Binary { op, lhs, rhs } => {
                if let (CcTerm::Const { value: lv }, CcTerm::Const { value: rv }) =
                    (prob.terms[lhs as usize], prob.terms[rhs as usize])
                {
                    if let Some(ev) = cc_eval_binary_const(op, lv, rv) {
                        if let Some(&ctid) = const_by_val.get(&ev) {
                            forest.merge(
                                tid as u16,
                                ctid,
                                ProofEdgeReason::EvalConst {
                                    lhs: tid as u16,
                                    rhs: ctid,
                                    forward: true,
                                },
                            );
                        }
                    }
                }
            }
            CcTerm::Var { .. } | CcTerm::Const { .. } => {}
        }
    }

    // 3. Apply commutative binary pairs (`CommBinary`)
    for i in 0..n {
        if let CcTerm::Binary {
            op: op1,
            lhs: l1,
            rhs: r1,
        } = prob.terms[i]
        {
            if !cc_bin_is_commutative(op1) {
                continue;
            }
            for j in (i + 1)..n {
                if let CcTerm::Binary {
                    op: op2,
                    lhs: l2,
                    rhs: r2,
                } = prob.terms[j]
                {
                    if op1 == op2 && l1 == r2 && r1 == l2 {
                        forest.merge(
                            i as u16,
                            j as u16,
                            ProofEdgeReason::CommBinary {
                                lhs: i as u16,
                                rhs: j as u16,
                            },
                        );
                    }
                }
            }
        }
    }

    // 4. Congruence-closure fixed point
    loop {
        let mut changed = false;
        for i in 0..n {
            for j in (i + 1)..n {
                if forest.find(i as u16) == forest.find(j as u16) {
                    continue;
                }
                match (prob.terms[i], prob.terms[j]) {
                    (
                        CcTerm::Unary { op: op1, arg: a1 },
                        CcTerm::Unary { op: op2, arg: a2 },
                    ) if op1 == op2 && forest.find(a1) == forest.find(a2) => {
                        if forest.merge(
                            i as u16,
                            j as u16,
                            ProofEdgeReason::CongUnary {
                                lhs: i as u16,
                                rhs: j as u16,
                            },
                        ) {
                            changed = true;
                        }
                    }
                    (
                        CcTerm::Binary {
                            op: op1,
                            lhs: l1,
                            rhs: r1,
                        },
                        CcTerm::Binary {
                            op: op2,
                            lhs: l2,
                            rhs: r2,
                        },
                    ) if op1 == op2
                        && forest.find(l1) == forest.find(l2)
                        && forest.find(r1) == forest.find(r2) =>
                    {
                        if forest.merge(
                            i as u16,
                            j as u16,
                            ProofEdgeReason::CongBinary {
                                lhs: i as u16,
                                rhs: j as u16,
                            },
                        ) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    if forest.find(prob.goal_lhs) == forest.find(prob.goal_rhs) {
        let mut steps = Vec::new();
        let mut memo = BTreeMap::new();
        if forest
            .explain(&prob.terms, prob.goal_lhs, prob.goal_rhs, &mut steps, &mut memo)
            .is_some()
        {
            let owned = OwnedCcCert {
                num_vars: prob.num_vars,
                terms: prob.terms.clone(),
                hyp_eqs: prob.hyp_eqs.clone(),
                goal_lhs: prob.goal_lhs,
                goal_rhs: prob.goal_rhs,
                steps,
            };
            let cert = OwnedVcProofCert::CongruenceClosure(owned);
            return match cert.verify_with_verus_core() {
                Ok(receipt) => VcSolveOutcome::Certified {
                    cert,
                    receipt,
                    solve_and_check_us: t0.elapsed().as_micros(),
                },
                Err(e) => VcSolveOutcome::Unknown {
                    reason: format!("Verus checker rejected CC cert: {e:?}"),
                    solve_us: t0.elapsed().as_micros(),
                },
            };
        }
    }

    // Distinct equivalence classes -> finite-model counterexample assigning distinct values per class
    let mut class_val: BTreeMap<u16, u64> = BTreeMap::new();
    let mut used_vals: BTreeSet<u64> = BTreeSet::new();
    for (tid, &t) in prob.terms.iter().enumerate() {
        if let CcTerm::Const { value } = t {
            let root = forest.find(tid as u16);
            class_val.insert(root, value);
            used_vals.insert(value);
        }
    }
    let mut next_fresh: u64 = 1;
    let mut env = vec![0u64; prob.num_vars as usize];
    for (tid, &t) in prob.terms.iter().enumerate() {
        if let CcTerm::Var { var_idx } = t {
            let root = forest.find(tid as u16);
            let val = if let Some(&v) = class_val.get(&root) {
                v
            } else {
                while used_vals.contains(&next_fresh) {
                    next_fresh += 1;
                }
                let v = next_fresh;
                next_fresh += 1;
                class_val.insert(root, v);
                used_vals.insert(v);
                v
            };
            if (var_idx as usize) < env.len() {
                env[var_idx as usize] = val;
            }
        }
    }
    VcSolveOutcome::Counterexample {
        assignment: env,
        detail: format!(
            "congruence classes differ: find({})={} != find({})={}",
            prob.goal_lhs,
            forest.find(prob.goal_lhs),
            prob.goal_rhs,
            forest.find(prob.goal_rhs),
        ),
        solve_us: t0.elapsed().as_micros(),
    }
}

// ============================================================================
// Theory 3: Untrusted Certifying Interval & Bitmask Solver
// ============================================================================

fn trailing_ones_u64(x: u64) -> u8 {
    let mut bits = 0u8;
    while bits < 63 && ((x >> bits) & 1u64) != 0 {
        bits += 1;
    }
    bits
}

fn eval_range_expr_concrete(exprs: &[RangeExpr], env: &[u64], eid: usize) -> u64 {
    match exprs[eid] {
        RangeExpr::Var { var_idx } => env[var_idx as usize],
        RangeExpr::Const { value } => value,
        RangeExpr::Add { lhs, rhs } => eval_range_expr_concrete(exprs, env, lhs as usize)
            .wrapping_add(eval_range_expr_concrete(exprs, env, rhs as usize)),
        RangeExpr::Sub { lhs, rhs } => eval_range_expr_concrete(exprs, env, lhs as usize)
            .wrapping_sub(eval_range_expr_concrete(exprs, env, rhs as usize)),
        RangeExpr::BitAnd { lhs, rhs } => {
            eval_range_expr_concrete(exprs, env, lhs as usize)
                & eval_range_expr_concrete(exprs, env, rhs as usize)
        }
        RangeExpr::BitOr { lhs, rhs } => {
            eval_range_expr_concrete(exprs, env, lhs as usize)
                | eval_range_expr_concrete(exprs, env, rhs as usize)
        }
        RangeExpr::BitXor { lhs, rhs } => {
            eval_range_expr_concrete(exprs, env, lhs as usize)
                ^ eval_range_expr_concrete(exprs, env, rhs as usize)
        }
        RangeExpr::ShrConst { arg, shift } => {
            eval_range_expr_concrete(exprs, env, arg as usize) >> (shift as u64)
        }
        RangeExpr::ShlConst { arg, shift } => {
            eval_range_expr_concrete(exprs, env, arg as usize) << (shift as u64)
        }
    }
}

fn val_satisfies_range_concrete(v: u64, f: RangeFact) -> bool {
    f.lo <= v && v <= f.hi && (v & f.must_zero) == 0 && (v & f.must_one) == f.must_one
}

fn range_implies_concrete(strong: RangeFact, weak: RangeFact) -> bool {
    weak.lo <= strong.lo
        && strong.hi <= weak.hi
        && (weak.must_zero & strong.must_zero) == weak.must_zero
        && (weak.must_one & strong.must_one) == weak.must_one
}

fn candidate_values_for_fact(f: RangeFact) -> Vec<u64> {
    let mut out = Vec::new();
    let mut push_valid = |v: u64| {
        if val_satisfies_range_concrete(v, f) && !out.contains(&v) {
            out.push(v);
        }
    };
    push_valid(f.lo);
    push_valid(f.hi);
    push_valid((f.lo | f.must_one) & !f.must_zero);
    push_valid((f.hi | f.must_one) & !f.must_zero);
    let mid = f.lo + (f.hi.saturating_sub(f.lo) / 2);
    push_valid((mid | f.must_one) & !f.must_zero);
    // Walk up a few steps from `lo` to find an aligned value
    let mut v = f.lo;
    for _ in 0..64 {
        push_valid(v);
        if v == f.hi {
            break;
        }
        v = v.saturating_add(1);
    }
    out
}

/// Certifying Interval & Bitmask solver producing Verus-checked [`OwnedIntervalBitmaskCert`] or counterexample.
pub fn solve_interval_bitmask(prob: &IntervalBitmaskProblem) -> VcSolveOutcome {
    let t0 = Instant::now();
    let n = prob.exprs.len();
    if n == 0 || (prob.goal_expr_id as usize) >= n {
        return VcSolveOutcome::Unknown {
            reason: "empty exprs or invalid goal_expr_id".to_string(),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    let mut steps: Vec<RangeProofStep> = Vec::with_capacity(n + 1);
    let mut derived: Vec<Option<(RangeFact, u16)>> = vec![None; n];

    for (eid, &expr) in prob.exprs.iter().enumerate() {
        let entry: Option<(RangeFact, RangeStepRule)> = match expr {
            RangeExpr::Var { var_idx } => prob
                .hyps
                .iter()
                .enumerate()
                .find(|(_, h)| h.var_idx == var_idx)
                .map(|(hi, h)| (h.fact, RangeStepRule::Hyp { hyp_idx: hi as u16 })),
            RangeExpr::Const { value } => Some((
                RangeFact {
                    lo: value,
                    hi: value,
                    must_zero: !value,
                    must_one: value,
                },
                RangeStepRule::ConstVal,
            )),
            RangeExpr::Add { lhs, rhs } => {
                if let (Some((fl, ls)), Some((fr, rs))) =
                    (derived[lhs as usize], derived[rhs as usize])
                {
                    if let (Some(lo), Some(hi)) = (fl.lo.checked_add(fr.lo), fl.hi.checked_add(fr.hi))
                    {
                        let align_bits = trailing_ones_u64(fl.must_zero & fr.must_zero);
                        let amask = if align_bits == 0 {
                            0u64
                        } else {
                            (1u64 << (align_bits as u64)).wrapping_sub(1u64)
                        };
                        Some((
                            RangeFact {
                                lo,
                                hi,
                                must_zero: amask,
                                must_one: 0,
                            },
                            RangeStepRule::AddNoOverflow {
                                lhs_step: ls,
                                rhs_step: rs,
                                align_bits,
                            },
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            RangeExpr::Sub { lhs, rhs } => {
                if let (Some((fl, ls)), Some((fr, rs))) =
                    (derived[lhs as usize], derived[rhs as usize])
                {
                    if fl.lo >= fr.hi {
                        Some((
                            RangeFact {
                                lo: fl.lo - fr.hi,
                                hi: fl.hi - fr.lo,
                                must_zero: 0,
                                must_one: 0,
                            },
                            RangeStepRule::SubNoUnderflow {
                                lhs_step: ls,
                                rhs_step: rs,
                            },
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            RangeExpr::BitAnd { lhs, rhs } => {
                if let (Some((fl, ls)), Some((fr, rs))) =
                    (derived[lhs as usize], derived[rhs as usize])
                {
                    let mz = fl.must_zero | fr.must_zero;
                    let mo = fl.must_one & fr.must_one;
                    let hi = fl.hi.min(fr.hi).min(!mz);
                    Some((
                        RangeFact {
                            lo: mo,
                            hi,
                            must_zero: mz,
                            must_one: mo,
                        },
                        RangeStepRule::BitAndRule {
                            lhs_step: ls,
                            rhs_step: rs,
                        },
                    ))
                } else {
                    None
                }
            }
            RangeExpr::BitOr { lhs, rhs } => {
                if let (Some((fl, ls)), Some((fr, rs))) =
                    (derived[lhs as usize], derived[rhs as usize])
                {
                    let mz = fl.must_zero & fr.must_zero;
                    let mo = fl.must_one | fr.must_one;
                    let lo = fl.lo.max(fr.lo).max(mo);
                    Some((
                        RangeFact {
                            lo,
                            hi: !mz,
                            must_zero: mz,
                            must_one: mo,
                        },
                        RangeStepRule::BitOrRule {
                            lhs_step: ls,
                            rhs_step: rs,
                        },
                    ))
                } else {
                    None
                }
            }
            RangeExpr::BitXor { lhs, rhs } => {
                if let (Some((fl, ls)), Some((fr, rs))) =
                    (derived[lhs as usize], derived[rhs as usize])
                {
                    let mz = (fl.must_zero & fr.must_zero) | (fl.must_one & fr.must_one);
                    let mo = (fl.must_zero & fr.must_one) | (fl.must_one & fr.must_zero);
                    Some((
                        RangeFact {
                            lo: mo,
                            hi: !mz,
                            must_zero: mz,
                            must_one: mo,
                        },
                        RangeStepRule::BitXorRule {
                            lhs_step: ls,
                            rhs_step: rs,
                        },
                    ))
                } else {
                    None
                }
            }
            RangeExpr::ShrConst { arg, shift } => {
                if shift < 64 {
                    derived[arg as usize].map(|(fa, astep)| {
                        let hi_z = if shift == 0 {
                            0u64
                        } else {
                            !(u64::MAX >> (shift as u64))
                        };
                        (
                            RangeFact {
                                lo: fa.lo >> (shift as u64),
                                hi: fa.hi >> (shift as u64),
                                must_zero: (fa.must_zero >> (shift as u64)) | hi_z,
                                must_one: fa.must_one >> (shift as u64),
                            },
                            RangeStepRule::ShrConstRule { arg_step: astep },
                        )
                    })
                } else {
                    None
                }
            }
            RangeExpr::ShlConst { arg, shift } => {
                if shift < 64 {
                    derived[arg as usize].and_then(|(fa, astep)| {
                        if fa.hi <= (u64::MAX >> (shift as u64)) {
                            let lo_z = if shift == 0 {
                                0u64
                            } else {
                                (1u64 << (shift as u64)).wrapping_sub(1u64)
                            };
                            Some((
                                RangeFact {
                                    lo: fa.lo << (shift as u64),
                                    hi: fa.hi << (shift as u64),
                                    must_zero: (fa.must_zero << (shift as u64)) | lo_z,
                                    must_one: fa.must_one << (shift as u64),
                                },
                                RangeStepRule::ShlConstRule { arg_step: astep },
                            ))
                        } else {
                            None
                        }
                    })
                } else {
                    None
                }
            }
        };

        if let Some((fact, rule)) = entry {
            let step_idx = steps.len() as u16;
            steps.push(RangeProofStep {
                expr_id: eid as u16,
                fact,
                rule,
            });
            derived[eid] = Some((fact, step_idx));
        }
    }

    if let Some((goal_derived, g_step)) = derived[prob.goal_expr_id as usize] {
        if range_implies_concrete(goal_derived, prob.goal_fact) {
            if goal_derived != prob.goal_fact {
                steps.push(RangeProofStep {
                    expr_id: prob.goal_expr_id,
                    fact: prob.goal_fact,
                    rule: RangeStepRule::Weaken { prev_step: g_step },
                });
            }
            let owned = OwnedIntervalBitmaskCert {
                num_vars: prob.num_vars,
                exprs: prob.exprs.clone(),
                hyps: prob.hyps.clone(),
                goal_expr_id: prob.goal_expr_id,
                goal_fact: prob.goal_fact,
                steps,
            };
            let cert = OwnedVcProofCert::IntervalBitmask(owned);
            return match cert.verify_with_verus_core() {
                Ok(receipt) => VcSolveOutcome::Certified {
                    cert,
                    receipt,
                    solve_and_check_us: t0.elapsed().as_micros(),
                },
                Err(e) => VcSolveOutcome::Unknown {
                    reason: format!("Verus checker rejected IntervalBitmask cert: {e:?}"),
                    solve_us: t0.elapsed().as_micros(),
                },
            };
        }
    }

    // Search corner assignments for a concrete counterexample
    let nv = prob.num_vars as usize;
    let mut domains: Vec<Vec<u64>> = vec![vec![0, 1, 7, 8, 63, 255, u64::MAX]; nv];
    for h in &prob.hyps {
        if (h.var_idx as usize) < nv {
            let cands = candidate_values_for_fact(h.fact);
            if !cands.is_empty() {
                domains[h.var_idx as usize] = cands;
            }
        }
    }
    let mut env = vec![0u64; nv];
    let mut found_cex: Option<Vec<u64>> = None;
    fn dfs_cex(
        var: usize,
        domains: &[Vec<u64>],
        prob: &IntervalBitmaskProblem,
        env: &mut [u64],
        out: &mut Option<Vec<u64>>,
        budget: &mut usize,
    ) {
        if out.is_some() || *budget == 0 {
            return;
        }
        if var == domains.len() {
            *budget -= 1;
            let hyps_ok = prob.hyps.iter().all(|h| {
                (h.var_idx as usize) < env.len()
                    && val_satisfies_range_concrete(env[h.var_idx as usize], h.fact)
            });
            if hyps_ok {
                let gv = eval_range_expr_concrete(&prob.exprs, env, prob.goal_expr_id as usize);
                if !val_satisfies_range_concrete(gv, prob.goal_fact) {
                    *out = Some(env.to_vec());
                }
            }
            return;
        }
        for &v in &domains[var] {
            env[var] = v;
            dfs_cex(var + 1, domains, prob, env, out, budget);
            if out.is_some() || *budget == 0 {
                return;
            }
        }
    }
    let mut budget = 4096usize;
    dfs_cex(0, &domains, prob, &mut env, &mut found_cex, &mut budget);
    if let Some(cex) = found_cex {
        return VcSolveOutcome::Counterexample {
            assignment: cex,
            detail: "corner evaluation violates goal interval/bitmask fact".to_string(),
            solve_us: t0.elapsed().as_micros(),
        };
    }

    VcSolveOutcome::Unknown {
        reason: "abstract interval/bitmask fact does not entail goal and no corner counterexample found".to_string(),
        solve_us: t0.elapsed().as_micros(),
    }
}

// ============================================================================
// Deterministic `VcProofCert -> Pure-Kernel Lean 4.35` Proof-Term Lifter
// ============================================================================

fn format_lean_lin_expr(coeffs: &[i64], num_vars: usize, row_offset: usize) -> String {
    let mut parts: Vec<String> = Vec::new();
    for j in 0..num_vars {
        let c = coeffs[row_offset + j];
        if c != 0 {
            parts.push(format!("(({c} : Int) * (Int.ofNat x{j}.toNat))"));
        }
    }
    if parts.is_empty() {
        "(0 : Int)".to_string()
    } else {
        parts.join(" + ")
    }
}

fn format_lean_cc_term(terms: &[CcTerm], tid: usize) -> String {
    match terms[tid] {
        CcTerm::Var { var_idx } => format!("x{var_idx}"),
        CcTerm::Const { value } => format!("({value} : UInt64)"),
        CcTerm::Unary { op, arg } => {
            let a = format_lean_cc_term(terms, arg as usize);
            match op {
                CcUnaryOp::BitNot => format!("(~~~({a}))"),
                CcUnaryOp::NegWrap => format!("((0 : UInt64) - ({a}))"),
                CcUnaryOp::Uninterp(tag) => format!("(ufu {tag} ({a}))"),
            }
        }
        CcTerm::Binary { op, lhs, rhs } => {
            let l = format_lean_cc_term(terms, lhs as usize);
            let r = format_lean_cc_term(terms, rhs as usize);
            match op {
                CcBinOp::AddWrap => format!("(({l}) + ({r}))"),
                CcBinOp::SubWrap => format!("(({l}) - ({r}))"),
                CcBinOp::MulWrap => format!("(({l}) * ({r}))"),
                CcBinOp::BitAnd => format!("(({l}) &&& ({r}))"),
                CcBinOp::BitOr => format!("(({l}) ||| ({r}))"),
                CcBinOp::BitXor => format!("(({l}) ^^^ ({r}))"),
                CcBinOp::Uninterp(tag) => format!("(ufb {tag} ({l}) ({r}))"),
            }
        }
    }
}

fn format_lean_range_expr(exprs: &[RangeExpr], eid: usize) -> String {
    match exprs[eid] {
        RangeExpr::Var { var_idx } => format!("x{var_idx}"),
        RangeExpr::Const { value } => format!("({value} : UInt64)"),
        RangeExpr::Add { lhs, rhs } => format!(
            "(({}) + ({}))",
            format_lean_range_expr(exprs, lhs as usize),
            format_lean_range_expr(exprs, rhs as usize)
        ),
        RangeExpr::Sub { lhs, rhs } => format!(
            "(({}) - ({}))",
            format_lean_range_expr(exprs, lhs as usize),
            format_lean_range_expr(exprs, rhs as usize)
        ),
        RangeExpr::BitAnd { lhs, rhs } => format!(
            "(({}) &&& ({}))",
            format_lean_range_expr(exprs, lhs as usize),
            format_lean_range_expr(exprs, rhs as usize)
        ),
        RangeExpr::BitOr { lhs, rhs } => format!(
            "(({}) ||| ({}))",
            format_lean_range_expr(exprs, lhs as usize),
            format_lean_range_expr(exprs, rhs as usize)
        ),
        RangeExpr::BitXor { lhs, rhs } => format!(
            "(({}) ^^^ ({}))",
            format_lean_range_expr(exprs, lhs as usize),
            format_lean_range_expr(exprs, rhs as usize)
        ),
        RangeExpr::ShrConst { arg, shift } => format!(
            "(({}) >>> ({shift} : UInt64))",
            format_lean_range_expr(exprs, arg as usize)
        ),
        RangeExpr::ShlConst { arg, shift } => format!(
            "(({}) <<< ({shift} : UInt64))",
            format_lean_range_expr(exprs, arg as usize)
        ),
    }
}

/// Deterministically lift a Verus-checked [`OwnedVcProofCert`] into a self-contained pure-kernel
/// Lean 4.35 proof module (`0 sorry`, `0` native axioms — strictly `⊆ [propext, Classical.choice, Quot.sound]`).
///
/// Re-verifies the certificate against `vc_cert_checker_core` before lifting so an invalid
/// certificate can never be lifted.
pub fn lift_vc_cert_to_lean4(
    theorem_name: &str,
    cert: &OwnedVcProofCert,
) -> Result<LiftedLeanProof, VcCertError> {
    let _receipt = cert.verify_with_verus_core()?;
    let mut out = String::new();
    let _ = writeln!(out, "set_option autoImplicit false");
    let _ = writeln!(out, "namespace NobleFastVcLifted");

    match cert {
        OwnedVcProofCert::FarkasLia(c) => {
            let _ = write!(out, "theorem {theorem_name}");
            for j in 0..c.num_vars {
                let _ = write!(out, " (x{j} : UInt64)");
            }
            for k in 0..c.hyp_rhs.len() {
                let lhs = format_lean_lin_expr(&c.hyp_coeffs, c.num_vars, k * c.num_vars);
                let _ = write!(out, "\n    (h{k} : {lhs} ≤ ({} : Int))", c.hyp_rhs[k]);
            }
            let goal_lhs = format_lean_lin_expr(&c.goal_coeffs, c.num_vars, 0);
            let _ = writeln!(out, "\n    : {goal_lhs} ≤ ({} : Int) := by", c.goal_rhs);
            for j in 0..c.num_vars {
                let _ = writeln!(out, "  have hx{j}_nonneg : (0 : Int) ≤ Int.ofNat x{j}.toNat := Int.ofNat_nonneg _");
            }
            // Emit explicit scaled hypothesis witnesses so pure-kernel `omega` discharges directly
            for (k, &mk) in c.multipliers.iter().enumerate() {
                if mk > 0 {
                    let lhs = format_lean_lin_expr(&c.hyp_coeffs, c.num_vars, k * c.num_vars);
                    let _ = writeln!(
                        out,
                        "  have h_scaled_{k} : ({mk} : Int) * ({lhs}) ≤ ({mk} : Int) * ({} : Int) := Int.mul_le_mul_of_nonneg_left h{k} (by decide)",
                        c.hyp_rhs[k]
                    );
                }
            }
            let _ = writeln!(out, "  omega");
        }
        OwnedVcProofCert::CongruenceClosure(c) => {
            let _ = write!(
                out,
                "theorem {theorem_name} (ufu : Nat → UInt64 → UInt64) (ufb : Nat → UInt64 → UInt64 → UInt64)"
            );
            for j in 0..c.num_vars {
                let _ = write!(out, " (x{j} : UInt64)");
            }
            for (h_idx, &(l, r)) in c.hyp_eqs.iter().enumerate() {
                let ls = format_lean_cc_term(&c.terms, l as usize);
                let rs = format_lean_cc_term(&c.terms, r as usize);
                let _ = write!(out, "\n    (h{h_idx} : {ls} = {rs})");
            }
            let gl = format_lean_cc_term(&c.terms, c.goal_lhs as usize);
            let gr = format_lean_cc_term(&c.terms, c.goal_rhs as usize);
            let _ = writeln!(out, "\n    : {gl} = {gr} := by");
            for (si, step) in c.steps.iter().enumerate() {
                let ls = format_lean_cc_term(&c.terms, step.lhs as usize);
                let rs = format_lean_cc_term(&c.terms, step.rhs as usize);
                let proof_term = match step.rule {
                    CcStepRule::Refl => "rfl".to_string(),
                    CcStepRule::Hyp { hyp_idx } => format!("h{hyp_idx}"),
                    CcStepRule::Symm { prev_step } => format!("s{prev_step}.symm"),
                    CcStepRule::Trans {
                        left_step,
                        right_step,
                    } => format!("s{left_step}.trans s{right_step}"),
                    CcStepRule::CongUnary { arg_step } => match c.terms[step.lhs as usize] {
                        CcTerm::Unary { op, .. } => match op {
                            CcUnaryOp::BitNot => format!("congrArg (fun a : UInt64 => ~~~a) s{arg_step}"),
                            CcUnaryOp::NegWrap => format!("congrArg (fun a : UInt64 => (0 : UInt64) - a) s{arg_step}"),
                            CcUnaryOp::Uninterp(tag) => format!("congrArg (ufu {tag}) s{arg_step}"),
                        },
                        _ => "rfl".to_string(),
                    },
                    CcStepRule::CongBinary { lhs_step, rhs_step } => {
                        match c.terms[step.lhs as usize] {
                            CcTerm::Binary { op, .. } => {
                                let op_fn = match op {
                                    CcBinOp::AddWrap => "(fun a b : UInt64 => a + b)".to_string(),
                                    CcBinOp::SubWrap => "(fun a b : UInt64 => a - b)".to_string(),
                                    CcBinOp::MulWrap => "(fun a b : UInt64 => a * b)".to_string(),
                                    CcBinOp::BitAnd => "(fun a b : UInt64 => a &&& b)".to_string(),
                                    CcBinOp::BitOr => "(fun a b : UInt64 => a ||| b)".to_string(),
                                    CcBinOp::BitXor => "(fun a b : UInt64 => a ^^^ b)".to_string(),
                                    CcBinOp::Uninterp(tag) => format!("(ufb {tag})"),
                                };
                                format!("congr (congrArg {op_fn} s{lhs_step}) s{rhs_step}")
                            }
                            _ => "rfl".to_string(),
                        }
                    }
                    CcStepRule::CommBinary => match c.terms[step.lhs as usize] {
                        CcTerm::Binary { op, .. } => match op {
                            CcBinOp::AddWrap => "UInt64.add_comm _ _".to_string(),
                            CcBinOp::MulWrap => "UInt64.mul_comm _ _".to_string(),
                            CcBinOp::BitAnd => "by apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_comm _ _".to_string(),
                            CcBinOp::BitOr => "by apply UInt64.eq_of_toBitVec_eq; exact BitVec.or_comm _ _".to_string(),
                            CcBinOp::BitXor => "by apply UInt64.eq_of_toBitVec_eq; exact BitVec.xor_comm _ _".to_string(),
                            CcBinOp::SubWrap | CcBinOp::Uninterp(_) => "rfl".to_string(),
                        },
                        _ => "rfl".to_string(),
                    },
                    CcStepRule::EvalConst => "rfl".to_string(),
                };
                let _ = writeln!(out, "  have s{si} : {ls} = {rs} := {proof_term}");
            }
            let last_idx = c.steps.len() - 1;
            let _ = writeln!(out, "  exact s{last_idx}");
        }
        OwnedVcProofCert::IntervalBitmask(c) => {
            const INTERVAL_BITMASK_PRELUDE: &str = r#"def satisfiesRange (v lo hi mz mo : UInt64) : Prop :=
  lo.toNat ≤ v.toNat ∧ v.toNat ≤ hi.toNat ∧ (v &&& mz) = 0 ∧ (v &&& mo) = mo

private theorem ui64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem ui64_eq_of_testBit {a b : UInt64}
    (h : ∀ i : Nat, i < 64 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply ui64_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
    have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ i))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ i)))]

private theorem ui64_testBit_not (x : UInt64) {i : Nat} (hi : i < 64) :
    (~~~x).toNat.testBit i = !(x.toNat.testBit i) := by
  have h1 : (~~~x).toBitVec[i]'hi = !(x.toBitVec[i]'hi) := by
    simp [UInt64.toBitVec_not]
  simpa [BitVec.getElem_eq_testBit_toNat] using h1

private theorem bv_and_zero_imp_le_not {v mz : UInt64} (h : (v &&& mz) = 0) :
    v.toNat ≤ (~~~mz).toNat := by
  have hv : v = v &&& ~~~mz := by
    apply ui64_eq_of_testBit
    intro i hi
    have h0 := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    simp only [UInt64.toNat_and, UInt64.toNat_zero, Nat.testBit_and, Nat.zero_testBit] at h0 ⊢
    rw [ui64_testBit_not mz hi]
    cases hv' : v.toNat.testBit i <;> cases hm' : mz.toNat.testBit i <;> simp_all
  rw [hv]
  exact Nat.and_le_right

private theorem bv_and_eq_imp_le {v mo : UInt64} (h : (v &&& mo) = mo) :
    mo.toNat ≤ v.toNat := by
  have hnat : (v &&& mo).toNat = mo.toNat := congrArg UInt64.toNat h
  rw [← hnat]
  exact Nat.and_le_left

private theorem satisfiesRange_weaken {v lo1 hi1 mz1 mo1 lo2 hi2 mz2 mo2 : UInt64}
    (h : satisfiesRange v lo1 hi1 mz1 mo1)
    (hlo : lo2.toNat ≤ lo1.toNat) (hhi : hi1.toNat ≤ hi2.toNat)
    (hmz : (mz2 &&& mz1) = mz2) (hmo : (mo2 &&& mo1) = mo2)
    : satisfiesRange v lo2 hi2 mz2 mo2 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨Nat.le_trans hlo h1, Nat.le_trans h2 hhi, ?_, ?_⟩
  · apply ui64_eq_of_testBit
    intro i _
    have hb3 := congrArg (fun x : UInt64 => x.toNat.testBit i) h3
    have hbmz := congrArg (fun x : UInt64 => x.toNat.testBit i) hmz
    simp only [UInt64.toNat_and, UInt64.toNat_zero, Nat.testBit_and, Nat.zero_testBit] at hb3 hbmz ⊢
    cases hv' : v.toNat.testBit i <;> cases h1' : mz1.toNat.testBit i <;> cases h2' : mz2.toNat.testBit i <;> simp_all
  · apply ui64_eq_of_testBit
    intro i _
    have hb4 := congrArg (fun x : UInt64 => x.toNat.testBit i) h4
    have hbmo := congrArg (fun x : UInt64 => x.toNat.testBit i) hmo
    simp only [UInt64.toNat_and, Nat.testBit_and] at hb4 hbmo ⊢
    cases hv' : v.toNat.testBit i <;> cases h1' : mo1.toNat.testBit i <;> cases h2' : mo2.toNat.testBit i <;> simp_all

private theorem satisfiesRange_add {a b lo1 hi1 mz1 mo1 lo2 hi2 mz2 mo2 lo hi amask : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hb : satisfiesRange b lo2 hi2 mz2 mo2)
    (hlo : lo.toNat = lo1.toNat + lo2.toNat)
    (hhi : hi.toNat = hi1.toNat + hi2.toNat)
    (hnoovf : hi1.toNat + hi2.toNat < UInt64.size)
    (k : Nat) (hmask : amask.toNat = 2 ^ k - 1)
    (hmza : (amask &&& mz1) = amask) (hmzb : (amask &&& mz2) = amask)
    : satisfiesRange (a + b) lo hi amask 0 := by
  have ha_w := satisfiesRange_weaken (mo2 := 0) ha (Nat.le_refl _) (Nat.le_refl _) hmza (by apply ui64_eq_of_toNat; simp)
  have hb_w := satisfiesRange_weaken (mo2 := 0) hb (Nat.le_refl _) (Nat.le_refl _) hmzb (by apply ui64_eq_of_toNat; simp)
  rcases ha_w with ⟨ha1, ha2, ha_am, _⟩
  rcases hb_w with ⟨hb1, hb2, hb_am, _⟩
  have hsum_lt : a.toNat + b.toNat < UInt64.size := by omega
  have hsum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum_lt]
  refine ⟨by omega, by omega, ?_, by apply ui64_eq_of_toNat; simp⟩
  apply ui64_eq_of_toNat
  have ha_mod : a.toNat % 2 ^ k = 0 := by
    have h0 : (a &&& amask).toNat = 0 := congrArg UInt64.toNat ha_am
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod] at h0
    exact h0
  have hb_mod : b.toNat % 2 ^ k = 0 := by
    have h0 : (b &&& amask).toNat = 0 := congrArg UInt64.toNat hb_am
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod] at h0
    exact h0
  rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hsum, Nat.add_mod, ha_mod, hb_mod]
  simp

private theorem satisfiesRange_sub {a b lo1 hi1 mz1 mo1 lo2 hi2 mz2 mo2 lo hi : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hb : satisfiesRange b lo2 hi2 mz2 mo2)
    (hnound : hi2.toNat ≤ lo1.toNat)
    (hlo : lo.toNat = lo1.toNat - hi2.toNat)
    (hhi : hi.toNat = hi1.toNat - lo2.toNat)
    : satisfiesRange (a - b) lo hi 0 0 := by
  rcases ha with ⟨ha1, ha2, _, _⟩
  rcases hb with ⟨hb1, hb2, _, _⟩
  have hle : b ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le a b hle
  refine ⟨by omega, by omega, by apply ui64_eq_of_toNat; simp, by apply ui64_eq_of_toNat; simp⟩

private theorem satisfiesRange_bitand {a b lo1 hi1 mz1 mo1 lo2 hi2 mz2 mo2 lo hi mz mo : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hb : satisfiesRange b lo2 hi2 mz2 mo2)
    (hmz : mz = (mz1 ||| mz2)) (hmo : mo = (mo1 &&& mo2))
    (hlo : lo.toNat ≤ mo.toNat)
    (hhi1 : hi1.toNat ≤ hi.toNat ∨ hi2.toNat ≤ hi.toNat ∨ (~~~mz).toNat ≤ hi.toNat)
    : satisfiesRange (a &&& b) lo hi mz mo := by
  rcases ha with ⟨_, ha2, ha3, ha4⟩
  rcases hb with ⟨_, hb2, hb3, hb4⟩
  have hmz_ok : ((a &&& b) &&& mz) = 0 := by
    subst hmz
    apply ui64_eq_of_testBit
    intro i _
    have hba := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have hbb := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_zero, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hba hbb ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;> cases hm1 : mz1.toNat.testBit i <;> cases hm2 : mz2.toNat.testBit i <;> simp_all
  have hmo_ok : ((a &&& b) &&& mo) = mo := by
    subst hmo
    apply ui64_eq_of_testBit
    intro i _
    have hba := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have hbb := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    simp only [UInt64.toNat_and, Nat.testBit_and] at hba hbb ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;> cases hm1 : mo1.toNat.testBit i <;> cases hm2 : mo2.toNat.testBit i <;> simp_all
  refine ⟨Nat.le_trans hlo (bv_and_eq_imp_le hmo_ok), ?_, hmz_ok, hmo_ok⟩
  rcases hhi1 with h | h | h
  · exact Nat.le_trans Nat.and_le_left (Nat.le_trans ha2 h)
  · exact Nat.le_trans Nat.and_le_right (Nat.le_trans hb2 h)
  · exact Nat.le_trans (bv_and_zero_imp_le_not hmz_ok) h

private theorem satisfiesRange_bitor {a b lo1 hi1 mz1 mo1 lo2 hi2 mz2 mo2 lo hi mz mo : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hb : satisfiesRange b lo2 hi2 mz2 mo2)
    (hmz : mz = (mz1 &&& mz2)) (hmo : mo = (mo1 ||| mo2))
    (hlo : lo.toNat ≤ lo1.toNat ∨ lo.toNat ≤ lo2.toNat ∨ lo.toNat ≤ mo.toNat)
    (hhi : (~~~mz).toNat ≤ hi.toNat)
    : satisfiesRange (a ||| b) lo hi mz mo := by
  rcases ha with ⟨ha1, _, ha3, ha4⟩
  rcases hb with ⟨hb1, _, hb3, hb4⟩
  have hmz_ok : ((a ||| b) &&& mz) = 0 := by
    subst hmz
    apply ui64_eq_of_testBit
    intro i _
    have hba := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have hbb := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_zero, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hba hbb ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;> cases hm1 : mz1.toNat.testBit i <;> cases hm2 : mz2.toNat.testBit i <;> simp_all
  have hmo_ok : ((a ||| b) &&& mo) = mo := by
    subst hmo
    apply ui64_eq_of_testBit
    intro i _
    have hba := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have hbb := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or] at hba hbb ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;> cases hm1 : mo1.toNat.testBit i <;> cases hm2 : mo2.toNat.testBit i <;> simp_all
  refine ⟨?_, Nat.le_trans (bv_and_zero_imp_le_not hmz_ok) hhi, hmz_ok, hmo_ok⟩
  rcases hlo with h | h | h
  · exact Nat.le_trans h (Nat.le_trans ha1 Nat.left_le_or)
  · exact Nat.le_trans h (Nat.le_trans hb1 Nat.right_le_or)
  · exact Nat.le_trans h (bv_and_eq_imp_le hmo_ok)

private theorem satisfiesRange_bitxor {a b lo1 hi1 mz1 mo1 lo2 hi2 mz2 mo2 lo hi mz mo : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hb : satisfiesRange b lo2 hi2 mz2 mo2)
    (hmz : mz = ((mz1 &&& mz2) ||| (mo1 &&& mo2)))
    (hmo : mo = ((mz1 &&& mo2) ||| (mo1 &&& mz2)))
    (hlo : lo.toNat ≤ mo.toNat) (hhi : (~~~mz).toNat ≤ hi.toNat)
    : satisfiesRange (a ^^^ b) lo hi mz mo := by
  rcases ha with ⟨_, _, ha3, ha4⟩
  rcases hb with ⟨_, _, hb3, hb4⟩
  have hmz_ok : ((a ^^^ b) &&& mz) = 0 := by
    subst hmz
    apply ui64_eq_of_testBit
    intro i _
    have hba3 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have hbb3 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    have hba4 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have hbb4 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_xor, UInt64.toNat_zero,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit] at hba3 hbb3 hba4 hbb4 ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;> cases hm1 : mz1.toNat.testBit i <;> cases hm2 : mz2.toNat.testBit i <;> cases ho1 : mo1.toNat.testBit i <;> cases ho2 : mo2.toNat.testBit i <;> simp_all
  have hmo_ok : ((a ^^^ b) &&& mo) = mo := by
    subst hmo
    apply ui64_eq_of_testBit
    intro i _
    have hba3 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have hbb3 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    have hba4 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have hbb4 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_xor, UInt64.toNat_zero,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit] at hba3 hbb3 hba4 hbb4 ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;> cases hm1 : mz1.toNat.testBit i <;> cases hm2 : mz2.toNat.testBit i <;> cases ho1 : mo1.toNat.testBit i <;> cases ho2 : mo2.toNat.testBit i <;> simp_all
  exact ⟨Nat.le_trans hlo (bv_and_eq_imp_le hmo_ok),
         Nat.le_trans (bv_and_zero_imp_le_not hmz_ok) hhi, hmz_ok, hmo_ok⟩

private theorem satisfiesRange_shr {a lo1 hi1 mz1 mo1 lo hi mz mo s : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hs : s.toNat < 64)
    (hlo : lo.toNat = lo1.toNat / 2 ^ s.toNat) (hhi : hi.toNat = hi1.toNat / 2 ^ s.toNat)
    (hmz : ((mz &&& ~~~(mz1 >>> s)) <<< s) = 0)
    (hmo : mo = (mo1 >>> s))
    : satisfiesRange (a >>> s) lo hi mz mo := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  have hsm : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  have hshr_nat : (a >>> s).toNat = a.toNat / 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftRight, hsm, Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [hlo, hshr_nat]; exact Nat.div_le_div_right ha1,
          by rw [hhi, hshr_nat]; exact Nat.div_le_div_right ha2, ?_, ?_⟩
  · apply ui64_eq_of_testBit
    intro i hi'
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_zero,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, hsm]
    by_cases hlt : i + s.toNat < 64
    · have hba := congrArg (fun x : UInt64 => x.toNat.testBit (i + s.toNat)) ha3
      have hbm := congrArg (fun x : UInt64 => x.toNat.testBit (i + s.toNat)) hmz
      simp only [UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_zero, Nat.testBit_and,
        Nat.zero_testBit, hsm, Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and,
        Nat.testBit_shiftLeft] at hba hbm
      have hge : s.toNat ≤ i + s.toNat := Nat.le_add_left _ _
      have hsub : i + s.toNat - s.toNat = i := Nat.add_sub_cancel i s.toNat
      simp only [hge, decide_true, Bool.true_and, hsub] at hbm
      rw [ui64_testBit_not (mz1 >>> s) hi', UInt64.toNat_shiftRight, hsm, Nat.testBit_shiftRight, Nat.add_comm s.toNat i] at hbm
      rw [Nat.add_comm s.toNat i]
      cases h1 : a.toNat.testBit (i + s.toNat) <;> cases h2 : mz1.toNat.testBit (i + s.toNat) <;> cases h3 : mz.toNat.testBit i <;> simp_all
    · have ha_f : a.toNat.testBit (s.toNat + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt_size (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ s.toNat + i)))
      simp [ha_f]
  · subst hmo
    apply ui64_eq_of_testBit
    intro i _
    have hba := congrArg (fun x : UInt64 => x.toNat.testBit (s.toNat + i)) ha4
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, hsm] at hba ⊢
    exact hba

private theorem satisfiesRange_shl {a lo1 hi1 mz1 mo1 lo hi mz mo s : UInt64}
    (ha : satisfiesRange a lo1 hi1 mz1 mo1) (hs : s.toNat < 64)
    (hnoovf : hi1.toNat * 2 ^ s.toNat < UInt64.size)
    (hlo : lo.toNat = lo1.toNat * 2 ^ s.toNat) (hhi : hi.toNat = hi1.toNat * 2 ^ s.toNat)
    (hmz : ((mz &&& ~~~(mz1 <<< s)) >>> s) = 0)
    (hmo : mo = (mo1 <<< s))
    : satisfiesRange (a <<< s) lo hi mz mo := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  have hsm : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  have hmul_lt : a.toNat * 2 ^ s.toNat < UInt64.size :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha2) hnoovf
  have hshl_nat : (a <<< s).toNat = a.toNat * 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftLeft, hsm, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul_lt]
  have hshl_tb : ∀ i : Nat, i < 64 → (a <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
    intro i _
    rw [hshl_nat, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  refine ⟨by rw [hlo, hshl_nat]; exact Nat.mul_le_mul_right _ ha1,
          by rw [hhi, hshl_nat]; exact Nat.mul_le_mul_right _ ha2, ?_, ?_⟩
  · apply ui64_eq_of_testBit
    intro i hi'
    simp only [UInt64.toNat_and, UInt64.toNat_zero, Nat.testBit_and, Nat.zero_testBit, hshl_tb i hi']
    by_cases hge : s.toNat ≤ i
    · have hba := congrArg (fun x : UInt64 => x.toNat.testBit (i - s.toNat)) ha3
      have hbm := congrArg (fun x : UInt64 => x.toNat.testBit (i - s.toNat)) hmz
      simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_zero, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.zero_testBit, hsm] at hba hbm
      have hadd : s.toNat + (i - s.toNat) = i := Nat.add_sub_of_le hge
      rw [hadd, ui64_testBit_not (mz1 <<< s) hi', UInt64.toNat_shiftLeft, hsm, Nat.testBit_mod_two_pow] at hbm
      simp only [hi', decide_true, Bool.true_and, Nat.testBit_shiftLeft, hge] at hbm
      cases h1 : a.toNat.testBit (i - s.toNat) <;> cases h2 : mz1.toNat.testBit (i - s.toNat) <;> cases h3 : mz.toNat.testBit i <;> simp_all
    · simp [hge]
  · subst hmo
    apply ui64_eq_of_testBit
    intro i hi'
    have hmo_tb : (mo1 <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && mo1.toNat.testBit (i - s.toNat)) := by
      rw [UInt64.toNat_shiftLeft, hsm, Nat.testBit_mod_two_pow]
      simp [hi', Nat.testBit_shiftLeft]
    simp only [UInt64.toNat_and, Nat.testBit_and, hshl_tb i hi', hmo_tb]
    by_cases hge : s.toNat ≤ i
    · have hba := congrArg (fun x : UInt64 => x.toNat.testBit (i - s.toNat)) ha4
      simp only [UInt64.toNat_and, Nat.testBit_and] at hba
      simp [hge, hba]
    · simp [hge]
"#;
            let _ = writeln!(out, "{INTERVAL_BITMASK_PRELUDE}");
            let _ = write!(out, "theorem {theorem_name}");
            for j in 0..c.num_vars {
                let _ = write!(out, " (x{j} : UInt64)");
            }
            for (h_idx, h) in c.hyps.iter().enumerate() {
                let _ = write!(
                    out,
                    "\n    (h{h_idx} : satisfiesRange x{} {} {} {} {})",
                    h.var_idx, h.fact.lo, h.fact.hi, h.fact.must_zero, h.fact.must_one
                );
            }
            let goal_expr = format_lean_range_expr(&c.exprs, c.goal_expr_id as usize);
            let _ = writeln!(
                out,
                "\n    : satisfiesRange {goal_expr} {} {} {} {} := by",
                c.goal_fact.lo, c.goal_fact.hi, c.goal_fact.must_zero, c.goal_fact.must_one
            );
            for (si, step) in c.steps.iter().enumerate() {
                let e_str = format_lean_range_expr(&c.exprs, step.expr_id as usize);
                let f = step.fact;
                let proof_term = match step.rule {
                    RangeStepRule::Hyp { hyp_idx } => format!("h{hyp_idx}"),
                    RangeStepRule::ConstVal => {
                        "⟨by decide, by decide, by decide, by decide⟩".to_string()
                    }
                    RangeStepRule::Weaken { prev_step } => format!(
                        "satisfiesRange_weaken s{prev_step} (by decide) (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::AddNoOverflow {
                        lhs_step,
                        rhs_step,
                        align_bits,
                    } => format!(
                        "satisfiesRange_add s{lhs_step} s{rhs_step} (by decide) (by decide) (by decide) {align_bits} (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::SubNoUnderflow { lhs_step, rhs_step } => format!(
                        "satisfiesRange_sub s{lhs_step} s{rhs_step} (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::BitAndRule { lhs_step, rhs_step } => format!(
                        "satisfiesRange_bitand s{lhs_step} s{rhs_step} (by decide) (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::BitOrRule { lhs_step, rhs_step } => format!(
                        "satisfiesRange_bitor s{lhs_step} s{rhs_step} (by decide) (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::BitXorRule { lhs_step, rhs_step } => format!(
                        "satisfiesRange_bitxor s{lhs_step} s{rhs_step} (by decide) (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::ShrConstRule { arg_step } => format!(
                        "satisfiesRange_shr s{arg_step} (by decide) (by decide) (by decide) (by decide) (by decide)"
                    ),
                    RangeStepRule::ShlConstRule { arg_step } => format!(
                        "satisfiesRange_shl s{arg_step} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)"
                    ),
                };
                let _ = writeln!(
                    out,
                    "  have s{si} : satisfiesRange {e_str} {} {} {} {} := {proof_term}",
                    f.lo, f.hi, f.must_zero, f.must_one
                );
            }
            let last_idx = c.steps.len() - 1;
            let _ = writeln!(out, "  exact s{last_idx}");
        }
    }
    let _ = writeln!(out, "end NobleFastVcLifted");
    let _ = writeln!(out, "#print axioms NobleFastVcLifted.{theorem_name}");

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-fastvc-lean-lift/v1");
    hasher.update(theorem_name.as_bytes());
    hasher.update(out.as_bytes());
    let digest = *hasher.finalize().as_bytes();

    Ok(LiftedLeanProof {
        theorem_name: theorem_name.to_string(),
        lean_source: out,
        canonical_blake3: digest,
    })
}

// ============================================================================
// Realistic `.nssa` Refinement & Bounded-Loop VC Suite (`noble_mem_zero`, `resp_reply_format`)
// ============================================================================

/// Construct realistic bounded-loop & slice-bounds LIA VCs for `noble_mem_zero` and `resp_reply_format`.
pub fn build_nssa_lia_vc_suite() -> Vec<FarkasLiaProblem> {
    vec![
        // 1. noble_mem_zero loop-body write bounds:
        // vars: [i, len, cap]
        // H0: i - len <= -1  (i < len)
        // H1: len - cap <= 0 (len <= cap)
        // Goal: i - cap <= -1 (i + 1 <= cap)
        FarkasLiaProblem {
            name: "noble_mem_zero_write_bounds".to_string(),
            num_vars: 3,
            hyp_coeffs: vec![1, -1, 0, 0, 1, -1],
            hyp_rhs: vec![-1, 0],
            goal_coeffs: vec![1, 0, -1],
            goal_rhs: -1,
        },
        // 2. noble_mem_zero loop-invariant preservation:
        // vars: [i, len]
        // H0: i - len <= -1
        // Goal: i - len <= -1 (so i + 1 <= len)
        FarkasLiaProblem {
            name: "noble_mem_zero_inv_step".to_string(),
            num_vars: 2,
            hyp_coeffs: vec![1, -1],
            hyp_rhs: vec![-1],
            goal_coeffs: vec![1, -1],
            goal_rhs: -1,
        },
        // 3. noble_mem_zero base + offset non-overflow:
        // vars: [base, i, cap]
        // H0: base + cap <= 1_000_000_000
        // H1: i - cap <= -1
        // Goal: base + i <= 999_999_999
        FarkasLiaProblem {
            name: "noble_mem_zero_addr_nowrap".to_string(),
            num_vars: 3,
            hyp_coeffs: vec![1, 0, 1, 0, 1, -1],
            hyp_rhs: vec![1_000_000_000, -1],
            goal_coeffs: vec![1, 1, 0],
            goal_rhs: 999_999_999,
        },
        // 4. resp_reply_format total frame length bound:
        // vars: [hdr_len, body_len, out_cap]
        // H0: hdr_len <= 32
        // H1: body_len <= 1024
        // H2: -out_cap <= -1058  (out_cap >= 1058)
        // Goal: hdr_len + body_len - out_cap <= -2  (hdr + body + "\r\n" <= out_cap)
        FarkasLiaProblem {
            name: "resp_reply_format_frame_cap".to_string(),
            num_vars: 3,
            hyp_coeffs: vec![1, 0, 0, 0, 1, 0, 0, 0, -1],
            hyp_rhs: vec![32, 1024, -1058],
            goal_coeffs: vec![1, 1, -1],
            goal_rhs: -2,
        },
        // 5. Rational Farkas combination (`scale = 2`):
        // vars: [x, y]
        // H0: 2*x + y <= 10
        // H1: y <= 6, -y <= -2  => 2*x <= 8 => x <= 4
        // Goal: x <= 4
        FarkasLiaProblem {
            name: "rational_farkas_scale2".to_string(),
            num_vars: 2,
            hyp_coeffs: vec![2, 1, 0, -1],
            hyp_rhs: vec![10, -2],
            goal_coeffs: vec![1, 0],
            goal_rhs: 4,
        },
        // 6. Dead unreachable branch (`HypothesesUnsat`):
        // vars: [cursor, cap]
        // H0: cursor - cap <= -1   (cursor < cap)
        // H1: -cursor + cap <= -1  (cursor > cap)
        // Goal: cursor <= 0 (vacuously true)
        FarkasLiaProblem {
            name: "dead_branch_unsat".to_string(),
            num_vars: 2,
            hyp_coeffs: vec![1, -1, -1, 1],
            hyp_rhs: vec![-1, -1],
            goal_coeffs: vec![1, 0],
            goal_rhs: 0,
        },
    ]
}

/// Construct realistic congruence-closure VC for `resp_reply_format` cursor equivalence.
pub fn build_resp_reply_cursor_cc_vc() -> CcProblem {
    // base + (hdr + body) == (body + hdr) + base when cached_hdr == hdr
    CcProblem {
        name: "resp_reply_format_cursor_cc".to_string(),
        num_vars: 4, // x0=base, x1=hdr, x2=cached_hdr, x3=body
        terms: vec![
            CcTerm::Var { var_idx: 0 }, // 0: base
            CcTerm::Var { var_idx: 1 }, // 1: hdr
            CcTerm::Var { var_idx: 2 }, // 2: cached_hdr
            CcTerm::Var { var_idx: 3 }, // 3: body
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 1, rhs: 3 }, // 4: hdr + body
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 3, rhs: 2 }, // 5: body + cached_hdr
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 2, rhs: 3 }, // 6: cached_hdr + body
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 0, rhs: 4 }, // 7: base + (hdr + body)
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 0, rhs: 5 }, // 8: base + (body + cached_hdr)
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 5, rhs: 0 }, // 9: (body + cached_hdr) + base
        ],
        hyp_eqs: vec![(1, 2)],
        goal_lhs: 7,
        goal_rhs: 9,
    }
}

/// Construct realistic interval & bitmask VC for `noble_mem_zero` 8-byte aligned stride addressing.
pub fn build_noble_mem_zero_align_bitmask_vc() -> IntervalBitmaskProblem {
    IntervalBitmaskProblem {
        name: "noble_mem_zero_align8_bitmask".to_string(),
        num_vars: 2, // x0=base (8B aligned in [0x10000, 0x20000]), x1=idx in [0, 511]
        exprs: vec![
            RangeExpr::Var { var_idx: 0 },            // 0: base
            RangeExpr::Var { var_idx: 1 },            // 1: idx
            RangeExpr::ShlConst { arg: 1, shift: 3 }, // 2: idx << 3
            RangeExpr::Add { lhs: 0, rhs: 2 },        // 3: base + (idx << 3)
        ],
        hyps: vec![
            RangeHyp {
                var_idx: 0,
                fact: RangeFact {
                    lo: 0x1_0000,
                    hi: 0x2_0000,
                    must_zero: 7,
                    must_one: 0,
                },
            },
            RangeHyp {
                var_idx: 1,
                fact: RangeFact {
                    lo: 0,
                    hi: 511,
                    must_zero: !511u64,
                    must_one: 0,
                },
            },
        ],
        goal_expr_id: 3,
        goal_fact: RangeFact {
            lo: 0x1_0000,
            hi: 0x2_1000,
            must_zero: 7,
            must_one: 0,
        },
    }
}
