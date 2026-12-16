//! Verus-verified `#![no_std]` Spec Dossier Mutation-Kill Gate & Sparse-Grade
//! Subsumption Lattice (`[P1-14]`, `[P2-23]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.
//!
//! Proves:
//! - Exact biconditional mutation-kill gate:
//!   `Ok(()) <==> results.len() > 0 && declared_total == results.len() && declared_survived == 0 && declared_killed == results.len() && forall i, results[i] == true`
//! - Reflexivity (`lemma_sparse_grade_subsumption_reflexive`) and transitivity
//!   (`lemma_sparse_grade_subsumption_transitive`) of sparse-grade subsumption
//! - Fail-closed rejection of omitted or escalated upper-bound grades and
//!   weakened floating-point precision modes

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Ordered floating-point precision grade (`Exact` strictly subsumes `Approx`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatPrecisionMode {
    Exact,
    Approx,
}

/// Complete typed sparse-grade profile across all normative upper-bound grades
/// and floating-point precision mode.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseGradeProfile {
    pub max_steps: Option<i64>,
    pub exact_cycles_wcet: Option<i64>,
    pub initiation_interval_cycles: Option<i64>,
    pub lut_budget: Option<i64>,
    pub bram_bytes: Option<i64>,
    pub max_heap_alloc_bytes: Option<i64>,
    pub max_scratch_bytes: Option<i64>,
    pub float_mode: Option<FloatPrecisionMode>,
}

/// Fail-closed error codes returned by dossier mutation-kill and sparse-grade gates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DossierGateError {
    EmptyMutationResults,
    NonZeroSurvivedCount,
    MutantSurvived,
    DeclaredTotalMismatch,
    DeclaredKilledMismatch,
    MissingRequiredGrade,
    GradeBoundExceeded,
    FloatPrecisionWeakened,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Precision rank (`Exact = 0` is strictly stronger than `Approx = 1`).
pub open spec fn spec_float_precision_rank(mode: FloatPrecisionMode) -> nat {
    match mode {
        FloatPrecisionMode::Exact => 0nat,
        FloatPrecisionMode::Approx => 1nat,
    }
}

/// Complete mutation-kill gate predicate: non-empty result list, zero declared
/// survivors, exact declared total & killed counts, and every individual mutant
/// killed (`results[i] == true`).
pub open spec fn spec_mutation_kill_gate_ok(
    declared_total: u64,
    declared_killed: u64,
    declared_survived: u64,
    results: Seq<bool>,
) -> bool {
    results.len() > 0
        && declared_total as nat == results.len()
        && declared_survived == 0u64
        && declared_killed as nat == results.len()
        && (forall|i: int| #![trigger results[i]] 0 <= i < results.len() ==> results[i])
}

/// Directional subsumption `new_bound ⊑ old_bound` for a single integer upper-bound grade.
pub open spec fn spec_upper_bound_subsumes(old_bound: Option<i64>, new_bound: Option<i64>) -> bool {
    match old_bound {
        None => true,
        Some(ob) => match new_bound {
            None => false,
            Some(nb) => nb <= ob,
        },
    }
}

/// Directional subsumption `new_mode ⊑ old_mode` for floating-point precision mode.
pub open spec fn spec_float_mode_subsumes(
    old_mode: Option<FloatPrecisionMode>,
    new_mode: Option<FloatPrecisionMode>,
) -> bool {
    match old_mode {
        None => true,
        Some(om) => match new_mode {
            None => false,
            Some(nm) => spec_float_precision_rank(nm) <= spec_float_precision_rank(om),
        },
    }
}

/// Complete pointwise directional subsumption `new_grades ⊑ old_grades`.
pub open spec fn spec_sparse_grade_subsumes(
    old_grades: SparseGradeProfile,
    new_grades: SparseGradeProfile,
) -> bool {
    spec_upper_bound_subsumes(old_grades.max_steps, new_grades.max_steps)
        && spec_upper_bound_subsumes(old_grades.exact_cycles_wcet, new_grades.exact_cycles_wcet)
        && spec_upper_bound_subsumes(
            old_grades.initiation_interval_cycles,
            new_grades.initiation_interval_cycles,
        )
        && spec_upper_bound_subsumes(old_grades.lut_budget, new_grades.lut_budget)
        && spec_upper_bound_subsumes(old_grades.bram_bytes, new_grades.bram_bytes)
        && spec_upper_bound_subsumes(
            old_grades.max_heap_alloc_bytes,
            new_grades.max_heap_alloc_bytes,
        )
        && spec_upper_bound_subsumes(old_grades.max_scratch_bytes, new_grades.max_scratch_bytes)
        && spec_float_mode_subsumes(old_grades.float_mode, new_grades.float_mode)
}

/// Reflexivity: every sparse-grade profile subsumes itself (`g ⊑ g`).
pub proof fn lemma_sparse_grade_subsumption_reflexive(g: SparseGradeProfile)
    ensures
        spec_sparse_grade_subsumes(g, g),
{
}

/// Transitivity: if `mid ⊑ old` and `new ⊑ mid`, then `new ⊑ old`.
pub proof fn lemma_sparse_grade_subsumption_transitive(
    old_grades: SparseGradeProfile,
    mid_grades: SparseGradeProfile,
    new_grades: SparseGradeProfile,
)
    requires
        spec_sparse_grade_subsumes(old_grades, mid_grades),
        spec_sparse_grade_subsumes(mid_grades, new_grades),
    ensures
        spec_sparse_grade_subsumes(old_grades, new_grades),
{
}

} // verus!

/// Verifies the 100% mutation-kill gate over per-mutant `results_killed_flags`,
/// proving full biconditional soundness against [`spec_mutation_kill_gate_ok`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_mutation_kill_gate_ok(
                declared_total,
                declared_killed,
                declared_survived,
                results_killed_flags@,
            ),
            res.is_ok() ==> (
                results_killed_flags@.len() > 0
                    && declared_total as nat == results_killed_flags@.len()
                    && declared_survived == 0u64
                    && declared_killed as nat == results_killed_flags@.len()
                    && (forall|i: int| #![trigger results_killed_flags@[i]]
                        0 <= i < results_killed_flags@.len() ==> results_killed_flags@[i])
            ),
    )
)]
pub fn check_mutation_kill_gate(
    declared_total: u64,
    declared_killed: u64,
    declared_survived: u64,
    results_killed_flags: &[bool],
) -> Result<(), DossierGateError> {
    let n = results_killed_flags.len();
    if n == 0 {
        return Err(DossierGateError::EmptyMutationResults);
    }
    if declared_survived != 0 {
        return Err(DossierGateError::NonZeroSurvivedCount);
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == results_killed_flags.len(),
            i <= n,
            forall|k: int| #![trigger results_killed_flags@[k]]
                0 <= k < i ==> results_killed_flags@[k],
        decreases n - i,
    ))]
    while i < n {
        if !results_killed_flags[i] {
            return Err(DossierGateError::MutantSurvived);
        }
        i = i.saturating_add(1);
    }

    let actual_total = n as u64;
    if declared_total != actual_total {
        return Err(DossierGateError::DeclaredTotalMismatch);
    }
    if declared_killed != actual_total {
        return Err(DossierGateError::DeclaredKilledMismatch);
    }
    Ok(())
}

/// Checks directional subsumption `new_bound ⊑ old_bound` for a single integer
/// upper-bound sparse grade, rejecting omitted or escalated bounds fail-closed.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_upper_bound_subsumes(old_bound, new_bound),
            match res {
                Ok(()) => spec_upper_bound_subsumes(old_bound, new_bound),
                Err(DossierGateError::MissingRequiredGrade) => {
                    old_bound.is_some() && new_bound.is_none()
                },
                Err(DossierGateError::GradeBoundExceeded) => match (old_bound, new_bound) {
                    (Some(ob), Some(nb)) => nb > ob,
                    _ => false,
                },
                Err(_) => false,
            },
    )
)]
pub fn check_upper_bound_grade_subsumption(
    old_bound: Option<i64>,
    new_bound: Option<i64>,
) -> Result<(), DossierGateError> {
    match old_bound {
        None => Ok(()),
        Some(ob) => match new_bound {
            None => Err(DossierGateError::MissingRequiredGrade),
            Some(nb) => {
                if nb > ob {
                    Err(DossierGateError::GradeBoundExceeded)
                } else {
                    Ok(())
                }
            }
        },
    }
}

/// Checks directional subsumption `new_mode ⊑ old_mode` for floating-point
/// precision mode (`Exact ⊑ Approx`, `Approx ⋢ Exact`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_float_mode_subsumes(old_mode, new_mode),
            match res {
                Ok(()) => spec_float_mode_subsumes(old_mode, new_mode),
                Err(DossierGateError::MissingRequiredGrade) => {
                    old_mode.is_some() && new_mode.is_none()
                },
                Err(DossierGateError::FloatPrecisionWeakened) => match (old_mode, new_mode) {
                    (Some(om), Some(nm)) => {
                        spec_float_precision_rank(nm) > spec_float_precision_rank(om)
                    },
                    _ => false,
                },
                Err(_) => false,
            },
    )
)]
pub fn check_float_mode_subsumption(
    old_mode: Option<FloatPrecisionMode>,
    new_mode: Option<FloatPrecisionMode>,
) -> Result<(), DossierGateError> {
    match old_mode {
        None => Ok(()),
        Some(om) => match new_mode {
            None => Err(DossierGateError::MissingRequiredGrade),
            Some(nm) => {
                let old_rank: u8 = match om {
                    FloatPrecisionMode::Exact => 0,
                    FloatPrecisionMode::Approx => 1,
                };
                let new_rank: u8 = match nm {
                    FloatPrecisionMode::Exact => 0,
                    FloatPrecisionMode::Approx => 1,
                };
                if new_rank > old_rank {
                    Err(DossierGateError::FloatPrecisionWeakened)
                } else {
                    Ok(())
                }
            }
        },
    }
}

/// Checks full directional sparse-grade subsumption `new_grades ⊑ old_grades`
/// across all upper-bound grades and floating-point precision mode.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sparse_grade_subsumes(*old_grades, *new_grades),
            match res {
                Ok(()) => spec_sparse_grade_subsumes(*old_grades, *new_grades),
                Err(_) => !spec_sparse_grade_subsumes(*old_grades, *new_grades),
            },
    )
)]
pub fn check_sparse_grade_subsumption(
    old_grades: &SparseGradeProfile,
    new_grades: &SparseGradeProfile,
) -> Result<(), DossierGateError> {
    check_upper_bound_grade_subsumption(old_grades.max_steps, new_grades.max_steps)?;
    check_upper_bound_grade_subsumption(
        old_grades.exact_cycles_wcet,
        new_grades.exact_cycles_wcet,
    )?;
    check_upper_bound_grade_subsumption(
        old_grades.initiation_interval_cycles,
        new_grades.initiation_interval_cycles,
    )?;
    check_upper_bound_grade_subsumption(old_grades.lut_budget, new_grades.lut_budget)?;
    check_upper_bound_grade_subsumption(old_grades.bram_bytes, new_grades.bram_bytes)?;
    check_upper_bound_grade_subsumption(
        old_grades.max_heap_alloc_bytes,
        new_grades.max_heap_alloc_bytes,
    )?;
    check_upper_bound_grade_subsumption(
        old_grades.max_scratch_bytes,
        new_grades.max_scratch_bytes,
    )?;
    check_float_mode_subsumption(old_grades.float_mode, new_grades.float_mode)?;
    Ok(())
}
