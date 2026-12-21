//! Verus-verified `#![no_std]` Downward Ratchet Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses,
//! and zero lint suppressions.
//!
//! Dogfooded directly in production by `noble-ci-gates::proof_attachment_gate`
//! to enforce the downward `src/` unit-test ceiling ratchet.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed rejection error for downward ratchet checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RatchetError {
    /// Observed count strictly exceeded the downward ratchet ceiling.
    CeilingExceeded { actual: u64, ceiling: u64 },
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure specification of downward ratchet satisfaction (`actual <= ceiling`).
pub open spec fn spec_within_downward_ratchet(actual: u64, ceiling: u64) -> bool {
    actual <= ceiling
}

/// Pure specification of a non-increasing ceiling transition (`new_ceiling <= old_ceiling`).
pub open spec fn spec_ratchet_tightened(old_ceiling: u64, new_ceiling: u64) -> bool {
    new_ceiling <= old_ceiling
}

/// Monotonicity theorem: satisfying a tightened ceiling implies satisfying every
/// looser historical ceiling.
pub proof fn lemma_ratchet_monotone(actual: u64, new_ceiling: u64, old_ceiling: u64)
    requires
        spec_within_downward_ratchet(actual, new_ceiling),
        spec_ratchet_tightened(old_ceiling, new_ceiling),
    ensures
        spec_within_downward_ratchet(actual, old_ceiling),
{
}

/// Zero-ceiling closure theorem: once the downward ratchet reaches `0`, only
/// `actual == 0` can pass.
pub proof fn lemma_ratchet_zero_ceiling_forces_zero(actual: u64)
    requires
        spec_within_downward_ratchet(actual, 0u64),
    ensures
        actual == 0u64,
{
}

/// Non-vacuity witness theorem proving boundary acceptance, strict rejection
/// above ceiling, and monotonicity against the real specification predicates.
pub proof fn witness_ratchet_accepts_and_rejects()
    ensures
        spec_within_downward_ratchet(0u64, 0u64),
        spec_within_downward_ratchet(1235u64, 1235u64),
        !spec_within_downward_ratchet(1236u64, 1235u64),
        spec_ratchet_tightened(1235u64, 0u64),
        !spec_ratchet_tightened(0u64, 1u64),
{
    lemma_ratchet_monotone(0u64, 0u64, 1235u64);
    lemma_ratchet_zero_ceiling_forces_zero(0u64);
}

} // verus!

/// Enforce a downward count ratchet: accepts iff `actual <= ceiling`,
/// otherwise fails closed with [`RatchetError::CeilingExceeded`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_within_downward_ratchet(actual, ceiling),
            res == Ok::<(), RatchetError>(()) <==> actual <= ceiling,
            res == Err::<(), RatchetError>(RatchetError::CeilingExceeded { actual, ceiling })
                <==> actual > ceiling,
    )
)]
pub fn check_downward_ratchet(actual: u64, ceiling: u64) -> Result<(), RatchetError> {
    if actual <= ceiling {
        Ok(())
    } else {
        Err(RatchetError::CeilingExceeded { actual, ceiling })
    }
}

/// Enforce that a ratchet ceiling transition never loosens (`new_ceiling <= old_ceiling`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ratchet_tightened(old_ceiling, new_ceiling),
            res == Ok::<(), RatchetError>(()) <==> new_ceiling <= old_ceiling,
            res == Err::<(), RatchetError>(RatchetError::CeilingExceeded {
                actual: new_ceiling,
                ceiling: old_ceiling,
            }) <==> new_ceiling > old_ceiling,
    )
)]
pub fn check_ceiling_non_increasing(
    old_ceiling: u64,
    new_ceiling: u64,
) -> Result<(), RatchetError> {
    if new_ceiling <= old_ceiling {
        Ok(())
    } else {
        Err(RatchetError::CeilingExceeded {
            actual: new_ceiling,
            ceiling: old_ceiling,
        })
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Attached executable Verus witness calling the real production functions
/// `check_downward_ratchet` and `check_ceiling_non_increasing` on both
/// accepting and fail-closed boundary inputs.
pub fn witness_exec_check_downward_ratchet()
    ensures
        spec_within_downward_ratchet(0u64, 0u64),
        !spec_within_downward_ratchet(1236u64, 1235u64),
{
    let r_zero = check_downward_ratchet(0u64, 0u64);
    assert(r_zero == Ok::<(), RatchetError>(()));

    let r_eq = check_downward_ratchet(1235u64, 1235u64);
    assert(r_eq == Ok::<(), RatchetError>(()));

    let r_over = check_downward_ratchet(1236u64, 1235u64);
    assert(
        r_over
            == Err::<(), RatchetError>(RatchetError::CeilingExceeded {
                actual: 1236u64,
                ceiling: 1235u64,
            })
    );

    let r_tight = check_ceiling_non_increasing(1235u64, 0u64);
    assert(r_tight == Ok::<(), RatchetError>(()));

    let r_loosen = check_ceiling_non_increasing(0u64, 1u64);
    assert(
        r_loosen
            == Err::<(), RatchetError>(RatchetError::CeilingExceeded {
                actual: 1u64,
                ceiling: 0u64,
            })
    );
}

} // verus!
