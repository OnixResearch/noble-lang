//! Verus-verified `#![no_std]` `noble-execd` Slot Recovery Integrity,
//! Monotone Generation Counters, and `InFlightByteGuard` Budget Conservation.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses,
//! and zero lint suppressions.
//!
//! Proves:
//! - `AtomicFsSlotTable` recovery integrity (`layout_binding_blake3`,
//!   `slot_receipt_blake3`, artifact length bounds, artifact BLAKE3 match,
//!   and fragment-binding non-aliasing).
//! - Strictly monotone slot generation counters (overflow-safe + anti-ABA).
//! - `InFlightByteGuard` budget conservation: concurrent reservations never
//!   exceed `max_in_flight_bytes`, releases never underflow, and acquire+release
//!   conserves the exact in-flight byte total.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed errors for slot recovery integrity and monotone generation transitions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotRecoveryError {
    InvalidMaxArtifactBytes,
    ArtifactLenZero,
    ArtifactLenExceedsMax,
    ArtifactDigestMismatch,
    LayoutBindingMismatch,
    FragmentBindingIndistinguishable,
    SlotReceiptMismatch,
    GenerationOverflow,
    GenerationNotMonotone,
}

/// Fail-closed errors for `InFlightByteGuard` budget reservation and release.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InFlightBudgetError {
    InvalidBudgetLimit,
    InFlightExceedsLimit,
    BudgetOverflow,
    BudgetExceeded,
    ReleaseUnderflow,
}

/// Exhaustive input fields required to validate recovered `AtomicFsSlotTable`
/// slot integrity (`layout_binding_blake3` and `slot_receipt_blake3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotRecoveryDigestCheck {
    pub artifact_len: u64,
    pub max_artifact_bytes: u64,
    pub declared_artifact_blake3: [u8; 32],
    pub actual_artifact_blake3: [u8; 32],
    pub layout_has_fragment_binding: bool,
    pub declared_layout_binding_blake3: [u8; 32],
    pub recomputed_no_frag_layout_blake3: [u8; 32],
    pub declared_slot_receipt_blake3: [u8; 32],
    pub recomputed_slot_receipt_blake3: [u8; 32],
}

#[cfg(verus_keep_ghost)]
verus! {

/// Byte-for-byte equality on 32-byte BLAKE3 digests.
pub open spec fn spec_digest32_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == 32 && b.len() == 32 && (forall|i: int| 0 <= i < 32 ==> a[i] == b[i])
}

/// Complete recovery integrity predicate for a committed slot record.
pub open spec fn spec_slot_recovery_valid(c: SlotRecoveryDigestCheck) -> bool {
    c.max_artifact_bytes > 0u64
        && c.artifact_len > 0u64
        && c.artifact_len <= c.max_artifact_bytes
        && spec_digest32_eq(c.declared_artifact_blake3@, c.actual_artifact_blake3@)
        && (if c.layout_has_fragment_binding {
            !spec_digest32_eq(
                c.declared_layout_binding_blake3@,
                c.recomputed_no_frag_layout_blake3@,
            )
        } else {
            spec_digest32_eq(
                c.declared_layout_binding_blake3@,
                c.recomputed_no_frag_layout_blake3@,
            )
        })
        && spec_digest32_eq(
            c.declared_slot_receipt_blake3@,
            c.recomputed_slot_receipt_blake3@,
        )
}

/// Effective positive reservation charge (`max(requested_bytes, 1)`).
pub open spec fn spec_effective_reservation_bytes(requested_bytes: u64) -> u64 {
    if requested_bytes == 0u64 {
        1u64
    } else {
        requested_bytes
    }
}

/// Admissibility predicate for an in-flight byte reservation.
pub open spec fn spec_in_flight_acquire_admissible(
    current_in_flight: u64,
    max_in_flight_bytes: u64,
    requested_bytes: u64,
) -> bool {
    max_in_flight_bytes > 0u64
        && current_in_flight <= max_in_flight_bytes
        && (current_in_flight as int)
            + (spec_effective_reservation_bytes(requested_bytes) as int)
            <= (max_in_flight_bytes as int)
}

/// Admissibility predicate for releasing a previously acquired reservation.
pub open spec fn spec_in_flight_release_admissible(
    current_in_flight: u64,
    max_in_flight_bytes: u64,
    reserved_bytes: u64,
) -> bool {
    max_in_flight_bytes > 0u64
        && current_in_flight <= max_in_flight_bytes
        && reserved_bytes > 0u64
        && reserved_bytes <= current_in_flight
}

/// Transitivity and strict anti-ABA ordering for slot generation counters.
pub proof fn lemma_generation_sequence_strictly_increasing(g0: u64, g1: u64, g2: u64)
    requires
        g0 < g1,
        g1 < g2,
    ensures
        g0 < g2,
        g0 != g1,
        g1 != g2,
        g0 != g2,
{
}

/// Exact conservation theorem: acquiring `requested_bytes` into a valid
/// in-flight counter and releasing the returned reservation restores the
/// exact pre-acquire `current_in_flight` value without overflow or underflow.
pub proof fn lemma_in_flight_acquire_release_conserves_budget(
    current_in_flight: u64,
    max_in_flight_bytes: u64,
    requested_bytes: u64,
)
    requires
        spec_in_flight_acquire_admissible(
            current_in_flight,
            max_in_flight_bytes,
            requested_bytes,
        ),
    ensures
        ({
            let reserved = spec_effective_reservation_bytes(requested_bytes);
            let after_acquire: u64 = ((current_in_flight as int) + (reserved as int)) as u64;
            reserved >= 1u64
                && after_acquire <= max_in_flight_bytes
                && spec_in_flight_release_admissible(
                    after_acquire,
                    max_in_flight_bytes,
                    reserved,
                )
                && ((after_acquire as int) - (reserved as int)) == (current_in_flight as int)
        }),
{
}

} // verus!

/// Constant-time (non-short-circuiting) exact 32-byte digest equality.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_digest32_eq(a@, b@),
    )
)]
pub fn digest32_eq_ct(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 32,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == b@[k]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let ai = a[i];
        let bi = b[i];
        let byte_diff: u8 = if ai == bi { 0 } else { 1 };
        let prev_diff = diff;
        diff = prev_diff | byte_diff;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(((prev_diff | byte_diff) == 0u8) <==> (prev_diff == 0u8 && byte_diff == 0u8))
                by (bit_vector);
        }
        i = i + 1;
    }
    diff == 0
}

/// Validates recovered `AtomicFsSlotTable` slot integrity (`artifact_len`,
/// `artifact_blake3`, `layout_binding_blake3`, and `slot_receipt_blake3`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_slot_recovery_valid(*check),
    )
)]
pub fn validate_slot_recovery_integrity(
    check: &SlotRecoveryDigestCheck,
) -> Result<(), SlotRecoveryError> {
    let SlotRecoveryDigestCheck {
        artifact_len,
        max_artifact_bytes,
        declared_artifact_blake3,
        actual_artifact_blake3,
        layout_has_fragment_binding,
        declared_layout_binding_blake3,
        recomputed_no_frag_layout_blake3,
        declared_slot_receipt_blake3,
        recomputed_slot_receipt_blake3,
    } = *check;

    if max_artifact_bytes == 0 {
        return Err(SlotRecoveryError::InvalidMaxArtifactBytes);
    }
    if artifact_len == 0 {
        return Err(SlotRecoveryError::ArtifactLenZero);
    }
    if artifact_len > max_artifact_bytes {
        return Err(SlotRecoveryError::ArtifactLenExceedsMax);
    }
    if !digest32_eq_ct(&declared_artifact_blake3, &actual_artifact_blake3) {
        return Err(SlotRecoveryError::ArtifactDigestMismatch);
    }
    let no_frag_eq = digest32_eq_ct(
        &declared_layout_binding_blake3,
        &recomputed_no_frag_layout_blake3,
    );
    if layout_has_fragment_binding {
        if no_frag_eq {
            return Err(SlotRecoveryError::FragmentBindingIndistinguishable);
        }
    } else if !no_frag_eq {
        return Err(SlotRecoveryError::LayoutBindingMismatch);
    }
    if !digest32_eq_ct(
        &declared_slot_receipt_blake3,
        &recomputed_slot_receipt_blake3,
    ) {
        return Err(SlotRecoveryError::SlotReceiptMismatch);
    }
    Ok(())
}

/// Advances a slot generation counter by strictly `+1`, failing closed on `u64::MAX`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> prev_gen < u64::MAX,
            match res {
                Ok(next_gen) => {
                    next_gen > prev_gen && (next_gen as int) == (prev_gen as int) + 1
                },
                Err(SlotRecoveryError::GenerationOverflow) => prev_gen == u64::MAX,
                Err(_) => false,
            },
    )
)]
pub fn advance_slot_generation(prev_gen: u64) -> Result<u64, SlotRecoveryError> {
    match prev_gen.checked_add(1) {
        Some(next_gen) => Ok(next_gen),
        None => Err(SlotRecoveryError::GenerationOverflow),
    }
}

/// Enforces strict monotonicity (`next_gen > prev_gen`) across hot-swap or recovery.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> next_gen > prev_gen,
            match res {
                Ok(()) => next_gen > prev_gen,
                Err(SlotRecoveryError::GenerationNotMonotone) => next_gen <= prev_gen,
                Err(_) => false,
            },
    )
)]
pub fn verify_slot_generation_monotone(
    prev_gen: u64,
    next_gen: u64,
) -> Result<(), SlotRecoveryError> {
    if next_gen <= prev_gen {
        return Err(SlotRecoveryError::GenerationNotMonotone);
    }
    Ok(())
}

/// Normalizes a requested in-flight reservation to at least 1 byte so zero-byte
/// requests still consume bounded concurrency budget.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_effective_reservation_bytes(requested_bytes),
            res >= 1u64,
            requested_bytes > 0u64 ==> res == requested_bytes,
    )
)]
pub fn normalize_in_flight_reservation(requested_bytes: u64) -> u64 {
    if requested_bytes == 0 {
        1
    } else {
        requested_bytes
    }
}

/// Pure CAS step planner for `InFlightByteGuard::try_acquire`: returns
/// `(next_in_flight, reserved_bytes)` proving `next_in_flight <= max_in_flight_bytes`,
/// zero overflow, and exact conservation `next_in_flight == current_in_flight + reserved_bytes`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_in_flight_acquire_admissible(
                current_in_flight,
                max_in_flight_bytes,
                requested_bytes,
            ),
            match res {
                Ok((next_in_flight, reserved_bytes)) => {
                    max_in_flight_bytes > 0u64
                        && reserved_bytes == spec_effective_reservation_bytes(requested_bytes)
                        && reserved_bytes >= 1u64
                        && next_in_flight > current_in_flight
                        && next_in_flight <= max_in_flight_bytes
                        && (next_in_flight as int)
                            == (current_in_flight as int) + (reserved_bytes as int)
                },
                Err(_) => !spec_in_flight_acquire_admissible(
                    current_in_flight,
                    max_in_flight_bytes,
                    requested_bytes,
                ),
            },
    )
)]
pub fn plan_in_flight_acquire(
    current_in_flight: u64,
    max_in_flight_bytes: u64,
    requested_bytes: u64,
) -> Result<(u64, u64), InFlightBudgetError> {
    if max_in_flight_bytes == 0 {
        return Err(InFlightBudgetError::InvalidBudgetLimit);
    }
    if current_in_flight > max_in_flight_bytes {
        return Err(InFlightBudgetError::InFlightExceedsLimit);
    }
    let reserved = normalize_in_flight_reservation(requested_bytes);
    let next = match current_in_flight.checked_add(reserved) {
        Some(v) => v,
        None => return Err(InFlightBudgetError::BudgetOverflow),
    };
    if next > max_in_flight_bytes {
        return Err(InFlightBudgetError::BudgetExceeded);
    }
    Ok((next, reserved))
}

/// Pure CAS step planner for `InFlightByteGuard::drop`: returns `next_in_flight`
/// proving zero underflow (`reserved_bytes <= current_in_flight`) and exact
/// subtraction (`next_in_flight == current_in_flight - reserved_bytes <= max_in_flight_bytes`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_in_flight_release_admissible(
                current_in_flight,
                max_in_flight_bytes,
                reserved_bytes,
            ),
            match res {
                Ok(next_in_flight) => {
                    next_in_flight < current_in_flight
                        && next_in_flight <= max_in_flight_bytes
                        && (next_in_flight as int)
                            == (current_in_flight as int) - (reserved_bytes as int)
                },
                Err(_) => !spec_in_flight_release_admissible(
                    current_in_flight,
                    max_in_flight_bytes,
                    reserved_bytes,
                ),
            },
    )
)]
pub fn plan_in_flight_release(
    current_in_flight: u64,
    max_in_flight_bytes: u64,
    reserved_bytes: u64,
) -> Result<u64, InFlightBudgetError> {
    if max_in_flight_bytes == 0 {
        return Err(InFlightBudgetError::InvalidBudgetLimit);
    }
    if current_in_flight > max_in_flight_bytes {
        return Err(InFlightBudgetError::InFlightExceedsLimit);
    }
    if reserved_bytes == 0 || reserved_bytes > current_in_flight {
        return Err(InFlightBudgetError::ReleaseUnderflow);
    }
    let next = match current_in_flight.checked_sub(reserved_bytes) {
        Some(v) => v,
        None => return Err(InFlightBudgetError::ReleaseUnderflow),
    };
    Ok(next)
}
