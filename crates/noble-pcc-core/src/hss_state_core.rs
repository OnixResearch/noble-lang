//! Verus-verified `#![no_std]` SP 800-208 2-Level HSS OTS Leaf State Machine
//! & Anti-Reuse Guard (`[P1-11]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.
//!
//! Proves:
//! - Exact counter bijection:
//!   `total_signatures_issued == level0_q * max_leaves + level1_q`
//! - Strict lexicographic monotonicity of `(level0_q, level1_q)` and
//!   `next.total == prev.total + 1` across every valid transition
//! - Consecutive-sequence anti-reuse (`lemma_hss_sequence_strictly_increasing`)
//!   and global bijection (`lemma_hss_cursor_bijection`) proving no OTS leaf
//!   pair `(level0_q, level1_q)` can ever be emitted twice
//! - Fail-closed journal rollback detection and child-cache Level-0 binding

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Stateful 2-level SP 800-208 HSS OTS leaf cursor.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HssLeafCursor {
    pub level0_q: u32,
    pub level1_q: u32,
    pub total_signatures_issued: u64,
}

/// Fail-closed error codes returned by HSS OTS state-transition validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HssStateError {
    InvalidMaxLeaves,
    CounterInvariantViolated,
    Level1OutOfRange,
    KeyExhausted,
    RollbackDetected,
    JournalDisagreement,
    ChildCacheMismatch,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact linear index corresponding to `(level0_q, level1_q)` under `max_leaves`.
pub open spec fn spec_hss_expected_total(level0_q: u32, level1_q: u32, max_leaves: u32) -> int {
    (level0_q as int) * (max_leaves as int) + (level1_q as int)
}

/// Complete well-formedness predicate for a 2-level HSS OTS cursor (including the
/// exhausted sentinel `(max_leaves, 0, max_leaves * max_leaves)`).
pub open spec fn spec_hss_cursor_valid(c: HssLeafCursor, max_leaves: u32) -> bool {
    max_leaves > 0u32
        && c.level0_q <= max_leaves
        && (c.level0_q == max_leaves ==> c.level1_q == 0u32)
        && (c.level0_q < max_leaves ==> c.level1_q < max_leaves)
        && (c.total_signatures_issued as int)
            == spec_hss_expected_total(c.level0_q, c.level1_q, max_leaves)
}

/// Predicate for a valid cursor that still has at least one unused OTS leaf.
pub open spec fn spec_hss_cursor_signable(c: HssLeafCursor, max_leaves: u32) -> bool {
    spec_hss_cursor_valid(c, max_leaves) && c.level0_q < max_leaves
}

/// Strict lexicographic ordering on `(level0_q, level1_q)` OTS leaf pairs.
pub open spec fn spec_hss_lex_lt(a: HssLeafCursor, b: HssLeafCursor) -> bool {
    a.level0_q < b.level0_q || (a.level0_q == b.level0_q && a.level1_q < b.level1_q)
}

/// Exact deterministic successor cursor for any signable cursor `prev`.
pub open spec fn spec_hss_next_cursor(prev: HssLeafCursor, max_leaves: u32) -> HssLeafCursor {
    if (prev.level1_q as int) + 1 < (max_leaves as int) {
        HssLeafCursor {
            level0_q: prev.level0_q,
            level1_q: ((prev.level1_q as int) + 1) as u32,
            total_signatures_issued: ((prev.total_signatures_issued as int) + 1) as u64,
        }
    } else {
        HssLeafCursor {
            level0_q: ((prev.level0_q as int) + 1) as u32,
            level1_q: 0u32,
            total_signatures_issued: ((prev.total_signatures_issued as int) + 1) as u64,
        }
    }
}

/// Product of any two `u32` values plus a bounded remainder fits strictly in `u64`.
proof fn lemma_hss_total_fits_u64(level0_q: u32, level1_q: u32, max_leaves: u32)
    requires
        max_leaves > 0u32,
        level0_q <= max_leaves,
        level0_q == max_leaves ==> level1_q == 0u32,
        level0_q < max_leaves ==> level1_q < max_leaves,
    ensures
        0 <= (level0_q as int) * (max_leaves as int) <= u64::MAX as int,
        0 <= (level0_q as int) * (max_leaves as int) + (level1_q as int) <= u64::MAX as int,
{
    let m: int = max_leaves as int;
    let l0: int = level0_q as int;
    let l1: int = level1_q as int;
    assert(m <= u32::MAX as int);
    assert(l0 <= m);
    assert(l0 * m <= m * m) by (nonlinear_arith)
        requires 0 <= l0 <= m;
    assert(m * m <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith)
        requires 0 <= m <= u32::MAX as int;
    if level0_q < max_leaves {
        assert(l0 <= m - 1);
        assert(l1 <= m - 1);
        assert(l0 * m + l1 <= (m - 1) * m + (m - 1)) by (nonlinear_arith)
            requires 0 <= l0 <= m - 1, 0 <= l1 <= m - 1, m > 0;
        assert((m - 1) * m + (m - 1) == m * m - 1) by (nonlinear_arith);
    }
}

/// Order-isomorphism between valid cursors' linear `total_signatures_issued` and
/// strict lexicographic `(level0_q, level1_q)` ordering.
pub proof fn lemma_hss_cursor_bijection(a: HssLeafCursor, b: HssLeafCursor, max_leaves: u32)
    requires
        spec_hss_cursor_valid(a, max_leaves),
        spec_hss_cursor_valid(b, max_leaves),
    ensures
        (a.total_signatures_issued < b.total_signatures_issued) <==> spec_hss_lex_lt(a, b),
        (a.total_signatures_issued == b.total_signatures_issued)
            <==> (a.level0_q == b.level0_q && a.level1_q == b.level1_q),
{
    let m: int = max_leaves as int;
    let a0: int = a.level0_q as int;
    let a1: int = a.level1_q as int;
    let b0: int = b.level0_q as int;
    let b1: int = b.level1_q as int;
    if a0 < b0 {
        assert(a0 + 1 <= b0);
        assert(a1 < m);
        assert(a0 * m + a1 < (a0 + 1) * m) by (nonlinear_arith)
            requires 0 <= a1 < m;
        assert((a0 + 1) * m <= b0 * m) by (nonlinear_arith)
            requires a0 + 1 <= b0, m > 0;
        assert(a0 * m + a1 < b0 * m + b1);
    } else if b0 < a0 {
        assert(b0 + 1 <= a0);
        assert(b1 < m);
        assert(b0 * m + b1 < (b0 + 1) * m) by (nonlinear_arith)
            requires 0 <= b1 < m;
        assert((b0 + 1) * m <= a0 * m) by (nonlinear_arith)
            requires b0 + 1 <= a0, m > 0;
        assert(b0 * m + b1 < a0 * m + a1);
    } else {
        assert(a0 * m == b0 * m);
    }
}

/// Strict lexicographic ordering is irreflexive and transitive.
pub proof fn lemma_hss_lex_strict_order(
    a: HssLeafCursor,
    b: HssLeafCursor,
    c: HssLeafCursor,
)
    ensures
        !spec_hss_lex_lt(a, a),
        (spec_hss_lex_lt(a, b) && spec_hss_lex_lt(b, c)) ==> spec_hss_lex_lt(a, c),
        spec_hss_lex_lt(a, b) ==> !(a.level0_q == b.level0_q && a.level1_q == b.level1_q),
{
}

/// Single-step transition validity and strict monotonicity.
proof fn lemma_hss_step_preserves_invariant(prev: HssLeafCursor, max_leaves: u32)
    requires
        spec_hss_cursor_signable(prev, max_leaves),
    ensures
        spec_hss_cursor_valid(spec_hss_next_cursor(prev, max_leaves), max_leaves),
        spec_hss_lex_lt(prev, spec_hss_next_cursor(prev, max_leaves)),
        (spec_hss_next_cursor(prev, max_leaves).total_signatures_issued as int)
            == (prev.total_signatures_issued as int) + 1,
{
    lemma_hss_total_fits_u64(prev.level0_q, prev.level1_q, max_leaves);
    let next = spec_hss_next_cursor(prev, max_leaves);
    let m: int = max_leaves as int;
    let l0: int = prev.level0_q as int;
    let l1: int = prev.level1_q as int;
    if l1 + 1 < m {
        assert(next.level0_q == prev.level0_q);
        assert(next.level1_q as int == l1 + 1);
        lemma_hss_total_fits_u64(next.level0_q, next.level1_q, max_leaves);
        assert((next.level0_q as int) * m + (next.level1_q as int) == l0 * m + l1 + 1);
    } else {
        assert(l1 + 1 == m);
        assert(next.level0_q as int == l0 + 1);
        assert(next.level1_q == 0u32);
        lemma_hss_total_fits_u64(next.level0_q, next.level1_q, max_leaves);
        assert((l0 + 1) * m == l0 * m + m) by (nonlinear_arith);
        assert((next.level0_q as int) * m + 0 == l0 * m + l1 + 1);
    }
}

/// Anti-reuse sequence theorem: two consecutive valid HSS transitions produce
/// strictly increasing `(level0_q, level1_q)` pairs and can NEVER emit the same
/// OTS leaf twice.
pub proof fn lemma_hss_sequence_strictly_increasing(
    c0: HssLeafCursor,
    c1: HssLeafCursor,
    c2: HssLeafCursor,
    max_leaves: u32,
)
    requires
        spec_hss_cursor_signable(c0, max_leaves),
        c1 == spec_hss_next_cursor(c0, max_leaves),
        spec_hss_cursor_signable(c1, max_leaves),
        c2 == spec_hss_next_cursor(c1, max_leaves),
    ensures
        spec_hss_cursor_valid(c1, max_leaves),
        spec_hss_cursor_valid(c2, max_leaves),
        spec_hss_lex_lt(c0, c1),
        spec_hss_lex_lt(c1, c2),
        spec_hss_lex_lt(c0, c2),
        !(c0.level0_q == c1.level0_q && c0.level1_q == c1.level1_q),
        !(c1.level0_q == c2.level0_q && c1.level1_q == c2.level1_q),
        !(c0.level0_q == c2.level0_q && c0.level1_q == c2.level1_q),
        (c2.total_signatures_issued as int) == (c0.total_signatures_issued as int) + 2,
{
    lemma_hss_step_preserves_invariant(c0, max_leaves);
    lemma_hss_step_preserves_invariant(c1, max_leaves);
    lemma_hss_lex_strict_order(c0, c1, c2);
}

} // verus!

/// Validates a 2-level HSS cursor against `max_leaves` (`total == level0_q * max_leaves + level1_q`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_hss_cursor_valid(cursor, max_leaves),
            match res {
                Ok(()) => spec_hss_cursor_valid(cursor, max_leaves),
                Err(_) => !spec_hss_cursor_valid(cursor, max_leaves),
            },
    )
)]
pub fn validate_hss_leaf_cursor(
    cursor: HssLeafCursor,
    max_leaves: u32,
) -> Result<(), HssStateError> {
    if max_leaves == 0 {
        return Err(HssStateError::InvalidMaxLeaves);
    }
    if cursor.level0_q > max_leaves {
        return Err(HssStateError::KeyExhausted);
    }
    if cursor.level0_q == max_leaves {
        if cursor.level1_q != 0 {
            return Err(HssStateError::Level1OutOfRange);
        }
    } else if cursor.level1_q >= max_leaves {
        return Err(HssStateError::Level1OutOfRange);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hss_total_fits_u64(cursor.level0_q, cursor.level1_q, max_leaves);
    }

    let prod = match (cursor.level0_q as u64).checked_mul(max_leaves as u64) {
        Some(v) => v,
        None => return Err(HssStateError::CounterInvariantViolated),
    };
    let expected_total = match prod.checked_add(cursor.level1_q as u64) {
        Some(v) => v,
        None => return Err(HssStateError::CounterInvariantViolated),
    };
    if cursor.total_signatures_issued != expected_total {
        return Err(HssStateError::CounterInvariantViolated);
    }
    Ok(())
}

/// Advances a valid, non-exhausted 2-level HSS cursor by exactly one OTS leaf,
/// proving strict lexicographic monotonicity, exact counter preservation, and
/// fail-closed rejection on exhaustion or invariant violation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_hss_cursor_signable(prev, max_leaves),
            match res {
                Ok(next) => {
                    spec_hss_cursor_valid(next, max_leaves)
                        && next == spec_hss_next_cursor(prev, max_leaves)
                        && spec_hss_lex_lt(prev, next)
                        && (next.total_signatures_issued as int)
                            == (prev.total_signatures_issued as int) + 1
                        && (next.total_signatures_issued as int)
                            == (next.level0_q as int) * (max_leaves as int) + (next.level1_q as int)
                },
                Err(_) => !spec_hss_cursor_signable(prev, max_leaves),
            },
    )
)]
pub fn advance_hss_leaf_cursor(
    prev: HssLeafCursor,
    max_leaves: u32,
) -> Result<HssLeafCursor, HssStateError> {
    validate_hss_leaf_cursor(prev, max_leaves)?;
    if prev.level0_q == max_leaves {
        return Err(HssStateError::KeyExhausted);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hss_step_preserves_invariant(prev, max_leaves);
    }

    let next_l1_candidate = match prev.level1_q.checked_add(1) {
        Some(v) => v,
        None => return Err(HssStateError::Level1OutOfRange),
    };
    let (next_level0_q, next_level1_q) = if next_l1_candidate < max_leaves {
        (prev.level0_q, next_l1_candidate)
    } else {
        let next_l0 = match prev.level0_q.checked_add(1) {
            Some(v) => v,
            None => return Err(HssStateError::KeyExhausted),
        };
        (next_l0, 0)
    };
    let next_total = match prev.total_signatures_issued.checked_add(1) {
        Some(v) => v,
        None => return Err(HssStateError::CounterInvariantViolated),
    };

    Ok(HssLeafCursor {
        level0_q: next_level0_q,
        level1_q: next_level1_q,
        total_signatures_issued: next_total,
    })
}

/// Verifies that persisted `state` cursor agrees exactly with the replayed
/// append-only `journal` cursor, failing closed with [`HssStateError::RollbackDetected`]
/// whenever `state` is strictly behind `journal`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_hss_cursor_valid(state, max_leaves)
                    && spec_hss_cursor_valid(journal, max_leaves)
                    && state == journal
            ),
            (spec_hss_cursor_valid(state, max_leaves)
                && spec_hss_cursor_valid(journal, max_leaves)
                && (state.total_signatures_issued < journal.total_signatures_issued
                    || spec_hss_lex_lt(state, journal)))
                ==> res == Err(HssStateError::RollbackDetected),
    )
)]
pub fn verify_journal_matches_cursor(
    state: HssLeafCursor,
    journal: HssLeafCursor,
    max_leaves: u32,
) -> Result<(), HssStateError> {
    validate_hss_leaf_cursor(state, max_leaves)?;
    validate_hss_leaf_cursor(journal, max_leaves)?;

    let state_lex_lt_journal = state.level0_q < journal.level0_q
        || (state.level0_q == journal.level0_q && state.level1_q < journal.level1_q);
    if state.total_signatures_issued < journal.total_signatures_issued || state_lex_lt_journal {
        return Err(HssStateError::RollbackDetected);
    }
    if state.total_signatures_issued != journal.total_signatures_issued
        || state.level0_q != journal.level0_q
        || state.level1_q != journal.level1_q
    {
        return Err(HssStateError::JournalDisagreement);
    }
    Ok(())
}

/// Verifies that a cached Level-1 child tree and its verified Level-0 signature
/// both bind to the exact active `target_l0` leaf index.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (cache_l0 == target_l0 && sig0_q == target_l0),
            match res {
                Ok(()) => cache_l0 == target_l0 && sig0_q == target_l0,
                Err(HssStateError::ChildCacheMismatch) => {
                    !(cache_l0 == target_l0 && sig0_q == target_l0)
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_child_cache_matches_l0(
    cache_l0: u32,
    sig0_q: u32,
    target_l0: u32,
) -> Result<(), HssStateError> {
    if cache_l0 != target_l0 || sig0_q != target_l0 {
        return Err(HssStateError::ChildCacheMismatch);
    }
    Ok(())
}
