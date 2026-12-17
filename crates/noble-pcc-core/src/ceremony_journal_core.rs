//! Verus-verified `#![no_std]` 1-Step Forward-Burn Crash Recovery Core for
//! `noble-human-signer` (1-Level Ceremony Keys & 2-Level SP 800-208 HSS Keys).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses,
//! and zero lint suppressions.
//!
//! Proves:
//! - 1-step forward-burn recovery over `(state_cursor, journal_cursor)` ONLY
//!   accepts either exact consistency (`state == journal`) OR a strict 1-leaf
//!   ahead journal whose tail entry reserves the exact uncommitted leaf at
//!   `state_cursor` and chains from `state_chain_blake3`.
//! - Any gap `> 1`, rollback (`state > journal`), missing tail entry, or hash
//!   chain mismatch fails closed.
//! - Anti-reuse theorems (`lemma_ceremony_crash_recovery_never_reuses_leaf` and
//!   `lemma_hss_crash_recovery_never_reuses_leaf`): NO crash/restart interleaving
//!   can ever reuse an SP 800-208 OTS leaf index.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::hss_state_core::{
    advance_hss_leaf_cursor, validate_hss_leaf_cursor, verify_journal_matches_cursor,
    HssLeafCursor,
};
#[cfg(verus_keep_ghost)]
use crate::hss_state_core::{
    lemma_hss_cursor_bijection, lemma_hss_lex_strict_order, spec_hss_cursor_signable,
    spec_hss_cursor_valid, spec_hss_lex_lt, spec_hss_next_cursor,
};

/// Fail-closed crash recovery errors for 1-level ceremony and 2-level HSS journals.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CeremonyRecoveryError {
    InvalidMaxLeaves,
    StateCursorOutOfRange,
    JournalCursorOutOfRange,
    EmptyJournalDisagreement,
    ChainLinkMismatch,
    GapExceedsOneStep,
    RollbackOrStateAhead,
    TailLeafMismatch,
    HssCursorInvalid,
}

/// Exhaustive POD input for 1-level ceremony 1-step forward-burn crash recovery.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CeremonyRecoveryInput {
    pub state_next_leaf: u32,
    pub journal_next_leaf: u32,
    pub max_leaves: u32,
    pub has_tail_entry: bool,
    pub tail_reserved_leaf: u32,
    pub state_chain_matches_journal: bool,
    pub tail_prev_chain_matches_state: bool,
    pub tail_chain_matches_journal: bool,
}

/// Verified outcome for 1-level ceremony crash recovery.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CeremonyRecoveryDecision {
    AlreadyConsistent {
        next_leaf_index: u32,
    },
    ForwardBurnOneLeaf {
        burned_leaf_index: u32,
        recovered_next_leaf_index: u32,
    },
}

/// Verified outcome for 2-level SP 800-208 HSS crash recovery.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HssRecoveryDecision {
    AlreadyConsistent {
        cursor: HssLeafCursor,
    },
    ForwardBurnOneLeaf {
        burned_level0_q: u32,
        burned_level1_q: u32,
        recovered_cursor: HssLeafCursor,
    },
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact 1-level ceremony consistency predicate.
pub open spec fn spec_ceremony_consistent(inp: CeremonyRecoveryInput) -> bool {
    inp.max_leaves > 0u32
        && inp.state_next_leaf <= inp.max_leaves
        && inp.journal_next_leaf <= inp.max_leaves
        && inp.state_next_leaf == inp.journal_next_leaf
        && inp.state_chain_matches_journal
}

/// Exact 1-level ceremony 1-step forward-burn admissibility predicate.
pub open spec fn spec_ceremony_one_step_forward_burn(inp: CeremonyRecoveryInput) -> bool {
    inp.max_leaves > 0u32
        && inp.state_next_leaf < inp.max_leaves
        && inp.journal_next_leaf <= inp.max_leaves
        && (inp.journal_next_leaf as int) == (inp.state_next_leaf as int) + 1
        && inp.has_tail_entry
        && inp.tail_reserved_leaf == inp.state_next_leaf
        && inp.tail_prev_chain_matches_state
        && inp.tail_chain_matches_journal
}

/// Exact 2-level HSS 1-step forward-burn admissibility predicate.
pub open spec fn spec_hss_one_step_forward_burn(
    state_cursor: HssLeafCursor,
    journal_cursor: HssLeafCursor,
    max_leaves: u32,
    has_tail_entry: bool,
    tail_reserved_l0: u32,
    tail_reserved_l1: u32,
) -> bool {
    spec_hss_cursor_signable(state_cursor, max_leaves)
        && spec_hss_cursor_valid(journal_cursor, max_leaves)
        && journal_cursor == spec_hss_next_cursor(state_cursor, max_leaves)
        && has_tail_entry
        && tail_reserved_l0 == state_cursor.level0_q
        && tail_reserved_l1 == state_cursor.level1_q
}

/// Anti-reuse crash-recovery theorem (1-level ceremony):
/// Suppose every previously issued leaf satisfies `prev_issued < state_next_leaf`,
/// a crash occurs after the journal records `burned = state_next_leaf` and advances
/// `journal_next_leaf = state_next_leaf + 1`, and forward-burn recovery advances
/// the state cursor to `recovered_next_leaf`. Then ANY subsequent leaf
/// `post_recovery_leaf >= recovered_next_leaf` is strictly greater than BOTH
/// every previously issued leaf AND the burned leaf (zero OTS leaf reuse!).
pub proof fn lemma_ceremony_crash_recovery_never_reuses_leaf(
    inp: CeremonyRecoveryInput,
    prev_issued_leaf: u32,
    post_recovery_leaf: u32,
)
    requires
        spec_ceremony_one_step_forward_burn(inp),
        prev_issued_leaf < inp.state_next_leaf,
        post_recovery_leaf >= inp.journal_next_leaf,
    ensures
        inp.state_next_leaf < inp.journal_next_leaf,
        prev_issued_leaf < post_recovery_leaf,
        prev_issued_leaf != post_recovery_leaf,
        inp.tail_reserved_leaf < post_recovery_leaf,
        inp.tail_reserved_leaf != post_recovery_leaf,
{
}

/// Anti-reuse crash-recovery theorem (2-level SP 800-208 HSS):
/// Across ANY crash between fsyncing `leaf_journal.ndjson` and atomically replacing
/// `state.json`, 1-step forward-burn advances the cursor strictly forward to
/// `journal_cursor == spec_hss_next_cursor(state_cursor, max_leaves)`.
/// Consequently, every previously issued cursor `prev_issued < state_cursor` AND
/// the crashed/burned leaf `state_cursor` itself are strictly less than (and distinct
/// from) `journal_cursor` and any subsequent signing cursor `post_cursor >= journal_cursor`.
pub proof fn lemma_hss_crash_recovery_never_reuses_leaf(
    prev_issued: HssLeafCursor,
    state_cursor: HssLeafCursor,
    journal_cursor: HssLeafCursor,
    post_cursor: HssLeafCursor,
    max_leaves: u32,
)
    requires
        spec_hss_cursor_valid(prev_issued, max_leaves),
        spec_hss_cursor_signable(state_cursor, max_leaves),
        spec_hss_cursor_valid(journal_cursor, max_leaves),
        spec_hss_cursor_valid(post_cursor, max_leaves),
        spec_hss_lex_lt(prev_issued, state_cursor),
        journal_cursor == spec_hss_next_cursor(state_cursor, max_leaves),
        post_cursor.total_signatures_issued >= journal_cursor.total_signatures_issued,
    ensures
        spec_hss_lex_lt(state_cursor, journal_cursor),
        spec_hss_lex_lt(state_cursor, post_cursor),
        spec_hss_lex_lt(prev_issued, post_cursor),
        !(state_cursor.level0_q == post_cursor.level0_q
            && state_cursor.level1_q == post_cursor.level1_q),
        !(prev_issued.level0_q == post_cursor.level0_q
            && prev_issued.level1_q == post_cursor.level1_q),
{
    assert(spec_hss_lex_lt(state_cursor, journal_cursor));
    lemma_hss_cursor_bijection(state_cursor, journal_cursor, max_leaves);
    assert(state_cursor.total_signatures_issued < journal_cursor.total_signatures_issued);
    assert(state_cursor.total_signatures_issued < post_cursor.total_signatures_issued);
    lemma_hss_cursor_bijection(state_cursor, post_cursor, max_leaves);
    lemma_hss_lex_strict_order(prev_issued, state_cursor, post_cursor);
}

} // verus!

/// Evaluates 1-step forward-burn crash recovery for a 1-level ceremony key
/// (`root` or `delegate`), rejecting any gap `> 1`, rollback, missing tail,
/// or hash-chain mismatch fail-closed.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(CeremonyRecoveryDecision::AlreadyConsistent { next_leaf_index }) => {
                    spec_ceremony_consistent(input)
                        && next_leaf_index == input.state_next_leaf
                },
                Ok(CeremonyRecoveryDecision::ForwardBurnOneLeaf {
                    burned_leaf_index,
                    recovered_next_leaf_index,
                }) => {
                    !spec_ceremony_consistent(input)
                        && spec_ceremony_one_step_forward_burn(input)
                        && burned_leaf_index == input.state_next_leaf
                        && recovered_next_leaf_index == input.journal_next_leaf
                        && burned_leaf_index < recovered_next_leaf_index
                        && (recovered_next_leaf_index as int) == (burned_leaf_index as int) + 1
                },
                Err(_) => {
                    !spec_ceremony_consistent(input)
                        && !spec_ceremony_one_step_forward_burn(input)
                },
            },
    )
)]
pub fn decide_ceremony_forward_burn(
    input: CeremonyRecoveryInput,
) -> Result<CeremonyRecoveryDecision, CeremonyRecoveryError> {
    let CeremonyRecoveryInput {
        state_next_leaf,
        journal_next_leaf,
        max_leaves,
        has_tail_entry,
        tail_reserved_leaf,
        state_chain_matches_journal,
        tail_prev_chain_matches_state,
        tail_chain_matches_journal,
    } = input;

    if max_leaves == 0 {
        return Err(CeremonyRecoveryError::InvalidMaxLeaves);
    }
    if state_next_leaf > max_leaves {
        return Err(CeremonyRecoveryError::StateCursorOutOfRange);
    }
    if journal_next_leaf > max_leaves {
        return Err(CeremonyRecoveryError::JournalCursorOutOfRange);
    }

    if state_next_leaf == journal_next_leaf {
        if state_chain_matches_journal {
            return Ok(CeremonyRecoveryDecision::AlreadyConsistent {
                next_leaf_index: state_next_leaf,
            });
        }
        return Err(CeremonyRecoveryError::ChainLinkMismatch);
    }

    if !has_tail_entry {
        return Err(CeremonyRecoveryError::EmptyJournalDisagreement);
    }
    if state_next_leaf > journal_next_leaf {
        return Err(CeremonyRecoveryError::RollbackOrStateAhead);
    }

    let expected_next = match state_next_leaf.checked_add(1) {
        Some(v) => v,
        None => return Err(CeremonyRecoveryError::StateCursorOutOfRange),
    };
    if journal_next_leaf != expected_next {
        return Err(CeremonyRecoveryError::GapExceedsOneStep);
    }
    if tail_reserved_leaf != state_next_leaf {
        return Err(CeremonyRecoveryError::TailLeafMismatch);
    }
    if !tail_prev_chain_matches_state || !tail_chain_matches_journal {
        return Err(CeremonyRecoveryError::ChainLinkMismatch);
    }

    Ok(CeremonyRecoveryDecision::ForwardBurnOneLeaf {
        burned_leaf_index: state_next_leaf,
        recovered_next_leaf_index: journal_next_leaf,
    })
}

/// Evaluates 1-step forward-burn crash recovery for a 2-level SP 800-208 HSS key
/// over `(state_cursor, journal_cursor)`, proving strict lexicographic advance
/// and zero OTS leaf reuse.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(HssRecoveryDecision::AlreadyConsistent { cursor }) => {
                    spec_hss_cursor_valid(state_cursor, max_leaves)
                        && spec_hss_cursor_valid(journal_cursor, max_leaves)
                        && state_cursor == journal_cursor
                        && cursor == state_cursor
                },
                Ok(HssRecoveryDecision::ForwardBurnOneLeaf {
                    burned_level0_q,
                    burned_level1_q,
                    recovered_cursor,
                }) => {
                    state_cursor != journal_cursor
                        && spec_hss_one_step_forward_burn(
                            state_cursor,
                            journal_cursor,
                            max_leaves,
                            has_tail_entry,
                            tail_reserved_l0,
                            tail_reserved_l1,
                        )
                        && burned_level0_q == state_cursor.level0_q
                        && burned_level1_q == state_cursor.level1_q
                        && recovered_cursor == journal_cursor
                        && spec_hss_lex_lt(state_cursor, recovered_cursor)
                        && (recovered_cursor.total_signatures_issued as int)
                            == (state_cursor.total_signatures_issued as int) + 1
                        && !(burned_level0_q == recovered_cursor.level0_q
                            && burned_level1_q == recovered_cursor.level1_q)
                },
                Err(_) => {
                    !(spec_hss_cursor_valid(state_cursor, max_leaves)
                        && spec_hss_cursor_valid(journal_cursor, max_leaves)
                        && state_cursor == journal_cursor)
                        && !spec_hss_one_step_forward_burn(
                            state_cursor,
                            journal_cursor,
                            max_leaves,
                            has_tail_entry,
                            tail_reserved_l0,
                            tail_reserved_l1,
                        )
                },
            },
    )
)]
pub fn decide_hss_forward_burn(
    state_cursor: HssLeafCursor,
    journal_cursor: HssLeafCursor,
    max_leaves: u32,
    has_tail_entry: bool,
    tail_reserved_l0: u32,
    tail_reserved_l1: u32,
) -> Result<HssRecoveryDecision, CeremonyRecoveryError> {
    if validate_hss_leaf_cursor(state_cursor, max_leaves).is_err() {
        return Err(CeremonyRecoveryError::HssCursorInvalid);
    }
    if validate_hss_leaf_cursor(journal_cursor, max_leaves).is_err() {
        return Err(CeremonyRecoveryError::HssCursorInvalid);
    }

    if verify_journal_matches_cursor(state_cursor, journal_cursor, max_leaves).is_ok() {
        return Ok(HssRecoveryDecision::AlreadyConsistent {
            cursor: state_cursor,
        });
    }

    if !has_tail_entry {
        return Err(CeremonyRecoveryError::EmptyJournalDisagreement);
    }

    let expected_after_one = match advance_hss_leaf_cursor(state_cursor, max_leaves) {
        Ok(next) => next,
        Err(_) => return Err(CeremonyRecoveryError::RollbackOrStateAhead),
    };

    if journal_cursor.level0_q != expected_after_one.level0_q
        || journal_cursor.level1_q != expected_after_one.level1_q
        || journal_cursor.total_signatures_issued != expected_after_one.total_signatures_issued
    {
        if state_cursor.total_signatures_issued > journal_cursor.total_signatures_issued {
            return Err(CeremonyRecoveryError::RollbackOrStateAhead);
        }
        return Err(CeremonyRecoveryError::GapExceedsOneStep);
    }

    if tail_reserved_l0 != state_cursor.level0_q || tail_reserved_l1 != state_cursor.level1_q {
        return Err(CeremonyRecoveryError::TailLeafMismatch);
    }

    Ok(HssRecoveryDecision::ForwardBurnOneLeaf {
        burned_level0_q: state_cursor.level0_q,
        burned_level1_q: state_cursor.level1_q,
        recovered_cursor: journal_cursor,
    })
}
