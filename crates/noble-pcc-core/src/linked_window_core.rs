//! Verus-verified `#![no_std]` Linked-Callee Placement Window, Composed Stack
//! Budget, and Inclusive Step-Sum Arithmetic Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes returned by linked-window placement, composed stack
/// budget, and inclusive step-sum validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkedWindowError {
    EmptyCallee,
    InvalidWindowBounds,
    TargetInsideCallerCode,
    TargetEndOverflow,
    TargetExceedsLinkedImage,
    OutsideParentWindow,
    StackBudgetOverflow,
    StackBudgetExceeded,
    StepSumOverflow,
    StepPlaceholderSentinel,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact half-open interval membership `lo <= addr < hi` in mathematical integers.
pub open spec fn spec_in_interval(addr: int, lo: int, hi: int) -> bool {
    lo <= addr && addr < hi
}

/// Complete exact-integer validity predicate for placing a non-empty callee
/// `[target_off, target_off + callee_len)` inside `[caller_len, linked_len)`
/// and strictly within `[parent_win_start, parent_win_end)` with zero `u64` overflow.
pub open spec fn spec_callee_placement_window_valid(
    caller_len: u64,
    linked_len: u64,
    target_off: u64,
    callee_len: u64,
    parent_win_start: u64,
    parent_win_end: u64,
) -> bool {
    callee_len > 0u64
        && caller_len <= linked_len
        && parent_win_start <= parent_win_end
        && parent_win_end <= linked_len
        && caller_len <= target_off
        && (target_off as int) + (callee_len as int) <= u64::MAX as int
        && (target_off as int) + (callee_len as int) <= linked_len as int
        && parent_win_start <= target_off
        && (target_off as int) + (callee_len as int) <= parent_win_end as int
}

/// Exact non-overflowing composed stack budget predicate:
/// `caller_stack + callee_peak_stack <= max_stack` in mathematical integers.
pub open spec fn spec_composed_stack_budget_ok(
    caller_stack: u64,
    callee_peak_stack: u64,
    max_stack: u64,
) -> bool {
    (caller_stack as int) + (callee_peak_stack as int) <= u64::MAX as int
        && (caller_stack as int) + (callee_peak_stack as int) <= max_stack as int
}

/// Exact non-overflowing, non-sentinel inclusive step sum predicate:
/// `outer_steps < u64::MAX`, `child_steps < u64::MAX`, and `outer_steps + child_steps < u64::MAX`.
pub open spec fn spec_inclusive_step_sum_ok(outer_steps: u64, child_steps: u64) -> bool {
    outer_steps < u64::MAX
        && child_steps < u64::MAX
        && (outer_steps as int) + (child_steps as int) < u64::MAX as int
}

/// Pointwise subset theorem: whenever [`spec_callee_placement_window_valid`] holds,
/// every byte address in `[target_off, target_off + callee_len)` lies inside both
/// `[parent_win_start, parent_win_end)` and `[caller_len, linked_len)`, and is
/// disjoint from the caller prefix `[0, caller_len)`.
pub proof fn lemma_placement_window_pointwise_subset(
    caller_len: u64,
    linked_len: u64,
    target_off: u64,
    callee_len: u64,
    parent_win_start: u64,
    parent_win_end: u64,
)
    requires
        spec_callee_placement_window_valid(
            caller_len,
            linked_len,
            target_off,
            callee_len,
            parent_win_start,
            parent_win_end,
        ),
    ensures
        forall|addr: int|
            spec_in_interval(
                addr,
                target_off as int,
                (target_off as int) + (callee_len as int),
            ) ==> (
                spec_in_interval(addr, parent_win_start as int, parent_win_end as int)
                    && spec_in_interval(addr, caller_len as int, linked_len as int)
                    && !spec_in_interval(addr, 0, caller_len as int)
            ),
{
}

} // verus!

/// Verus-verified callee placement window geometry validator.
///
/// Proves in exact mathematical integer arithmetic that:
/// - `callee_len > 0`
/// - `caller_len <= target_off` (callee does not overlap caller code prefix `[0, caller_len)`)
/// - `target_off + callee_len <= linked_len` with zero `u64` overflow
/// - `[target_off, target_off + callee_len) ⊆ [parent_win_start, parent_win_end)`
///
/// Returns `Ok(target_end)` where `target_end as int == target_off as int + callee_len as int`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_callee_placement_window_valid(
                caller_len,
                linked_len,
                target_off,
                callee_len,
                parent_win_start,
                parent_win_end,
            ),
            match res {
                Ok(target_end) => {
                    spec_callee_placement_window_valid(
                        caller_len,
                        linked_len,
                        target_off,
                        callee_len,
                        parent_win_start,
                        parent_win_end,
                    )
                        && target_end as int == (target_off as int) + (callee_len as int)
                        && caller_len as int <= target_off as int
                        && target_end as int <= linked_len as int
                        && parent_win_start as int <= target_off as int
                        && target_end as int <= parent_win_end as int
                        && (forall|addr: int|
                            spec_in_interval(addr, target_off as int, target_end as int) ==> (
                                spec_in_interval(addr, parent_win_start as int, parent_win_end as int)
                                    && spec_in_interval(addr, caller_len as int, linked_len as int)
                                    && !spec_in_interval(addr, 0, caller_len as int)
                            ))
                },
                Err(LinkedWindowError::EmptyCallee) => callee_len == 0u64,
                Err(LinkedWindowError::InvalidWindowBounds) => {
                    callee_len > 0u64
                        && (caller_len > linked_len
                            || parent_win_start > parent_win_end
                            || parent_win_end > linked_len)
                },
                Err(LinkedWindowError::TargetInsideCallerCode) => {
                    callee_len > 0u64
                        && caller_len <= linked_len
                        && parent_win_start <= parent_win_end
                        && parent_win_end <= linked_len
                        && target_off < caller_len
                },
                Err(LinkedWindowError::TargetEndOverflow) => {
                    (target_off as int) + (callee_len as int) > u64::MAX as int
                },
                Err(LinkedWindowError::OutsideParentWindow) => {
                    target_off < parent_win_start
                        || (target_off as int) + (callee_len as int) > parent_win_end as int
                },
                Err(LinkedWindowError::TargetExceedsLinkedImage) => {
                    (target_off as int) + (callee_len as int) > linked_len as int
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_callee_placement_window(
    caller_len: u64,
    linked_len: u64,
    target_off: u64,
    callee_len: u64,
    parent_win_start: u64,
    parent_win_end: u64,
) -> Result<u64, LinkedWindowError> {
    if callee_len == 0u64 {
        return Err(LinkedWindowError::EmptyCallee);
    }
    if caller_len > linked_len || parent_win_start > parent_win_end || parent_win_end > linked_len {
        return Err(LinkedWindowError::InvalidWindowBounds);
    }
    if target_off < caller_len {
        return Err(LinkedWindowError::TargetInsideCallerCode);
    }
    let target_end = match target_off.checked_add(callee_len) {
        Some(end) => end,
        None => return Err(LinkedWindowError::TargetEndOverflow),
    };
    if target_off < parent_win_start || target_end > parent_win_end {
        return Err(LinkedWindowError::OutsideParentWindow);
    }
    if target_end > linked_len {
        return Err(LinkedWindowError::TargetExceedsLinkedImage);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_placement_window_pointwise_subset(
            caller_len,
            linked_len,
            target_off,
            callee_len,
            parent_win_start,
            parent_win_end,
        );
    }
    Ok(target_end)
}

/// Verus-verified composed stack budget check.
///
/// Proves exact mathematical integer sum `caller_stack + callee_peak_stack <= max_stack`
/// with zero `u64` overflow.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_composed_stack_budget_ok(
                caller_stack,
                callee_peak_stack,
                max_stack,
            ),
            match res {
                Ok(total) => {
                    total as int == (caller_stack as int) + (callee_peak_stack as int)
                        && total <= max_stack
                        && (caller_stack as int) + (callee_peak_stack as int) <= max_stack as int
                },
                Err(LinkedWindowError::StackBudgetOverflow) => {
                    (caller_stack as int) + (callee_peak_stack as int) > u64::MAX as int
                },
                Err(LinkedWindowError::StackBudgetExceeded) => {
                    (caller_stack as int) + (callee_peak_stack as int) <= u64::MAX as int
                        && (caller_stack as int) + (callee_peak_stack as int) > max_stack as int
                },
                Err(_) => false,
            },
    )
)]
pub fn check_composed_stack_budget(
    caller_stack: u64,
    callee_peak_stack: u64,
    max_stack: u64,
) -> Result<u64, LinkedWindowError> {
    let total = match caller_stack.checked_add(callee_peak_stack) {
        Some(v) => v,
        None => return Err(LinkedWindowError::StackBudgetOverflow),
    };
    if total > max_stack {
        return Err(LinkedWindowError::StackBudgetExceeded);
    }
    Ok(total)
}

/// Verus-verified inclusive step-sum composition.
///
/// Proves exact mathematical integer sum `outer_steps + child_steps` with zero
/// wraparound and strict rejection of `u64::MAX` sentinel placeholders.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_inclusive_step_sum_ok(outer_steps, child_steps),
            match res {
                Ok(total) => {
                    outer_steps < u64::MAX
                        && child_steps < u64::MAX
                        && total < u64::MAX
                        && total as int == (outer_steps as int) + (child_steps as int)
                },
                Err(LinkedWindowError::StepPlaceholderSentinel) => {
                    outer_steps == u64::MAX
                        || child_steps == u64::MAX
                        || (outer_steps as int) + (child_steps as int) == u64::MAX as int
                },
                Err(LinkedWindowError::StepSumOverflow) => {
                    outer_steps < u64::MAX
                        && child_steps < u64::MAX
                        && (outer_steps as int) + (child_steps as int) > u64::MAX as int
                },
                Err(_) => false,
            },
    )
)]
pub fn check_inclusive_step_sum(
    outer_steps: u64,
    child_steps: u64,
) -> Result<u64, LinkedWindowError> {
    if outer_steps == u64::MAX || child_steps == u64::MAX {
        return Err(LinkedWindowError::StepPlaceholderSentinel);
    }
    let total = match outer_steps.checked_add(child_steps) {
        Some(v) => v,
        None => return Err(LinkedWindowError::StepSumOverflow),
    };
    if total == u64::MAX {
        return Err(LinkedWindowError::StepPlaceholderSentinel);
    }
    Ok(total)
}
