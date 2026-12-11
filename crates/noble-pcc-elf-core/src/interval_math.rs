#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HalfOpenInterval {
    pub lo: u64,
    pub hi: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntervalCoreError {
    EmptyOrInvertedInterval,
    UnsortedOrUnmergedIntervals,
    LengthSumOverflow,
    VerifiedExceedsTotalExec,
    RangeOverflow,
    RangesOverlap,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_point_in_range(x: int, base: u64, len: u64) -> bool {
    base as int <= x && x < (base as int) + (len as int)
}

pub open spec fn spec_ranges_disjoint(a_base: u64, a_len: u64, b_base: u64, b_len: u64) -> bool {
    forall|x: int|
        !(#[trigger] spec_point_in_range(x, a_base, a_len) && spec_point_in_range(x, b_base, b_len))
}

pub open spec fn spec_point_in_interval(x: u64, iv: HalfOpenInterval) -> bool {
    iv.lo <= x && x < iv.hi
}

pub open spec fn spec_point_in_any(x: u64, s: Seq<HalfOpenInterval>) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] spec_point_in_interval(x, s[i])
}

pub open spec fn spec_is_valid_sorted_intervals(s: Seq<HalfOpenInterval>) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).lo < s[i].hi)
        && (forall|i: int, j: int|
            0 <= i && j == i + 1 && j < s.len() ==> (#[trigger] s[i]).lo <= (#[trigger] s[j]).lo)
}

pub open spec fn spec_is_canonical_intervals(s: Seq<HalfOpenInterval>) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).lo < s[i].hi)
        && (forall|i: int, j: int|
            0 <= i && j == i + 1 && j < s.len() ==> (#[trigger] s[i]).hi < (#[trigger] s[j]).lo)
}

pub open spec fn spec_pairwise_strictly_separated(s: Seq<HalfOpenInterval>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).hi < (#[trigger] s[j]).lo
}

pub open spec fn spec_sum_interval_lens(s: Seq<HalfOpenInterval>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_sum_interval_lens(s.drop_last()) + (s.last().hi as int - s.last().lo as int)
    }
}

pub open spec fn spec_unverified_exec_bytes(total_pf_x_bytes: u64, verified_exec_bytes: u64) -> int {
    (total_pf_x_bytes as int) - (verified_exec_bytes as int)
}

pub proof fn lemma_canonical_pairwise_separated_pair(
    s: Seq<HalfOpenInterval>,
    i: int,
    j: int,
)
    requires
        spec_is_canonical_intervals(s),
        0 <= i < j < s.len(),
    ensures
        s[i].hi < s[j].lo,
    decreases j - i,
{
    if j == i + 1 {
        assert(s[i].hi < s[i + 1].lo);
    } else {
        lemma_canonical_pairwise_separated_pair(s, i, j - 1);
        assert(s[j - 1].lo < s[j - 1].hi);
        assert(s[j - 1].hi < s[j].lo);
    }
}

pub proof fn lemma_canonical_pairwise_separated(s: Seq<HalfOpenInterval>)
    requires
        spec_is_canonical_intervals(s),
    ensures
        spec_pairwise_strictly_separated(s),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies (#[trigger] s[i]).hi < (#[trigger] s[j]).lo by {
        lemma_canonical_pairwise_separated_pair(s, i, j);
    };
}

pub proof fn lemma_canonical_sum_bounded(s: Seq<HalfOpenInterval>)
    requires
        spec_is_canonical_intervals(s),
    ensures
        0 <= spec_sum_interval_lens(s) <= u64::MAX as int,
        s.len() > 0 ==> spec_sum_interval_lens(s) <= s.last().hi as int,
    decreases s.len(),
{
    if s.len() == 0 {
    } else if s.len() == 1 {
        let prefix = s.drop_last();
        assert(prefix.len() == 0);
        assert(spec_sum_interval_lens(prefix) == 0);
        assert(s.last() == s[0]);
        assert(s[0].lo < s[0].hi);
        assert(spec_sum_interval_lens(s) == (s[0].hi as int - s[0].lo as int));
    } else {
        let prefix = s.drop_last();
        assert(spec_is_canonical_intervals(prefix)) by {
            assert forall|i: int| 0 <= i < prefix.len() implies (#[trigger] prefix[i]).lo < prefix[i].hi by {
                assert(prefix[i] == s[i]);
            };
            assert forall|i: int, j: int|
                0 <= i && j == i + 1 && j < prefix.len() implies (#[trigger] prefix[i]).hi < (#[trigger] prefix[j]).lo by {
                assert(prefix[i] == s[i]);
                assert(prefix[j] == s[j]);
            };
        };
        lemma_canonical_sum_bounded(prefix);
        let last_idx = s.len() - 1;
        assert(prefix.last() == s[last_idx - 1]);
        assert(s.last() == s[last_idx]);
        assert(s[last_idx - 1].hi < s[last_idx].lo);
        assert(s[last_idx].lo < s[last_idx].hi);
        assert(spec_sum_interval_lens(prefix) <= s[last_idx - 1].hi as int);
        assert(spec_sum_interval_lens(s) == spec_sum_interval_lens(prefix) + (s[last_idx].hi as int - s[last_idx].lo as int));
    }
}

pub proof fn lemma_sorted_lo_monotonic(s: Seq<HalfOpenInterval>, i: int, j: int)
    requires
        spec_is_valid_sorted_intervals(s),
        0 <= i <= j < s.len(),
    ensures
        s[i].lo <= s[j].lo,
    decreases j - i,
{
    if i < j {
        lemma_sorted_lo_monotonic(s, i, j - 1);
        assert(s[j - 1].lo <= s[j].lo);
    }
}

proof fn lemma_merge_step_overlap(
    orig: Seq<HalfOpenInterval>,
    prev_ranges: Seq<HalfOpenInterval>,
    new_ranges: Seq<HalfOpenInterval>,
    write_idx: int,
    read_idx: int,
)
    requires
        orig.len() == prev_ranges.len(),
        orig.len() == new_ranges.len(),
        0 <= write_idx < read_idx < orig.len(),
        spec_is_valid_sorted_intervals(orig),
        spec_is_canonical_intervals(prev_ranges.subrange(0, write_idx + 1)),
        prev_ranges[write_idx].lo <= orig[read_idx - 1].lo,
        forall|x: u64|
            #[trigger] spec_point_in_any(x, orig.subrange(0, read_idx))
                <==> spec_point_in_any(x, prev_ranges.subrange(0, write_idx + 1)),
        orig[read_idx].lo <= prev_ranges[write_idx].hi,
        forall|k: int| 0 <= k < new_ranges.len() && k != write_idx ==> new_ranges[k] == prev_ranges[k],
        new_ranges[write_idx].lo == prev_ranges[write_idx].lo,
        new_ranges[write_idx].hi == if orig[read_idx].hi > prev_ranges[write_idx].hi {
            orig[read_idx].hi
        } else {
            prev_ranges[write_idx].hi
        },
    ensures
        spec_is_canonical_intervals(new_ranges.subrange(0, write_idx + 1)),
        new_ranges[write_idx].lo <= orig[read_idx].lo,
        forall|x: u64|
            #[trigger] spec_point_in_any(x, orig.subrange(0, read_idx + 1))
                <==> spec_point_in_any(x, new_ranges.subrange(0, write_idx + 1)),
{
    let cur = prev_ranges[write_idx];
    let next = orig[read_idx];
    let prev_out = prev_ranges.subrange(0, write_idx + 1);
    let new_out = new_ranges.subrange(0, write_idx + 1);
    let old_prev = orig.subrange(0, read_idx);
    let old_next = orig.subrange(0, read_idx + 1);

    assert(orig[read_idx - 1].lo <= orig[read_idx].lo);
    assert(cur.lo <= next.lo);
    assert(prev_out[write_idx] == cur);
    assert(cur.lo < cur.hi);
    assert(next.lo < next.hi);

    assert(spec_is_canonical_intervals(new_out)) by {
        assert forall|i: int| 0 <= i < new_out.len() implies (#[trigger] new_out[i]).lo < new_out[i].hi by {
            if i < write_idx {
                assert(new_out[i] == prev_out[i]);
            }
        };
        assert forall|i: int, j: int|
            0 <= i && j == i + 1 && j < new_out.len() implies (#[trigger] new_out[i]).hi < (#[trigger] new_out[j]).lo by {
            if j < write_idx {
                assert(new_out[i] == prev_out[i]);
                assert(new_out[j] == prev_out[j]);
            } else {
                assert(new_out[i] == prev_out[i]);
                assert(new_out[j].lo == prev_out[j].lo);
            }
        };
    };

    assert forall|x: u64|
        #[trigger] spec_point_in_any(x, old_next) <==> spec_point_in_any(x, new_out)
    by {
        if spec_point_in_any(x, old_next) {
            let k = choose|k: int| 0 <= k < old_next.len() && #[trigger] spec_point_in_interval(x, old_next[k]);
            if k < read_idx {
                assert(old_prev[k] == old_next[k]);
                assert(spec_point_in_interval(x, old_prev[k]));
                assert(spec_point_in_any(x, old_prev));
                assert(spec_point_in_any(x, prev_out));
                let j = choose|j: int| 0 <= j < prev_out.len() && #[trigger] spec_point_in_interval(x, prev_out[j]);
                if j < write_idx {
                    assert(new_out[j] == prev_out[j]);
                    assert(spec_point_in_interval(x, new_out[j]));
                } else {
                    assert(spec_point_in_interval(x, new_out[write_idx]));
                }
            } else {
                assert(old_next[k] == next);
                assert(spec_point_in_interval(x, new_out[write_idx]));
            }
        }
        if spec_point_in_any(x, new_out) {
            let j = choose|j: int| 0 <= j < new_out.len() && #[trigger] spec_point_in_interval(x, new_out[j]);
            if j < write_idx {
                assert(prev_out[j] == new_out[j]);
                assert(spec_point_in_interval(x, prev_out[j]));
                assert(spec_point_in_any(x, prev_out));
                assert(spec_point_in_any(x, old_prev));
                let k = choose|k: int| 0 <= k < old_prev.len() && #[trigger] spec_point_in_interval(x, old_prev[k]);
                assert(old_next[k] == old_prev[k]);
                assert(spec_point_in_interval(x, old_next[k]));
            } else {
                if x < cur.hi {
                    assert(spec_point_in_interval(x, prev_out[write_idx]));
                    assert(spec_point_in_any(x, prev_out));
                    assert(spec_point_in_any(x, old_prev));
                    let k = choose|k: int| 0 <= k < old_prev.len() && #[trigger] spec_point_in_interval(x, old_prev[k]);
                    assert(old_next[k] == old_prev[k]);
                    assert(spec_point_in_interval(x, old_next[k]));
                } else {
                    assert(old_next[read_idx] == next);
                    assert(spec_point_in_interval(x, old_next[read_idx]));
                }
            }
        }
    };
}

proof fn lemma_merge_step_disjoint(
    orig: Seq<HalfOpenInterval>,
    prev_ranges: Seq<HalfOpenInterval>,
    new_ranges: Seq<HalfOpenInterval>,
    prev_write: int,
    read_idx: int,
)
    requires
        orig.len() == prev_ranges.len(),
        orig.len() == new_ranges.len(),
        0 <= prev_write < read_idx < orig.len(),
        spec_is_valid_sorted_intervals(orig),
        spec_is_canonical_intervals(prev_ranges.subrange(0, prev_write + 1)),
        forall|x: u64|
            #[trigger] spec_point_in_any(x, orig.subrange(0, read_idx))
                <==> spec_point_in_any(x, prev_ranges.subrange(0, prev_write + 1)),
        prev_ranges[prev_write].hi < orig[read_idx].lo,
        forall|k: int| 0 <= k < new_ranges.len() && k != prev_write + 1 ==> new_ranges[k] == prev_ranges[k],
        new_ranges[prev_write + 1] == orig[read_idx],
    ensures
        spec_is_canonical_intervals(new_ranges.subrange(0, prev_write + 2)),
        new_ranges[prev_write + 1].lo <= orig[read_idx].lo,
        forall|x: u64|
            #[trigger] spec_point_in_any(x, orig.subrange(0, read_idx + 1))
                <==> spec_point_in_any(x, new_ranges.subrange(0, prev_write + 2)),
{
    let write_idx = prev_write + 1;
    let next = orig[read_idx];
    let prev_out = prev_ranges.subrange(0, prev_write + 1);
    let new_out = new_ranges.subrange(0, write_idx + 1);
    let old_prev = orig.subrange(0, read_idx);
    let old_next = orig.subrange(0, read_idx + 1);

    assert(next.lo < next.hi);

    assert(spec_is_canonical_intervals(new_out)) by {
        assert forall|i: int| 0 <= i < new_out.len() implies (#[trigger] new_out[i]).lo < new_out[i].hi by {
            if i <= prev_write {
                assert(new_out[i] == prev_out[i]);
            }
        };
        assert forall|i: int, j: int|
            0 <= i && j == i + 1 && j < new_out.len() implies (#[trigger] new_out[i]).hi < (#[trigger] new_out[j]).lo by {
            if j <= prev_write {
                assert(new_out[i] == prev_out[i]);
                assert(new_out[j] == prev_out[j]);
            } else {
                assert(new_out[i] == prev_out[prev_write]);
                assert(new_out[j] == next);
            }
        };
    };

    assert forall|x: u64|
        #[trigger] spec_point_in_any(x, old_next) <==> spec_point_in_any(x, new_out)
    by {
        if spec_point_in_any(x, old_next) {
            let k = choose|k: int| 0 <= k < old_next.len() && #[trigger] spec_point_in_interval(x, old_next[k]);
            if k < read_idx {
                assert(old_prev[k] == old_next[k]);
                assert(spec_point_in_interval(x, old_prev[k]));
                assert(spec_point_in_any(x, old_prev));
                assert(spec_point_in_any(x, prev_out));
                let j = choose|j: int| 0 <= j < prev_out.len() && #[trigger] spec_point_in_interval(x, prev_out[j]);
                assert(new_out[j] == prev_out[j]);
                assert(spec_point_in_interval(x, new_out[j]));
            } else {
                assert(old_next[k] == next);
                assert(spec_point_in_interval(x, new_out[write_idx]));
            }
        }
        if spec_point_in_any(x, new_out) {
            let j = choose|j: int| 0 <= j < new_out.len() && #[trigger] spec_point_in_interval(x, new_out[j]);
            if j <= prev_write {
                assert(prev_out[j] == new_out[j]);
                assert(spec_point_in_interval(x, prev_out[j]));
                assert(spec_point_in_any(x, prev_out));
                assert(spec_point_in_any(x, old_prev));
                let k = choose|k: int| 0 <= k < old_prev.len() && #[trigger] spec_point_in_interval(x, old_prev[k]);
                assert(old_next[k] == old_prev[k]);
                assert(spec_point_in_interval(x, old_next[k]));
            } else {
                assert(old_next[read_idx] == next);
                assert(spec_point_in_interval(x, old_next[read_idx]));
            }
        }
    };
}

pub proof fn lemma_canonical_interval_containment_equiv(
    lo: u64,
    hi: u64,
    union: Seq<HalfOpenInterval>,
)
    requires
        spec_is_canonical_intervals(union),
        lo < hi,
    ensures
        (exists|k: int| 0 <= k < union.len() && (#[trigger] union[k]).lo <= lo && hi <= union[k].hi)
            <==> (forall|x: u64| lo <= x && x < hi ==> #[trigger] spec_point_in_any(x, union)),
{
    lemma_canonical_pairwise_separated(union);
    if exists|k: int| 0 <= k < union.len() && (#[trigger] union[k]).lo <= lo && hi <= union[k].hi {
        let k = choose|k: int| 0 <= k < union.len() && (#[trigger] union[k]).lo <= lo && hi <= union[k].hi;
        assert forall|x: u64| lo <= x && x < hi implies #[trigger] spec_point_in_any(x, union) by {
            assert(spec_point_in_interval(x, union[k]));
        };
    }
    if forall|x: u64| lo <= x && x < hi ==> #[trigger] spec_point_in_any(x, union) {
        assert(spec_point_in_any(lo, union));
        let k = choose|k: int| 0 <= k < union.len() && #[trigger] spec_point_in_interval(lo, union[k]);
        if union[k].hi < hi {
            let x = union[k].hi;
            assert(lo <= x && x < hi);
            assert(spec_point_in_any(x, union));
            let j = choose|j: int| 0 <= j < union.len() && #[trigger] spec_point_in_interval(x, union[j]);
            if j < k {
                assert(union[j].hi < union[k].lo);
                assert(false);
            } else if j == k {
                assert(false);
            } else {
                assert(union[k].hi < union[j].lo);
                assert(false);
            }
        }
        assert(union[k].lo <= lo && hi <= union[k].hi);
    }
}

pub proof fn lemma_unverified_monotonic(
    total_old: u64,
    verified_old: u64,
    total_new: u64,
    verified_new: u64,
)
    requires
        verified_old <= total_old,
        verified_new <= total_new,
        verified_new >= verified_old,
        total_new <= total_old,
    ensures
        (total_new - verified_new) <= (total_old - verified_old),
        spec_unverified_exec_bytes(total_new, verified_new)
            <= spec_unverified_exec_bytes(total_old, verified_old),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(end) => (base as int) + (len as int) <= u64::MAX as int
                && end as int == (base as int) + (len as int),
            None => (base as int) + (len as int) > u64::MAX as int,
        }
))]
pub fn range_end_checked(base: u64, len: u64) -> Option<u64> {
    if len <= u64::MAX.saturating_sub(base) {
        Some(base.saturating_add(len))
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(disjoint) => {
                (a_base as int) + (a_len as int) <= u64::MAX as int
                && (b_base as int) + (b_len as int) <= u64::MAX as int
                && (disjoint <==> spec_ranges_disjoint(a_base, a_len, b_base, b_len))
            }
            Err(e) => {
                e == IntervalCoreError::RangeOverflow
                && ((a_base as int) + (a_len as int) > u64::MAX as int
                    || (b_base as int) + (b_len as int) > u64::MAX as int)
            }
        }
))]
pub fn ranges_disjoint_checked(a_base: u64, a_len: u64, b_base: u64, b_len: u64) -> Result<bool, IntervalCoreError> {
    let a_end = match range_end_checked(a_base, a_len) {
        Some(end) => end,
        None => return Err(IntervalCoreError::RangeOverflow),
    };
    let b_end = match range_end_checked(b_base, b_len) {
        Some(end) => end,
        None => return Err(IntervalCoreError::RangeOverflow),
    };

    if a_len == 0 || b_len == 0 || a_end <= b_base || b_end <= a_base {
        Ok(true)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let x: int = if a_base >= b_base { a_base as int } else { b_base as int };
            assert(spec_point_in_range(x, a_base, a_len) && spec_point_in_range(x, b_base, b_len));
        }
        Ok(false)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => {
                (a_base as int) + (a_len as int) <= u64::MAX as int
                && (b_base as int) + (b_len as int) <= u64::MAX as int
                && spec_ranges_disjoint(a_base, a_len, b_base, b_len)
            }
            Err(IntervalCoreError::RangeOverflow) => {
                (a_base as int) + (a_len as int) > u64::MAX as int
                || (b_base as int) + (b_len as int) > u64::MAX as int
            }
            Err(IntervalCoreError::RangesOverlap) => {
                (a_base as int) + (a_len as int) <= u64::MAX as int
                && (b_base as int) + (b_len as int) <= u64::MAX as int
                && !spec_ranges_disjoint(a_base, a_len, b_base, b_len)
            }
            Err(_) => false,
        }
))]
pub fn ensure_ranges_disjoint(
    a_base: u64,
    a_len: u64,
    b_base: u64,
    b_len: u64,
) -> Result<(), IntervalCoreError> {
    match ranges_disjoint_checked(a_base, a_len, b_base, b_len) {
        Ok(disjoint) => {
            if disjoint {
                Ok(())
            } else {
                Err(IntervalCoreError::RangesOverlap)
            }
        }
        Err(e) => Err(e),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(total) => {
                spec_is_canonical_intervals(ranges@)
                && spec_pairwise_strictly_separated(ranges@)
                && total as int == spec_sum_interval_lens(ranges@)
            }
            Err(e) => {
                !spec_is_canonical_intervals(ranges@)
                && (e == IntervalCoreError::EmptyOrInvertedInterval
                    || e == IntervalCoreError::UnsortedOrUnmergedIntervals
                    || e == IntervalCoreError::LengthSumOverflow)
            }
        }
))]
pub fn validate_canonical_intervals(ranges: &[HalfOpenInterval]) -> Result<u64, IntervalCoreError> {
    let mut total: u64 = 0;
    let mut idx: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            idx <= ranges.len(),
            spec_is_canonical_intervals(ranges@.subrange(0, idx as int)),
            total as int == spec_sum_interval_lens(ranges@.subrange(0, idx as int)),
        decreases ranges.len() - idx,
    ))]
    while idx < ranges.len() {
        let iv = ranges[idx];
        if iv.lo >= iv.hi {
            return Err(IntervalCoreError::EmptyOrInvertedInterval);
        }
        if idx > 0 {
            let prev = ranges[idx.saturating_sub(1)];
            if prev.hi >= iv.lo {
                return Err(IntervalCoreError::UnsortedOrUnmergedIntervals);
            }
        }
        let len = iv.hi.saturating_sub(iv.lo);

        #[cfg(verus_keep_ghost)]
        proof! {
            let next_prefix = ranges@.subrange(0, (idx + 1) as int);
            assert(next_prefix.drop_last() =~= ranges@.subrange(0, idx as int));
            assert(next_prefix.last() == iv);
            assert(spec_is_canonical_intervals(next_prefix)) by {
                assert forall|i: int| 0 <= i < next_prefix.len() implies (#[trigger] next_prefix[i]).lo < next_prefix[i].hi by {
                    if i < idx as int {
                        assert(next_prefix[i] == ranges@.subrange(0, idx as int)[i]);
                    }
                };
                assert forall|i: int, j: int|
                    0 <= i && j == i + 1 && j < next_prefix.len() implies (#[trigger] next_prefix[i]).hi < (#[trigger] next_prefix[j]).lo by {
                    if j < idx as int {
                        assert(next_prefix[i] == ranges@.subrange(0, idx as int)[i]);
                        assert(next_prefix[j] == ranges@.subrange(0, idx as int)[j]);
                    }
                };
            };
            lemma_canonical_sum_bounded(next_prefix);
            assert(next_prefix.len() == (idx + 1) as int);
            assert(spec_sum_interval_lens(next_prefix) == (total as int) + (len as int));
            assert((total as int) + (len as int) <= u64::MAX as int);
        }

        if len > u64::MAX.saturating_sub(total) {
            return Err(IntervalCoreError::LengthSumOverflow);
        }
        total = total.saturating_add(len);
        idx = idx.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ranges@.subrange(0, ranges.len() as int) =~= ranges@);
        lemma_canonical_pairwise_separated(ranges@);
    }

    Ok(total)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out_len) => {
                out_len <= final(ranges).len()
                && final(ranges).len() == old(ranges).len()
                && spec_is_valid_sorted_intervals(old(ranges)@)
                && spec_is_canonical_intervals(final(ranges)@.subrange(0, out_len as int))
                && spec_pairwise_strictly_separated(final(ranges)@.subrange(0, out_len as int))
                && (forall|x: u64|
                    #[trigger] spec_point_in_any(x, old(ranges)@)
                        <==> spec_point_in_any(x, final(ranges)@.subrange(0, out_len as int)))
            }
            Err(e) => {
                !spec_is_valid_sorted_intervals(old(ranges)@)
                && final(ranges)@ == old(ranges)@
                && (e == IntervalCoreError::EmptyOrInvertedInterval
                    || e == IntervalCoreError::UnsortedOrUnmergedIntervals)
            }
        }
))]
pub fn merge_sorted_intervals_in_place(
    ranges: &mut [HalfOpenInterval],
) -> Result<usize, IntervalCoreError> {
    let n = ranges.len();
    let mut check_idx: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            check_idx <= n,
            n == ranges.len(),
            ranges@ == old(ranges)@,
            spec_is_valid_sorted_intervals(ranges@.subrange(0, check_idx as int)),
        decreases n - check_idx,
    ))]
    while check_idx < n {
        let iv = ranges[check_idx];
        if iv.lo >= iv.hi {
            return Err(IntervalCoreError::EmptyOrInvertedInterval);
        }
        if check_idx > 0 && ranges[check_idx.saturating_sub(1)].lo > iv.lo {
            return Err(IntervalCoreError::UnsortedOrUnmergedIntervals);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let next_prefix = ranges@.subrange(0, (check_idx + 1) as int);
            assert(spec_is_valid_sorted_intervals(next_prefix)) by {
                assert forall|i: int| 0 <= i < next_prefix.len() implies (#[trigger] next_prefix[i]).lo < next_prefix[i].hi by {
                    if i < check_idx as int {
                        assert(next_prefix[i] == ranges@.subrange(0, check_idx as int)[i]);
                    }
                };
                assert forall|i: int, j: int|
                    0 <= i && j == i + 1 && j < next_prefix.len() implies (#[trigger] next_prefix[i]).lo <= (#[trigger] next_prefix[j]).lo by {
                    if j < check_idx as int {
                        assert(next_prefix[i] == ranges@.subrange(0, check_idx as int)[i]);
                        assert(next_prefix[j] == ranges@.subrange(0, check_idx as int)[j]);
                    }
                };
            };
        }
        check_idx = check_idx.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ranges@.subrange(0, n as int) =~= ranges@);
    }

    if n == 0 {
        return Ok(0);
    }

    let mut write_idx: usize = 0;
    let mut read_idx: usize = 1;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == ranges.len(),
            n == old(ranges).len(),
            n >= 1,
            write_idx < read_idx,
            read_idx <= n,
            spec_is_valid_sorted_intervals(old(ranges)@),
            forall|k: int| read_idx <= k < n ==> (#[trigger] ranges[k]) == old(ranges)[k],
            spec_is_canonical_intervals(ranges@.subrange(0, (write_idx + 1) as int)),
            ranges[write_idx as int].lo <= old(ranges)[(read_idx - 1) as int].lo,
            forall|x: u64|
                #[trigger] spec_point_in_any(x, old(ranges)@.subrange(0, read_idx as int))
                    <==> spec_point_in_any(x, ranges@.subrange(0, (write_idx + 1) as int)),
        decreases n - read_idx,
    ))]
    while read_idx < n {
        let next = ranges[read_idx];
        let cur = ranges[write_idx];

        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_ranges = ranges@;
            let ghost prev_write = write_idx;
        }

        if next.lo <= cur.hi {
            if next.hi > cur.hi {
                ranges[write_idx] = HalfOpenInterval {
                    lo: cur.lo,
                    hi: next.hi,
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_merge_step_overlap(
                    old(ranges)@,
                    prev_ranges,
                    ranges@,
                    prev_write as int,
                    read_idx as int,
                );
            }
        } else {
            write_idx = write_idx.saturating_add(1);
            ranges[write_idx] = next;

            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_merge_step_disjoint(
                    old(ranges)@,
                    prev_ranges,
                    ranges@,
                    prev_write as int,
                    read_idx as int,
                );
            }
        }

        read_idx = read_idx.saturating_add(1);
    }

    let out_len = write_idx.saturating_add(1);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(old(ranges)@.subrange(0, n as int) =~= old(ranges)@);
        lemma_canonical_pairwise_separated(ranges@.subrange(0, out_len as int));
    }
    Ok(out_len)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_is_canonical_intervals(union@),
        lo < hi,
    ensures
        res <==> exists|k: int| 0 <= k < union.len() && (#[trigger] union[k]).lo <= lo && hi <= union[k].hi,
        res <==> forall|x: u64| lo <= x && x < hi ==> #[trigger] spec_point_in_any(x, union@),
))]
pub fn interval_contained_in_canonical(lo: u64, hi: u64, union: &[HalfOpenInterval]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_canonical_pairwise_separated(union@);
    }

    let mut left: usize = 0;
    let mut right: usize = union.len();

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left <= right,
            right <= union.len(),
            spec_is_canonical_intervals(union@),
            spec_pairwise_strictly_separated(union@),
            lo < hi,
            forall|i: int| 0 <= i < left ==> (#[trigger] union[i]).hi <= lo,
            forall|i: int| right <= i < union.len() ==> lo < (#[trigger] union[i]).lo,
        decreases right - left,
    ))]
    while left < right {
        let mid = left.saturating_add(right.saturating_sub(left) / 2);
        let iv = union[mid];
        if iv.hi <= lo {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < mid + 1 implies (#[trigger] union[i]).hi <= lo by {
                    if i < mid as int {
                        assert(union[i].hi < union[mid as int].lo);
                        assert(union[mid as int].lo < union[mid as int].hi);
                    }
                };
            }
            left = mid.saturating_add(1);
        } else if lo < iv.lo {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| mid <= i < union.len() implies lo < (#[trigger] union[i]).lo by {
                    if i > mid as int {
                        assert(union[mid as int].hi < union[i].lo);
                        assert(union[mid as int].lo < union[mid as int].hi);
                    }
                };
            }
            right = mid;
        } else {
            let contained = hi <= iv.hi;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_canonical_interval_containment_equiv(lo, hi, union@);
                if contained {
                    assert(0 <= mid as int && (mid as int) < union.len());
                    assert(union[mid as int].lo <= lo && hi <= union[mid as int].hi);
                } else {
                    assert forall|k: int| 0 <= k < union.len() implies !((#[trigger] union[k]).lo <= lo && hi <= union[k].hi) by {
                        if k < mid as int {
                            assert(union[k].hi < union[mid as int].lo);
                        } else if k > mid as int {
                            assert(union[mid as int].hi < union[k].lo);
                        }
                    };
                }
            }
            return contained;
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_canonical_interval_containment_equiv(lo, hi, union@);
        assert forall|k: int| 0 <= k < union.len() implies !((#[trigger] union[k]).lo <= lo && hi <= union[k].hi) by {
            if k < left as int {
                assert(union[k].hi <= lo);
            } else {
                assert(lo < union[k].lo);
            }
        };
    }

    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_is_canonical_intervals(union@),
    ensures
        res <==> spec_point_in_any(x, union@),
))]
pub fn point_in_canonical(x: u64, union: &[HalfOpenInterval]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_canonical_pairwise_separated(union@);
    }

    let mut left: usize = 0;
    let mut right: usize = union.len();

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left <= right,
            right <= union.len(),
            spec_is_canonical_intervals(union@),
            spec_pairwise_strictly_separated(union@),
            forall|i: int| 0 <= i < left ==> (#[trigger] union[i]).hi <= x,
            forall|i: int| right <= i < union.len() ==> x < (#[trigger] union[i]).lo,
        decreases right - left,
    ))]
    while left < right {
        let mid = left.saturating_add(right.saturating_sub(left) / 2);
        let iv = union[mid];
        if iv.hi <= x {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < mid + 1 implies (#[trigger] union[i]).hi <= x by {
                    if i < mid as int {
                        assert(union[i].hi < union[mid as int].lo);
                        assert(union[mid as int].lo < union[mid as int].hi);
                    }
                };
            }
            left = mid.saturating_add(1);
        } else if x < iv.lo {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| mid <= i < union.len() implies x < (#[trigger] union[i]).lo by {
                    if i > mid as int {
                        assert(union[mid as int].hi < union[i].lo);
                        assert(union[mid as int].lo < union[mid as int].hi);
                    }
                };
            }
            right = mid;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_point_in_interval(x, union[mid as int]));
            }
            return true;
        }
    }

    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(unverified) => {
                verified_exec_bytes <= total_pf_x_bytes
                && unverified as int == spec_unverified_exec_bytes(total_pf_x_bytes, verified_exec_bytes)
            }
            Err(e) => {
                e == IntervalCoreError::VerifiedExceedsTotalExec
                && verified_exec_bytes > total_pf_x_bytes
            }
        }
))]
pub fn compute_unverified_exec_bytes(
    total_pf_x_bytes: u64,
    verified_exec_bytes: u64,
) -> Result<u64, IntervalCoreError> {
    if verified_exec_bytes > total_pf_x_bytes {
        Err(IntervalCoreError::VerifiedExceedsTotalExec)
    } else {
        Ok(total_pf_x_bytes.saturating_sub(verified_exec_bytes))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> current_unverified <= baseline_unverified,
))]
pub fn check_monotonic_unverified_gate(baseline_unverified: u64, current_unverified: u64) -> bool {
    current_unverified <= baseline_unverified
}
