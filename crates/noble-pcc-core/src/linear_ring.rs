//! Verus-verified `#![no_std]` Zero-Copy Linear-Ownership IPC Ring (`OS-2` Part A).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Linear ownership state of a single zero-copy ring descriptor slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotOwner {
    Producer,
    Consumer,
}

/// Zero-copy IPC descriptor referencing an arena buffer transferred linearly
/// between producer and consumer across a bounded ring.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingDescriptor {
    pub owner: SlotOwner,
    pub arena_id: u16,
    pub byte_len: u32,
    pub seq: u32,
}

/// Monotonic wrapping-index state for a power-of-two capacity linear IPC ring.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearRingState {
    pub cap: usize,
    pub mask: usize,
    pub prod_idx: u32,
    pub cons_idx: u32,
}

/// Fail-closed error codes returned by linear ring initialization, produce,
/// consume, and ownership-audit operations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinearRingError {
    InvalidCapacity,
    RingFull,
    RingEmpty,
    SlotNotOwnedByProducer,
    SlotNotOwnedByConsumer,
    OwnershipCorrupted,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact `u32` wrapping subtraction `a.wrapping_sub(b)`.
pub open spec fn spec_wrapping_sub_u32(a: u32, b: u32) -> u32 {
    if a >= b {
        (a - b) as u32
    } else {
        ((a as int) + 0x1_0000_0000 - (b as int)) as u32
    }
}

/// Exact `u32` wrapping addition `a.wrapping_add(b)`.
pub open spec fn spec_wrapping_add_u32(a: u32, b: u32) -> u32 {
    if (a as int) + (b as int) <= u32::MAX as int {
        ((a as int) + (b as int)) as u32
    } else {
        ((a as int) + (b as int) - 0x1_0000_0000) as u32
    }
}

/// Supported power-of-two ring capacities (`16 | 32 | 64 | 128 | 256`).
pub open spec fn spec_is_pow2_cap(cap: usize) -> bool {
    cap == 16usize
        || cap == 32usize
        || cap == 64usize
        || cap == 128usize
        || cap == 256usize
}

/// Complete ring state invariant: supported power-of-two capacity, exact bitmask
/// `cap - 1`, and wrapping in-flight count bounded by `cap`.
pub open spec fn spec_valid_ring_state(state: LinearRingState) -> bool {
    spec_is_pow2_cap(state.cap)
        && state.mask == (state.cap - 1) as usize
        && (spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) as usize) <= state.cap
}

/// Exact expected linear owner for slot index `slot_idx`:
/// `Consumer` iff `((slot_idx as u32).wrapping_sub(state.cons_idx) & (state.mask as u32)) < in_flight`.
pub open spec fn spec_slot_expected_owner(state: LinearRingState, slot_idx: int) -> SlotOwner {
    let dist: u32 = spec_wrapping_sub_u32(slot_idx as u32, state.cons_idx) & (state.mask as u32);
    if dist < spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) {
        SlotOwner::Consumer
    } else {
        SlotOwner::Producer
    }
}

/// Exact positional ring slot ownership invariant: every slot `i` matches its exact
/// wrapping distance from `state.cons_idx`.
pub open spec fn spec_ring_positional_ownership(
    state: LinearRingState,
    slots: Seq<RingDescriptor>,
) -> bool {
    forall|i: int| #![trigger slots[i]]
        0 <= i < slots.len() ==> slots[i].owner == spec_slot_expected_owner(state, i)
}

/// Structural owner match indicator (avoids `Decidable` prop evidence in Lean).
pub open spec fn spec_owner_match(a: SlotOwner, b: SlotOwner) -> nat {
    match a {
        SlotOwner::Producer => match b {
            SlotOwner::Producer => 1nat,
            SlotOwner::Consumer => 0nat,
        },
        SlotOwner::Consumer => match b {
            SlotOwner::Producer => 0nat,
            SlotOwner::Consumer => 1nat,
        },
    }
}

/// Exact count of descriptor slots in `slots` currently owned by `who`.
pub open spec fn spec_count_owner(slots: Seq<RingDescriptor>, who: SlotOwner) -> nat
    decreases slots.len(),
{
    if slots.len() == 0 {
        0nat
    } else {
        spec_count_owner(slots.drop_last(), who)
            + spec_owner_match(slots.last().owner, who)
    }
}

/// Explicit non-negativity of `spec_count_owner` in integer arithmetic.
proof fn lemma_count_owner_nonneg(slots: Seq<RingDescriptor>, who: SlotOwner)
    ensures
        spec_count_owner(slots, who) as int >= 0,
    decreases slots.len(),
{
    if slots.len() > 0 {
        lemma_count_owner_nonneg(slots.drop_last(), who);
        match slots.last().owner {
            SlotOwner::Producer => {},
            SlotOwner::Consumer => {},
        }
    }
}

/// One-step unfolding of `spec_count_owner` on prefix `subrange(0, m)`.
proof fn lemma_count_owner_take_step(slots: Seq<RingDescriptor>, m: int, who: SlotOwner)
    requires
        0 < m <= slots.len(),
    ensures
        spec_count_owner(slots.subrange(0, m), who) as int
            == spec_count_owner(slots.subrange(0, m - 1), who) as int
                + spec_owner_match(slots[m - 1].owner, who) as int,
{
    let p = slots.subrange(0, m);
    assert(p.len() == m);
    assert(p.drop_last() == slots.subrange(0, m - 1));
    assert(p.last() == slots[m - 1]);
    lemma_count_owner_nonneg(slots.subrange(0, m - 1), who);
    match slots[m - 1].owner {
        SlotOwner::Producer => {},
        SlotOwner::Consumer => {},
    }
}

/// Prefix congruence for `spec_count_owner` without sequence extensionality.
proof fn lemma_count_owner_prefix_eq(
    a: Seq<RingDescriptor>,
    b: Seq<RingDescriptor>,
    m: int,
    who: SlotOwner,
)
    requires
        0 <= m <= a.len(),
        m <= b.len(),
        forall|k: int| 0 <= k < m ==> #[trigger] a[k] == b[k],
    ensures
        spec_count_owner(a.subrange(0, m), who) == spec_count_owner(b.subrange(0, m), who),
    decreases m,
{
    if m > 0 {
        lemma_count_owner_prefix_eq(a, b, m - 1, who);
        lemma_count_owner_take_step(a, m, who);
        lemma_count_owner_take_step(b, m, who);
        assert(a[m - 1] == b[m - 1]);
        assert(spec_count_owner(a.subrange(0, m), who) == spec_count_owner(b.subrange(0, m), who));
    } else {
        assert(m == 0);
        assert(a.subrange(0, m) == Seq::<RingDescriptor>::empty());
        assert(b.subrange(0, m) == Seq::<RingDescriptor>::empty());
        assert(spec_count_owner(a.subrange(0, m), who) == spec_count_owner(b.subrange(0, m), who));
    }
}

/// Prefix conservation helper avoiding `natClip` in recursive induction.
proof fn lemma_owner_conservation_prefix(slots: Seq<RingDescriptor>, m: int)
    requires
        0 <= m <= slots.len(),
    ensures
        spec_count_owner(slots.subrange(0, m), SlotOwner::Producer) as int
            + spec_count_owner(slots.subrange(0, m), SlotOwner::Consumer) as int == m,
    decreases m,
{
    if m > 0 {
        lemma_owner_conservation_prefix(slots, m - 1);
        lemma_count_owner_take_step(slots, m, SlotOwner::Producer);
        lemma_count_owner_take_step(slots, m, SlotOwner::Consumer);
        match slots[m - 1].owner {
            SlotOwner::Producer => {
                assert(spec_owner_match(slots[m - 1].owner, SlotOwner::Producer) == 1nat);
                assert(spec_owner_match(slots[m - 1].owner, SlotOwner::Consumer) == 0nat);
            },
            SlotOwner::Consumer => {
                assert(spec_owner_match(slots[m - 1].owner, SlotOwner::Producer) == 0nat);
                assert(spec_owner_match(slots[m - 1].owner, SlotOwner::Consumer) == 1nat);
            },
        }
        assert(spec_count_owner(slots.subrange(0, m), SlotOwner::Producer) as int
            + spec_count_owner(slots.subrange(0, m), SlotOwner::Consumer) as int == m);
    } else {
        assert(m == 0);
        assert(slots.subrange(0, m) == Seq::<RingDescriptor>::empty());
        assert(spec_count_owner(slots.subrange(0, m), SlotOwner::Producer) == 0nat);
        assert(spec_count_owner(slots.subrange(0, m), SlotOwner::Consumer) == 0nat);
        assert(spec_count_owner(slots.subrange(0, m), SlotOwner::Producer) as int
            + spec_count_owner(slots.subrange(0, m), SlotOwner::Consumer) as int == m);
    }
}

/// Linear slot ownership conservation theorem: every slot in `slots` is owned
/// by either `Producer` or `Consumer` (exclusively), so their counts always sum
/// to `slots.len()`.
pub proof fn lemma_owner_conservation(slots: Seq<RingDescriptor>)
    ensures
        spec_count_owner(slots, SlotOwner::Producer)
            + spec_count_owner(slots, SlotOwner::Consumer) == slots.len(),
{
    lemma_count_owner_nonneg(slots, SlotOwner::Producer);
    lemma_count_owner_nonneg(slots, SlotOwner::Consumer);
    lemma_owner_conservation_prefix(slots, slots.len() as int);
    assert(slots.subrange(0, slots.len() as int) == slots);
}

/// Proves that masking any `u32` index cast to `usize` with `mask == cap - 1`
/// for a supported power-of-two capacity yields a strictly in-bounds slot index.
pub proof fn lemma_mask_in_bounds(idx: u32, cap: usize, mask: usize)
    requires
        spec_is_pow2_cap(cap),
        mask == (cap - 1) as usize,
    ensures
        0 <= (((idx as usize) & mask) as int),
        ((idx as usize) & mask) < cap,
{
    let x: usize = idx as usize;
    if cap == 16usize {
        assert((x & 15usize) < 16usize) by (bit_vector);
    } else if cap == 32usize {
        assert((x & 31usize) < 32usize) by (bit_vector);
    } else if cap == 64usize {
        assert((x & 63usize) < 64usize) by (bit_vector);
    } else if cap == 128usize {
        assert((x & 127usize) < 128usize) by (bit_vector);
    } else {
        assert(cap == 256usize);
        assert((x & 255usize) < 256usize) by (bit_vector);
    }
}

/// Proves that incrementing `prod_idx` modulo `2^32` increases the wrapping
/// in-flight distance by exactly `+1` whenever `in_flight < u32::MAX`.
pub proof fn lemma_wrapping_in_flight_produce(prod_idx: u32, cons_idx: u32)
    requires
        spec_wrapping_sub_u32(prod_idx, cons_idx) < u32::MAX,
    ensures
        spec_wrapping_sub_u32(spec_wrapping_add_u32(prod_idx, 1u32), cons_idx)
            == spec_wrapping_sub_u32(prod_idx, cons_idx) + 1,
{
}

/// Proves that incrementing `cons_idx` modulo `2^32` decreases the wrapping
/// in-flight distance by exactly `-1` whenever `in_flight > 0`.
pub proof fn lemma_wrapping_in_flight_consume(prod_idx: u32, cons_idx: u32)
    requires
        spec_wrapping_sub_u32(prod_idx, cons_idx) > 0u32,
    ensures
        spec_wrapping_sub_u32(prod_idx, spec_wrapping_add_u32(cons_idx, 1u32))
            == spec_wrapping_sub_u32(prod_idx, cons_idx) - 1,
{
}

/// Prefix induction for single-slot owner accounting without `natClip` or `=~=`.
proof fn lemma_count_owner_update_prefix(
    before: Seq<RingDescriptor>,
    after: Seq<RingDescriptor>,
    idx: int,
    m: int,
    who: SlotOwner,
)
    requires
        0 <= idx < m <= before.len(),
        m <= after.len(),
        forall|k: int| 0 <= k < m && k != idx ==> #[trigger] after[k] == before[k],
    ensures
        spec_count_owner(after.subrange(0, m), who) as int
            + spec_owner_match(before[idx].owner, who) as int
            == spec_count_owner(before.subrange(0, m), who) as int
                + spec_owner_match(after[idx].owner, who) as int,
    decreases m,
{
    lemma_count_owner_take_step(before, m, who);
    lemma_count_owner_take_step(after, m, who);
    if m - 1 == idx {
        lemma_count_owner_prefix_eq(before, after, idx, who);
        assert(spec_count_owner(after.subrange(0, m), who) as int
            + spec_owner_match(before[idx].owner, who) as int
            == spec_count_owner(before.subrange(0, m), who) as int
                + spec_owner_match(after[idx].owner, who) as int);
    } else {
        assert(after[m - 1] == before[m - 1]);
        lemma_count_owner_update_prefix(before, after, idx, m - 1, who);
        assert(spec_count_owner(after.subrange(0, m), who) as int
            + spec_owner_match(before[idx].owner, who) as int
            == spec_count_owner(before.subrange(0, m), who) as int
                + spec_owner_match(after[idx].owner, who) as int);
    }
}

/// Inductive accounting lemma for updating a single ring slot descriptor.
proof fn lemma_count_owner_update_one(
    before: Seq<RingDescriptor>,
    after: Seq<RingDescriptor>,
    idx: int,
    who: SlotOwner,
)
    requires
        before.len() == after.len(),
        0 <= idx < before.len(),
        forall|k: int| 0 <= k < before.len() && k != idx ==> #[trigger] after[k] == before[k],
    ensures
        spec_count_owner(before, who) as int >= 0,
        spec_count_owner(after, who) as int >= 0,
        spec_count_owner(after, who)
            + spec_owner_match(before[idx].owner, who)
            == spec_count_owner(before, who)
                + spec_owner_match(after[idx].owner, who),
{
    lemma_count_owner_nonneg(before, who);
    lemma_count_owner_nonneg(after, who);
    lemma_count_owner_update_prefix(before, after, idx, before.len() as int, who);
    assert(before.subrange(0, before.len() as int) == before);
    assert(after.subrange(0, after.len() as int) == after);
}

/// Focused Producer -> Consumer slot-transition accounting helper.
proof fn lemma_produce_slot_counts(
    before: Seq<RingDescriptor>,
    after: Seq<RingDescriptor>,
    idx: int,
)
    requires
        before.len() == after.len(),
        0 <= idx < before.len(),
        before[idx].owner == SlotOwner::Producer,
        after[idx].owner == SlotOwner::Consumer,
        forall|k: int| 0 <= k < before.len() && k != idx ==> #[trigger] after[k] == before[k],
    ensures
        spec_count_owner(before, SlotOwner::Producer) >= 1nat,
        spec_count_owner(after, SlotOwner::Producer)
            == spec_count_owner(before, SlotOwner::Producer) - 1,
        spec_count_owner(after, SlotOwner::Consumer)
            == spec_count_owner(before, SlotOwner::Consumer) + 1,
{
    lemma_count_owner_update_one(before, after, idx, SlotOwner::Producer);
    lemma_count_owner_update_one(before, after, idx, SlotOwner::Consumer);
    assert(spec_owner_match(before[idx].owner, SlotOwner::Producer) == 1nat);
    assert(spec_owner_match(after[idx].owner, SlotOwner::Producer) == 0nat);
    assert(spec_owner_match(before[idx].owner, SlotOwner::Consumer) == 0nat);
    assert(spec_owner_match(after[idx].owner, SlotOwner::Consumer) == 1nat);
}

/// Focused Consumer -> Producer slot-transition accounting helper.
proof fn lemma_consume_slot_counts(
    before: Seq<RingDescriptor>,
    after: Seq<RingDescriptor>,
    idx: int,
)
    requires
        before.len() == after.len(),
        0 <= idx < before.len(),
        before[idx].owner == SlotOwner::Consumer,
        after[idx].owner == SlotOwner::Producer,
        forall|k: int| 0 <= k < before.len() && k != idx ==> #[trigger] after[k] == before[k],
    ensures
        spec_count_owner(before, SlotOwner::Consumer) >= 1nat,
        spec_count_owner(after, SlotOwner::Producer)
            == spec_count_owner(before, SlotOwner::Producer) + 1,
        spec_count_owner(after, SlotOwner::Consumer)
            == spec_count_owner(before, SlotOwner::Consumer) - 1,
{
    lemma_count_owner_update_one(before, after, idx, SlotOwner::Producer);
    lemma_count_owner_update_one(before, after, idx, SlotOwner::Consumer);
    assert(spec_owner_match(before[idx].owner, SlotOwner::Producer) == 0nat);
    assert(spec_owner_match(after[idx].owner, SlotOwner::Producer) == 1nat);
    assert(spec_owner_match(before[idx].owner, SlotOwner::Consumer) == 1nat);
    assert(spec_owner_match(after[idx].owner, SlotOwner::Consumer) == 0nat);
}

/// Non-consumer slot contributes `0` to `Consumer` owner count.
proof fn lemma_not_consumer_match_zero(owner: SlotOwner)
    requires
        owner != SlotOwner::Consumer,
    ensures
        spec_owner_match(owner, SlotOwner::Consumer) == 0nat,
{
    match owner {
        SlotOwner::Producer => {
            assert(spec_owner_match(owner, SlotOwner::Consumer) == 0nat);
        },
        SlotOwner::Consumer => {
            assert(spec_owner_match(owner, SlotOwner::Consumer) == 0nat);
        },
    }
}

/// Full-cycle ownership conservation theorem: a produce step (`Producer -> Consumer`
/// at `prod_slot`) followed by a consume step (`Consumer -> Producer` at `cons_slot`)
/// restores the exact `Producer` and `Consumer` slot counts and preserves total
/// conservation `Producer + Consumer == len`.
pub proof fn lemma_full_cycle_preserves_conservation(
    s0: Seq<RingDescriptor>,
    s1: Seq<RingDescriptor>,
    s2: Seq<RingDescriptor>,
    prod_slot: int,
    cons_slot: int,
)
    requires
        s0.len() == s1.len(),
        s1.len() == s2.len(),
        0 <= prod_slot < s0.len(),
        0 <= cons_slot < s1.len(),
        s0[prod_slot].owner == SlotOwner::Producer,
        s1[prod_slot].owner == SlotOwner::Consumer,
        forall|k: int| 0 <= k < s0.len() && k != prod_slot ==> s1[k] == s0[k],
        s1[cons_slot].owner == SlotOwner::Consumer,
        s2[cons_slot].owner == SlotOwner::Producer,
        forall|k: int| 0 <= k < s1.len() && k != cons_slot ==> s2[k] == s1[k],
    ensures
        spec_count_owner(s1, SlotOwner::Producer) + 1 == spec_count_owner(s0, SlotOwner::Producer),
        spec_count_owner(s1, SlotOwner::Consumer) == spec_count_owner(s0, SlotOwner::Consumer) + 1,
        spec_count_owner(s2, SlotOwner::Producer) == spec_count_owner(s0, SlotOwner::Producer),
        spec_count_owner(s2, SlotOwner::Consumer) == spec_count_owner(s0, SlotOwner::Consumer),
        spec_count_owner(s2, SlotOwner::Producer)
            + spec_count_owner(s2, SlotOwner::Consumer) == s0.len(),
{
    lemma_produce_slot_counts(s0, s1, prod_slot);
    lemma_consume_slot_counts(s1, s2, cons_slot);
    lemma_count_owner_nonneg(s0, SlotOwner::Producer);
    lemma_count_owner_nonneg(s0, SlotOwner::Consumer);
    lemma_count_owner_nonneg(s1, SlotOwner::Producer);
    lemma_count_owner_nonneg(s1, SlotOwner::Consumer);
    lemma_count_owner_nonneg(s2, SlotOwner::Producer);
    lemma_count_owner_nonneg(s2, SlotOwner::Consumer);
    lemma_owner_conservation(s2);
}

} // verus!

/// Initializes a [`LinearRingState`] after validating that `cap` is a supported
/// power-of-two capacity (`16 | 32 | 64 | 128 | 256`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_is_pow2_cap(cap),
            match res {
                Ok(state) => {
                    spec_valid_ring_state(state)
                        && state.cap == cap
                        && state.mask == (cap - 1) as usize
                        && state.prod_idx == 0u32
                        && state.cons_idx == 0u32
                        && spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) == 0u32
                },
                Err(LinearRingError::InvalidCapacity) => !spec_is_pow2_cap(cap),
                Err(_) => false,
            },
    )
)]
pub fn init_linear_ring(cap: usize) -> Result<LinearRingState, LinearRingError> {
    if cap != 16 && cap != 32 && cap != 64 && cap != 128 && cap != 256 {
        return Err(LinearRingError::InvalidCapacity);
    }
    Ok(LinearRingState {
        cap,
        mask: cap.saturating_sub(1),
        prod_idx: 0,
        cons_idx: 0,
    })
}

/// Computes the exact number of in-flight descriptors (`prod_idx.wrapping_sub(cons_idx)`),
/// exact across `u32::MAX -> 0` wraparound.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_wrapping_sub_u32(state.prod_idx, state.cons_idx),
    )
)]
pub fn ring_in_flight(state: &LinearRingState) -> u32 {
    state.prod_idx.wrapping_sub(state.cons_idx)
}

/// Exact equality predicate for `SlotOwner::Producer` with biconditional Verus spec.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (owner == SlotOwner::Producer),
    )
)]
fn is_producer_owner(owner: SlotOwner) -> bool {
    match owner {
        SlotOwner::Producer => true,
        SlotOwner::Consumer => false,
    }
}

/// Exact equality predicate for `SlotOwner::Consumer` with biconditional Verus spec.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (owner == SlotOwner::Consumer),
    )
)]
fn is_consumer_owner(owner: SlotOwner) -> bool {
    match owner {
        SlotOwner::Producer => false,
        SlotOwner::Consumer => true,
    }
}

/// Masks a wrapping `u32` ring cursor into an in-bounds slot index, keeping Lean VCs compact.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_is_pow2_cap(_cap),
            mask == (_cap - 1) as usize,
        ensures
            res == ((idx as usize) & mask),
            res < _cap,
    )
)]
fn ring_slot_index(idx: u32, _cap: usize, mask: usize) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_mask_in_bounds(idx, _cap, mask);
    }
    (idx as usize) & mask
}

/// Wrapping `+ 1` on `u32` ring cursors with clean spec postcondition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_wrapping_add_u32(idx, 1u32),
    )
)]
fn ring_wrapping_inc_u32(idx: u32) -> u32 {
    idx.wrapping_add(1)
}

/// Runtime ring state and slice geometry validator (prevents panic on erased `requires`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (spec_valid_ring_state(*state) && slots.len() == state.cap),
            match res {
                Ok(()) => spec_valid_ring_state(*state) && slots.len() == state.cap,
                Err(LinearRingError::InvalidCapacity) => {
                    !spec_valid_ring_state(*state) || slots.len() != state.cap
                },
                Err(_) => false,
            },
    )
)]
fn validate_ring_state_and_slice(
    state: &LinearRingState,
    slots: &[RingDescriptor],
) -> Result<(), LinearRingError> {
    let cap = state.cap;
    if cap != 16 && cap != 32 && cap != 64 && cap != 128 && cap != 256 {
        return Err(LinearRingError::InvalidCapacity);
    }
    if state.mask != cap.saturating_sub(1) || slots.len() != cap {
        return Err(LinearRingError::InvalidCapacity);
    }
    let in_flight = ring_in_flight(state);
    if (in_flight as usize) > cap {
        return Err(LinearRingError::InvalidCapacity);
    }
    Ok(())
}

/// Attempts to produce a descriptor into the ring by transferring linear slot
/// ownership from [`SlotOwner::Producer`] to [`SlotOwner::Consumer`].
///
/// Fully fail-closed at runtime (validates ring capacity, mask, slice length, and
/// slot index bounds without relying on erased Verus `requires`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(slots).len() == old(slots).len(),
            spec_count_owner(final(slots)@, SlotOwner::Producer)
                + spec_count_owner(final(slots)@, SlotOwner::Consumer) == final(slots).len(),
            match res {
                Ok(slot_idx) => {
                    spec_valid_ring_state(*old(state))
                        && old(slots).len() == old(state).cap
                        && spec_valid_ring_state(*final(state))
                        && final(state).cap == old(state).cap
                        && final(state).mask == old(state).mask
                        && slot_idx < final(slots).len()
                        && slot_idx == ((old(state).prod_idx as usize) & old(state).mask)
                        && (spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) as usize)
                            < old(state).cap
                        && old(slots)[slot_idx as int].owner == SlotOwner::Producer
                        && final(slots)[slot_idx as int] == (RingDescriptor {
                            owner: SlotOwner::Consumer,
                            arena_id,
                            byte_len,
                            seq: old(state).prod_idx,
                        })
                        && (forall|k: int|
                            0 <= k < final(slots).len() && k != slot_idx as int
                                ==> final(slots)[k] == old(slots)[k])
                        && final(state).prod_idx == spec_wrapping_add_u32(old(state).prod_idx, 1u32)
                        && final(state).cons_idx == old(state).cons_idx
                        && spec_wrapping_sub_u32(final(state).prod_idx, final(state).cons_idx)
                            == spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) + 1
                        && spec_count_owner(old(slots)@, SlotOwner::Producer) >= 1nat
                        && spec_count_owner(final(slots)@, SlotOwner::Producer)
                            == spec_count_owner(old(slots)@, SlotOwner::Producer) - 1
                        && spec_count_owner(final(slots)@, SlotOwner::Consumer)
                            == spec_count_owner(old(slots)@, SlotOwner::Consumer) + 1
                },
                Err(LinearRingError::InvalidCapacity) => {
                    (!spec_valid_ring_state(*old(state)) || old(slots).len() != old(state).cap)
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(LinearRingError::RingFull) => {
                    spec_valid_ring_state(*old(state))
                        && old(slots).len() == old(state).cap
                        && (spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) as usize)
                            == old(state).cap
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(LinearRingError::SlotNotOwnedByProducer) => {
                    spec_valid_ring_state(*old(state))
                        && old(slots).len() == old(state).cap
                        && (spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) as usize)
                            < old(state).cap
                        && ((old(state).prod_idx as usize) & old(state).mask) < old(slots).len()
                        && old(slots)[((old(state).prod_idx as usize) & old(state).mask) as int].owner
                            != SlotOwner::Producer
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(_) => false,
            },
    )
)]
pub fn ring_try_produce(
    state: &mut LinearRingState,
    slots: &mut [RingDescriptor],
    arena_id: u16,
    byte_len: u32,
) -> Result<usize, LinearRingError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_owner_conservation(slots@);
    }

    validate_ring_state_and_slice(state, slots)?;

    let in_flight = ring_in_flight(state);
    if (in_flight as usize) >= state.cap {
        return Err(LinearRingError::RingFull);
    }

    let slot_idx = ring_slot_index(state.prod_idx, state.cap, state.mask);
    if slot_idx >= slots.len() {
        return Err(LinearRingError::InvalidCapacity);
    }
    if !is_producer_owner(slots[slot_idx].owner) {
        return Err(LinearRingError::SlotNotOwnedByProducer);
    }

    let seq = state.prod_idx;
    slots[slot_idx] = RingDescriptor {
        owner: SlotOwner::Consumer,
        arena_id,
        byte_len,
        seq,
    };
    let next_prod = ring_wrapping_inc_u32(state.prod_idx);
    state.prod_idx = next_prod;

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_wrapping_in_flight_produce(old(state).prod_idx, old(state).cons_idx);
        lemma_produce_slot_counts(old(slots)@, slots@, slot_idx as int);
        lemma_owner_conservation(slots@);
        assert(forall|k: int|
            0 <= k < slots@.len() && k != slot_idx as int ==> slots@[k] == old(slots)@[k]);
    }

    Ok(slot_idx)
}

/// Attempts to consume the next descriptor from the ring by transferring linear
/// slot ownership from [`SlotOwner::Consumer`] back to [`SlotOwner::Producer`].
///
/// Fully fail-closed at runtime (validates ring capacity, mask, slice length, and
/// slot index bounds without relying on erased Verus `requires`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(slots).len() == old(slots).len(),
            spec_count_owner(final(slots)@, SlotOwner::Producer)
                + spec_count_owner(final(slots)@, SlotOwner::Consumer) == final(slots).len(),
            match res {
                Ok((slot_idx, arena_id, byte_len)) => {
                    spec_valid_ring_state(*old(state))
                        && old(slots).len() == old(state).cap
                        && spec_valid_ring_state(*final(state))
                        && final(state).cap == old(state).cap
                        && final(state).mask == old(state).mask
                        && slot_idx < final(slots).len()
                        && slot_idx == ((old(state).cons_idx as usize) & old(state).mask)
                        && spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) > 0u32
                        && old(slots)[slot_idx as int].owner == SlotOwner::Consumer
                        && arena_id == old(slots)[slot_idx as int].arena_id
                        && byte_len == old(slots)[slot_idx as int].byte_len
                        && final(slots)[slot_idx as int].owner == SlotOwner::Producer
                        && final(slots)[slot_idx as int].arena_id == arena_id
                        && final(slots)[slot_idx as int].byte_len == byte_len
                        && final(slots)[slot_idx as int].seq == old(slots)[slot_idx as int].seq
                        && (forall|k: int|
                            0 <= k < final(slots).len() && k != slot_idx as int
                                ==> final(slots)[k] == old(slots)[k])
                        && final(state).prod_idx == old(state).prod_idx
                        && final(state).cons_idx == spec_wrapping_add_u32(old(state).cons_idx, 1u32)
                        && spec_wrapping_sub_u32(final(state).prod_idx, final(state).cons_idx)
                            == spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) - 1
                        && spec_count_owner(old(slots)@, SlotOwner::Consumer) >= 1nat
                        && spec_count_owner(final(slots)@, SlotOwner::Producer)
                            == spec_count_owner(old(slots)@, SlotOwner::Producer) + 1
                        && spec_count_owner(final(slots)@, SlotOwner::Consumer)
                            == spec_count_owner(old(slots)@, SlotOwner::Consumer) - 1
                },
                Err(LinearRingError::InvalidCapacity) => {
                    (!spec_valid_ring_state(*old(state)) || old(slots).len() != old(state).cap)
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(LinearRingError::RingEmpty) => {
                    spec_valid_ring_state(*old(state))
                        && old(slots).len() == old(state).cap
                        && spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) == 0u32
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(LinearRingError::SlotNotOwnedByConsumer) => {
                    spec_valid_ring_state(*old(state))
                        && old(slots).len() == old(state).cap
                        && spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) > 0u32
                        && ((old(state).cons_idx as usize) & old(state).mask) < old(slots).len()
                        && old(slots)[((old(state).cons_idx as usize) & old(state).mask) as int].owner
                            != SlotOwner::Consumer
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(_) => false,
            },
    )
)]
pub fn ring_try_consume(
    state: &mut LinearRingState,
    slots: &mut [RingDescriptor],
) -> Result<(usize, u16, u32), LinearRingError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_owner_conservation(slots@);
    }

    validate_ring_state_and_slice(state, slots)?;

    let in_flight = ring_in_flight(state);
    if in_flight == 0 {
        return Err(LinearRingError::RingEmpty);
    }

    let slot_idx = ring_slot_index(state.cons_idx, state.cap, state.mask);
    if slot_idx >= slots.len() {
        return Err(LinearRingError::InvalidCapacity);
    }
    let desc = slots[slot_idx];
    if !is_consumer_owner(desc.owner) {
        return Err(LinearRingError::SlotNotOwnedByConsumer);
    }

    slots[slot_idx] = RingDescriptor {
        owner: SlotOwner::Producer,
        arena_id: desc.arena_id,
        byte_len: desc.byte_len,
        seq: desc.seq,
    };
    let next_cons = ring_wrapping_inc_u32(state.cons_idx);
    state.cons_idx = next_cons;

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_wrapping_in_flight_consume(old(state).prod_idx, old(state).cons_idx);
        lemma_consume_slot_counts(old(slots)@, slots@, slot_idx as int);
        lemma_owner_conservation(slots@);
        assert(forall|k: int|
            0 <= k < slots@.len() && k != slot_idx as int ==> slots@[k] == old(slots)@[k]);
    }

    Ok((slot_idx, desc.arena_id, desc.byte_len))
}

/// Runtime positional and count ownership-conservation audit: verifies that `state`
/// has a valid power-of-two capacity/mask matching `slots.len()`, that EVERY slot `i`
/// has the exact positional owner expected by its wrapping distance from `state.cons_idx`,
/// and that the exact number of `Consumer`-owned slots equals `ring_in_flight(state)`
/// (returning [`LinearRingError::OwnershipCorrupted`] on any discrepancy).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_valid_ring_state(*state)
                    && slots.len() == state.cap
                    && spec_ring_positional_ownership(*state, slots@)
                    && spec_count_owner(slots@, SlotOwner::Consumer)
                        == spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) as nat
            ),
            match res {
                Ok(()) => {
                    spec_valid_ring_state(*state)
                        && slots.len() == state.cap
                        && spec_ring_positional_ownership(*state, slots@)
                        && spec_count_owner(slots@, SlotOwner::Consumer)
                            == spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) as nat
                        && spec_count_owner(slots@, SlotOwner::Producer)
                            + spec_count_owner(slots@, SlotOwner::Consumer) == slots.len()
                },
                Err(LinearRingError::InvalidCapacity) => {
                    !spec_valid_ring_state(*state) || slots.len() != state.cap
                },
                Err(LinearRingError::OwnershipCorrupted) => {
                    spec_valid_ring_state(*state)
                        && slots.len() == state.cap
                        && (!spec_ring_positional_ownership(*state, slots@)
                            || spec_count_owner(slots@, SlotOwner::Consumer)
                                != spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) as nat)
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_ring_ownership(
    state: &LinearRingState,
    slots: &[RingDescriptor],
) -> Result<(), LinearRingError> {
    validate_ring_state_and_slice(state, slots)?;
    let cap = state.cap;
    let in_flight = ring_in_flight(state);

    let mut i: usize = 0;
    let mut cons_count: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_valid_ring_state(*state),
            cap == state.cap,
            slots.len() == cap,
            in_flight == spec_wrapping_sub_u32(state.prod_idx, state.cons_idx),
            i <= cap,
            cons_count <= i,
            cons_count as nat == spec_count_owner(slots@.take(i as int), SlotOwner::Consumer),
            forall|k: int| #![trigger slots@[k]]
                0 <= k < i as int ==> slots@[k].owner == spec_slot_expected_owner(*state, k),
        decreases cap - i,
    ))]
    while i < cap {
        let next_i = i.saturating_add(1);
        let dist: u32 = (i as u32).wrapping_sub(state.cons_idx) & (state.mask as u32);
        let expected_consumer = dist < in_flight;
        let is_cons = is_consumer_owner(slots[i].owner);
        if is_cons != expected_consumer {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(slots@[i as int].owner != spec_slot_expected_owner(*state, i as int));
                assert(!spec_ring_positional_ownership(*state, slots@));
            }
            return Err(LinearRingError::OwnershipCorrupted);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next_i as int == (i as int) + 1);
            assert(slots@[i as int].owner == spec_slot_expected_owner(*state, i as int));
            lemma_count_owner_take_step(slots@, next_i as int, SlotOwner::Consumer);
        }
        if is_cons {
            let next_cons = cons_count.saturating_add(1);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(slots@[i as int].owner == SlotOwner::Consumer);
                assert(spec_owner_match(slots@[i as int].owner, SlotOwner::Consumer) == 1nat);
                assert(next_cons as int == (cons_count as int) + 1);
                assert(next_cons as nat == spec_count_owner(slots@.take(next_i as int), SlotOwner::Consumer));
            }
            cons_count = next_cons;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(slots@[i as int].owner != SlotOwner::Consumer);
                lemma_not_consumer_match_zero(slots@[i as int].owner);
                assert(cons_count as nat == spec_count_owner(slots@.take(next_i as int), SlotOwner::Consumer));
            }
        }
        i = next_i;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(slots@.take(cap as int) == slots@);
        lemma_owner_conservation(slots@);
    }

    if cons_count != in_flight as usize {
        return Err(LinearRingError::OwnershipCorrupted);
    }

    Ok(())
}
