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

/// Linear slot ownership conservation theorem: every slot in `slots` is owned
/// by either `Producer` or `Consumer` (exclusively), so their counts always sum
/// to `slots.len()`.
pub proof fn lemma_owner_conservation(slots: Seq<RingDescriptor>)
    ensures
        spec_count_owner(slots, SlotOwner::Producer)
            + spec_count_owner(slots, SlotOwner::Consumer) == slots.len(),
    decreases slots.len(),
{
    if slots.len() > 0 {
        lemma_owner_conservation(slots.drop_last());
        match slots.last().owner {
            SlotOwner::Producer => {},
            SlotOwner::Consumer => {},
        }
    }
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
        forall|k: int| 0 <= k < before.len() && k != idx ==> after[k] == before[k],
    ensures
        spec_count_owner(after, who)
            + spec_owner_match(before[idx].owner, who)
            == spec_count_owner(before, who)
                + spec_owner_match(after[idx].owner, who),
    decreases before.len(),
{
    let n = before.len();
    let b_init = before.drop_last();
    let a_init = after.drop_last();
    if idx == n - 1 {
        assert(forall|k: int| 0 <= k < b_init.len() ==> a_init[k] == b_init[k]);
        assert(a_init =~= b_init);
    } else {
        assert(after[n - 1] == before[n - 1]);
        assert(after.last() == before.last());
        assert(forall|k: int| 0 <= k < b_init.len() && k != idx ==> a_init[k] == b_init[k]);
        lemma_count_owner_update_one(b_init, a_init, idx, who);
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
    lemma_count_owner_update_one(s0, s1, prod_slot, SlotOwner::Producer);
    lemma_count_owner_update_one(s0, s1, prod_slot, SlotOwner::Consumer);
    lemma_count_owner_update_one(s1, s2, cons_slot, SlotOwner::Producer);
    lemma_count_owner_update_one(s1, s2, cons_slot, SlotOwner::Consumer);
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

/// Attempts to produce a descriptor into the ring by transferring linear slot
/// ownership from [`SlotOwner::Producer`] to [`SlotOwner::Consumer`].
///
/// Proves:
/// - `slots[slot_idx].owner == SlotOwner::Consumer` with `(arena_id, byte_len, seq = old prod_idx)`,
/// - all other slots `k != slot_idx` are untouched,
/// - `spec_count_owner(slots@, Producer) == old - 1`,
/// - `spec_count_owner(slots@, Consumer) == old + 1`,
/// - total ownership count is strictly conserved (`Producer + Consumer == slots.len()`),
/// - `spec_valid_ring_state(*state)` is preserved even across `u32::MAX -> 0` wraparound,
/// - on any error, both `state` and `slots` remain completely unmodified.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_valid_ring_state(*old(state)),
            old(slots).len() == old(state).cap,
        ensures
            final(slots).len() == old(slots).len(),
            spec_valid_ring_state(*final(state)),
            final(state).cap == old(state).cap,
            final(state).mask == old(state).mask,
            spec_count_owner(final(slots)@, SlotOwner::Producer)
                + spec_count_owner(final(slots)@, SlotOwner::Consumer) == final(slots).len(),
            match res {
                Ok(slot_idx) => {
                    slot_idx < final(slots).len()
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
                Err(LinearRingError::RingFull) => {
                    (spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) as usize)
                        == old(state).cap
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(LinearRingError::SlotNotOwnedByProducer) => {
                    (spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) as usize)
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

    let in_flight = ring_in_flight(state);
    if (in_flight as usize) >= state.cap {
        return Err(LinearRingError::RingFull);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_mask_in_bounds(state.prod_idx, state.cap, state.mask);
    }

    let slot_idx = (state.prod_idx as usize) & state.mask;
    if !matches!(slots[slot_idx].owner, SlotOwner::Producer) {
        return Err(LinearRingError::SlotNotOwnedByProducer);
    }

    let seq = state.prod_idx;
    slots[slot_idx] = RingDescriptor {
        owner: SlotOwner::Consumer,
        arena_id,
        byte_len,
        seq,
    };
    state.prod_idx = state.prod_idx.wrapping_add(1);

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_wrapping_in_flight_produce(old(state).prod_idx, old(state).cons_idx);
        lemma_count_owner_update_one(old(slots)@, slots@, slot_idx as int, SlotOwner::Producer);
        lemma_count_owner_update_one(old(slots)@, slots@, slot_idx as int, SlotOwner::Consumer);
        lemma_owner_conservation(slots@);
    }

    Ok(slot_idx)
}

/// Attempts to consume the next descriptor from the ring by transferring linear
/// slot ownership from [`SlotOwner::Consumer`] back to [`SlotOwner::Producer`].
///
/// Proves:
/// - `slots[slot_idx].owner == SlotOwner::Producer`,
/// - returned `(slot_idx, arena_id, byte_len)` matches the descriptor produced into `slot_idx`,
/// - all other slots `k != slot_idx` are untouched,
/// - `spec_count_owner(slots@, Producer) == old + 1`,
/// - `spec_count_owner(slots@, Consumer) == old - 1`,
/// - total ownership count is strictly conserved (`Producer + Consumer == slots.len()`),
/// - `spec_valid_ring_state(*state)` is preserved even across `u32::MAX -> 0` wraparound,
/// - on any error, both `state` and `slots` remain completely unmodified.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_valid_ring_state(*old(state)),
            old(slots).len() == old(state).cap,
        ensures
            final(slots).len() == old(slots).len(),
            spec_valid_ring_state(*final(state)),
            final(state).cap == old(state).cap,
            final(state).mask == old(state).mask,
            spec_count_owner(final(slots)@, SlotOwner::Producer)
                + spec_count_owner(final(slots)@, SlotOwner::Consumer) == final(slots).len(),
            match res {
                Ok((slot_idx, arena_id, byte_len)) => {
                    slot_idx < final(slots).len()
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
                Err(LinearRingError::RingEmpty) => {
                    spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) == 0u32
                        && *final(state) == *old(state)
                        && final(slots)@ == old(slots)@
                },
                Err(LinearRingError::SlotNotOwnedByConsumer) => {
                    spec_wrapping_sub_u32(old(state).prod_idx, old(state).cons_idx) > 0u32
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

    let in_flight = ring_in_flight(state);
    if in_flight == 0 {
        return Err(LinearRingError::RingEmpty);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_mask_in_bounds(state.cons_idx, state.cap, state.mask);
    }

    let slot_idx = (state.cons_idx as usize) & state.mask;
    let desc = slots[slot_idx];
    if !matches!(desc.owner, SlotOwner::Consumer) {
        return Err(LinearRingError::SlotNotOwnedByConsumer);
    }

    slots[slot_idx] = RingDescriptor {
        owner: SlotOwner::Producer,
        arena_id: desc.arena_id,
        byte_len: desc.byte_len,
        seq: desc.seq,
    };
    state.cons_idx = state.cons_idx.wrapping_add(1);

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_wrapping_in_flight_consume(old(state).prod_idx, old(state).cons_idx);
        lemma_count_owner_update_one(old(slots)@, slots@, slot_idx as int, SlotOwner::Producer);
        lemma_count_owner_update_one(old(slots)@, slots@, slot_idx as int, SlotOwner::Consumer);
        lemma_owner_conservation(slots@);
    }

    Ok((slot_idx, desc.arena_id, desc.byte_len))
}

/// Runtime ownership-conservation audit: verifies that `state` has a valid
/// power-of-two capacity/mask matching `slots.len()` and that the exact number
/// of `Consumer`-owned slots equals `ring_in_flight(state)` (returning
/// [`LinearRingError::OwnershipCorrupted`] on any discrepancy).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_valid_ring_state(*state)
                    && slots.len() == state.cap
                    && spec_count_owner(slots@, SlotOwner::Consumer)
                        == spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) as nat
            ),
            match res {
                Ok(()) => {
                    spec_valid_ring_state(*state)
                        && slots.len() == state.cap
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
                        && spec_count_owner(slots@, SlotOwner::Consumer)
                            != spec_wrapping_sub_u32(state.prod_idx, state.cons_idx) as nat
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_ring_ownership(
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

    let mut i: usize = 0;
    let mut cons_count: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cap == state.cap,
            slots.len() == cap,
            i <= cap,
            cons_count <= i,
            cons_count as nat == spec_count_owner(slots@.take(i as int), SlotOwner::Consumer),
        decreases cap - i,
    ))]
    while i < cap {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(slots@.take((i + 1) as int).drop_last() =~= slots@.take(i as int));
            assert(slots@.take((i + 1) as int).last() == slots[i as int]);
        }
        if matches!(slots[i].owner, SlotOwner::Consumer) {
            cons_count = cons_count.saturating_add(1);
        }
        i = i.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(slots@.take(cap as int) =~= slots@);
        lemma_owner_conservation(slots@);
    }

    if cons_count != in_flight as usize {
        return Err(LinearRingError::OwnershipCorrupted);
    }

    Ok(())
}
