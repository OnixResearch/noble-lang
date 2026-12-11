//! Verus-verified `#![no_std]` Noble OS Capability, Disjoint-Arena &
//! Scheme-Table Kernel Core (`OS-1` Part A).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Capability right: read access to the bound arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_RIGHT_READ: u32 = 1 << 0;

/// Capability right: write access to the bound arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_RIGHT_WRITE: u32 = 1 << 1;

/// Capability right: execute access to the bound arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_RIGHT_EXEC: u32 = 1 << 2;

/// Capability right: delegate (attenuated) copies of this capability to another SIP.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_RIGHT_DELEGATE: u32 = 1 << 3;

/// Capability right: bind a provider entry in the OS scheme registry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_RIGHT_SCHEME_BIND: u32 = 1 << 4;

/// Bitmask of all defined capability rights (`0x1F`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_RIGHT_ALL: u32 = 0x1F;

/// Arena memory permission flag: readable.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ARENA_FLAG_READ: u32 = 1 << 0;

/// Arena memory permission flag: writable (mutually exclusive with [`ARENA_FLAG_EXEC`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ARENA_FLAG_WRITE: u32 = 1 << 1;

/// Arena memory permission flag: executable (mutually exclusive with [`ARENA_FLAG_WRITE`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ARENA_FLAG_EXEC: u32 = 1 << 2;

/// Hardware 4 KiB page alignment granularity for arena bases and lengths.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PAGE_SIZE_4K: u64 = 4096;

/// Unforgeable generational handle referencing a slot in the capability table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapHandle {
    pub slot: u16,
    pub gen: u32,
    pub rights: u32,
}

/// Kernel capability table entry binding an arena and rights to an owning SIP.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapEntry {
    pub active: bool,
    pub gen: u32,
    pub owner_sip: u16,
    pub arena_id: u16,
    pub rights: u32,
}

/// Physical memory arena descriptor owned linearly by a single SIP.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaDescriptor {
    pub base: u64,
    pub len: u64,
    pub owner_sip: u16,
    pub flags: u32,
}

/// Well-known Noble OS URI scheme kinds registered in the scheme table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchemeKind {
    Tty,
    Sys,
    Net,
    Kv,
    Proc,
    Blk,
    Fs,
    Exec,
    Mesh,
}

/// Entry binding a [`SchemeKind`] to a provider SIP and its backing capability slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchemeBinding {
    pub active: bool,
    pub scheme: SchemeKind,
    pub provider_sip: u16,
    pub cap_slot: u16,
}

/// Fail-closed error codes returned by capability, arena, and scheme validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapArenaError {
    NullOrZeroArena,
    UnalignedArena,
    ArenaOverflow,
    ArenaWxViolation,
    ArenaOverlap,
    InvalidArenaIndex,
    NotArenaOwner,
    InvalidCapSlot,
    InactiveCap,
    GenerationMismatch,
    InsufficientRights,
    InvalidRightsMask,
    DuplicateSchemeBinding,
    SchemeNotBound,
}

#[cfg(verus_keep_ghost)]
verus! {

/// True iff `rights` contains no undefined bits outside `CAP_RIGHT_ALL`.
pub open spec fn spec_valid_rights(rights: u32) -> bool {
    (rights & !CAP_RIGHT_ALL) == 0u32
}

/// True iff `addr` lies in the half-open physical byte range `[a.base, a.base + a.len)`.
pub open spec fn spec_arena_contains(a: ArenaDescriptor, addr: int) -> bool {
    (a.base as int) <= addr && addr < (a.base as int) + (a.len as int)
}

/// True iff two arenas have disjoint half-open physical byte ranges.
pub open spec fn spec_arenas_disjoint(a: ArenaDescriptor, b: ArenaDescriptor) -> bool {
    (a.base as int) + (a.len as int) <= (b.base as int)
        || (b.base as int) + (b.len as int) <= (a.base as int)
}

/// Complete single-arena validity predicate: non-null, non-empty, 4 KiB page-aligned
/// base and length, non-wrapping in `u64`, and strict W^X (`!(W && X)`).
pub open spec fn spec_valid_arena(a: ArenaDescriptor) -> bool {
    a.base > 0u64
        && a.len > 0u64
        && (a.base as int) % (PAGE_SIZE_4K as int) == 0
        && (a.len as int) % (PAGE_SIZE_4K as int) == 0
        && (a.base as int) + (a.len as int) <= u64::MAX as int
        && ((a.flags & ARENA_FLAG_WRITE) == 0u32 || (a.flags & ARENA_FLAG_EXEC) == 0u32)
}

/// Complete arena table validity predicate: every arena is individually valid and
/// every distinct pair `(i, j)` is strictly disjoint.
pub open spec fn spec_valid_disjoint_arena_table(arenas: Seq<ArenaDescriptor>) -> bool {
    (forall|i: int| #![trigger arenas[i]] 0 <= i < arenas.len() ==> spec_valid_arena(arenas[i]))
        && (forall|i: int, j: int| #![trigger arenas[i], arenas[j]]
            0 <= i < j < arenas.len() ==> spec_arenas_disjoint(arenas[i], arenas[j]))
}

/// Exact count of arenas in `arenas` currently owned by `sip`.
pub open spec fn spec_count_arenas_owned_by(arenas: Seq<ArenaDescriptor>, sip: u16) -> nat
    decreases arenas.len(),
{
    if arenas.len() == 0 {
        0nat
    } else {
        spec_count_arenas_owned_by(arenas.drop_last(), sip)
            + if arenas.last().owner_sip == sip { 1nat } else { 0nat }
    }
}

/// Complete capability handle validation predicate for `lookup_cap_handle`.
pub open spec fn spec_cap_lookup_valid(
    table: Seq<CapEntry>,
    handle: CapHandle,
    caller_sip: u16,
    required_rights: u32,
) -> bool {
    spec_valid_rights(required_rights)
        && (handle.slot as int) < table.len()
        && table[handle.slot as int].active
        && table[handle.slot as int].gen == handle.gen
        && table[handle.slot as int].owner_sip == caller_sip
        && (table[handle.slot as int].rights & required_rights) == required_rights
        && (handle.rights & required_rights) == required_rights
}

/// Complete scheme registry uniqueness predicate: no two distinct active bindings
/// claim the same `SchemeKind`.
pub open spec fn spec_scheme_registry_unique(bindings: Seq<SchemeBinding>) -> bool {
    forall|i: int, j: int| #![trigger bindings[i], bindings[j]]
        0 <= i < j < bindings.len()
            && bindings[i].active
            && bindings[j].active
            ==> bindings[i].scheme != bindings[j].scheme
}

/// Instantiates pairwise disjointness from `spec_valid_disjoint_arena_table`.
proof fn lemma_disjoint_table_at(arenas: Seq<ArenaDescriptor>, p: int, q: int)
    requires
        spec_valid_disjoint_arena_table(arenas),
        0 <= p < q < arenas.len(),
    ensures
        spec_arenas_disjoint(arenas[p], arenas[q]),
{
}

/// Instantiates uniqueness from `spec_scheme_registry_unique`.
proof fn lemma_scheme_registry_unique_at(bindings: Seq<SchemeBinding>, p: int, q: int)
    requires
        spec_scheme_registry_unique(bindings),
        0 <= p < q < bindings.len(),
        bindings[p].active,
        bindings[q].active,
    ensures
        bindings[p].scheme != bindings[q].scheme,
{
}

/// Exact bit-level identities for capability right constants.
pub proof fn lemma_cap_right_constants_exact()
    ensures
        CAP_RIGHT_READ == 1u32,
        CAP_RIGHT_WRITE == 2u32,
        CAP_RIGHT_EXEC == 4u32,
        CAP_RIGHT_DELEGATE == 8u32,
        CAP_RIGHT_SCHEME_BIND == 16u32,
        CAP_RIGHT_ALL == 0x1Fu32,
        spec_valid_rights(CAP_RIGHT_DELEGATE),
        (CAP_RIGHT_READ
            | CAP_RIGHT_WRITE
            | CAP_RIGHT_EXEC
            | CAP_RIGHT_DELEGATE
            | CAP_RIGHT_SCHEME_BIND) == CAP_RIGHT_ALL,
{
    assert((1u32 << 0u32) == 1u32) by (bit_vector);
    assert((1u32 << 1u32) == 2u32) by (bit_vector);
    assert((1u32 << 2u32) == 4u32) by (bit_vector);
    assert((1u32 << 3u32) == 8u32) by (bit_vector);
    assert((1u32 << 4u32) == 16u32) by (bit_vector);
    assert((8u32 & !0x1Fu32) == 0u32) by (bit_vector);
    assert((1u32 | 2u32 | 4u32 | 8u32 | 16u32) == 0x1Fu32) by (bit_vector);
}

/// Proves monotonic non-escalation for bitwise rights attenuation: masking
/// `parent_rights` by `mask` can never introduce a bit absent from `parent_rights`,
/// absent from `mask`, or outside `all_mask`.
pub proof fn lemma_attenuate_rights_monotone(parent_rights: u32, mask: u32, all_mask: u32)
    requires
        (parent_rights & !all_mask) == 0u32,
        (mask & !all_mask) == 0u32,
    ensures
        ((parent_rights & mask) & !parent_rights) == 0u32,
        ((parent_rights & mask) & !mask) == 0u32,
        ((parent_rights & mask) & !all_mask) == 0u32,
{
    assert(((parent_rights & mask) & !parent_rights) == 0u32) by (bit_vector);
    assert(((parent_rights & mask) & !mask) == 0u32) by (bit_vector);
    assert(
        ((parent_rights & !all_mask) == 0u32)
            ==> (((parent_rights & mask) & !all_mask) == 0u32)
    ) by (bit_vector);
}

/// Proves that delegating with effective parent rights `entry_rights & handle_rights`
/// masked by `mask` yields child rights that are a subset of `entry_rights`,
/// `handle_rights`, `mask`, and `all_mask`.
pub proof fn lemma_delegate_rights_subset(
    entry_rights: u32,
    handle_rights: u32,
    mask: u32,
    all_mask: u32,
)
    requires
        ((entry_rights & handle_rights) & !all_mask) == 0u32,
        (mask & !all_mask) == 0u32,
    ensures
        (((entry_rights & handle_rights) & mask) & !entry_rights) == 0u32,
        (((entry_rights & handle_rights) & mask) & !handle_rights) == 0u32,
        (((entry_rights & handle_rights) & mask) & !(entry_rights & handle_rights)) == 0u32,
        (((entry_rights & handle_rights) & mask) & !mask) == 0u32,
        (((entry_rights & handle_rights) & mask) & !all_mask) == 0u32,
{
    assert((((entry_rights & handle_rights) & mask) & !entry_rights) == 0u32) by (bit_vector);
    assert((((entry_rights & handle_rights) & mask) & !handle_rights) == 0u32) by (bit_vector);
    assert(
        (((entry_rights & handle_rights) & mask) & !(entry_rights & handle_rights)) == 0u32
    ) by (bit_vector);
    assert((((entry_rights & handle_rights) & mask) & !mask) == 0u32) by (bit_vector);
    assert(
        (((entry_rights & handle_rights) & !all_mask) == 0u32)
            ==> ((((entry_rights & handle_rights) & mask) & !all_mask) == 0u32)
    ) by (bit_vector);
}

/// Unique physical-address ownership theorem: in any valid disjoint arena table,
/// any physical byte address belongs to AT MOST ONE arena, and therefore has at
/// most one owning SIP.
pub proof fn lemma_valid_arena_table_unique_owner(
    arenas: Seq<ArenaDescriptor>,
    addr: int,
    i: int,
    j: int,
)
    requires
        spec_valid_disjoint_arena_table(arenas),
        0 <= i < arenas.len(),
        0 <= j < arenas.len(),
        spec_arena_contains(arenas[i], addr),
        spec_arena_contains(arenas[j], addr),
    ensures
        i == j,
        arenas[i].owner_sip == arenas[j].owner_sip,
{
    if i < j {
        assert(spec_arenas_disjoint(arenas[i], arenas[j]));
    } else if j < i {
        assert(spec_arenas_disjoint(arenas[j], arenas[i]));
    }
}

/// Inductive accounting lemma for updating a single arena's `owner_sip`.
proof fn lemma_count_update_one(
    before: Seq<ArenaDescriptor>,
    after: Seq<ArenaDescriptor>,
    idx: int,
    sip: u16,
)
    requires
        before.len() == after.len(),
        0 <= idx < before.len(),
        forall|k: int| 0 <= k < before.len() && k != idx ==> after[k] == before[k],
    ensures
        spec_count_arenas_owned_by(after, sip)
            + (if before[idx].owner_sip == sip { 1nat } else { 0nat })
            == spec_count_arenas_owned_by(before, sip)
                + (if after[idx].owner_sip == sip { 1nat } else { 0nat }),
    decreases before.len(),
{
    let n = before.len();
    let b_init = before.drop_last();
    let a_init = after.drop_last();
    assert(before.len() > 0 && after.len() > 0);
    if idx == n - 1 {
        assert(before.last() == before[idx]);
        assert(after.last() == after[idx]);
        assert(forall|k: int| 0 <= k < b_init.len() ==> a_init[k] == b_init[k]);
        assert(a_init =~= b_init);
        assert(spec_count_arenas_owned_by(a_init, sip) == spec_count_arenas_owned_by(b_init, sip));
    } else {
        assert(b_init[idx] == before[idx]);
        assert(a_init[idx] == after[idx]);
        assert(after[n - 1] == before[n - 1]);
        assert(after.last() == before.last());
        assert(forall|k: int| 0 <= k < b_init.len() && k != idx ==> a_init[k] == b_init[k]);
        lemma_count_update_one(b_init, a_init, idx, sip);
    }
}

/// Linear arena ownership conservation theorem: transferring arena `idx` from
/// `from_sip` to `to_sip` strictly conserves total arena ownership across SIPs
/// (`count(from_sip) - 1`, `count(to_sip) + 1`, `count(from_sip) + count(to_sip)`
/// invariant when `from_sip != to_sip`, and all other SIP counts unchanged).
pub proof fn lemma_transfer_preserves_arena_count(
    before: Seq<ArenaDescriptor>,
    after: Seq<ArenaDescriptor>,
    idx: int,
    from_sip: u16,
    to_sip: u16,
)
    requires
        before.len() == after.len(),
        0 <= idx < before.len(),
        before[idx].owner_sip == from_sip,
        after[idx].owner_sip == to_sip,
        forall|k: int| 0 <= k < before.len() && k != idx ==> after[k] == before[k],
    ensures
        from_sip != to_sip ==> (
            spec_count_arenas_owned_by(before, from_sip) >= 1
                && spec_count_arenas_owned_by(after, from_sip)
                    == spec_count_arenas_owned_by(before, from_sip) - 1
                && spec_count_arenas_owned_by(after, to_sip)
                    == spec_count_arenas_owned_by(before, to_sip) + 1
                && spec_count_arenas_owned_by(after, from_sip)
                    + spec_count_arenas_owned_by(after, to_sip)
                    == spec_count_arenas_owned_by(before, from_sip)
                        + spec_count_arenas_owned_by(before, to_sip)
        ),
        from_sip == to_sip ==> (
            spec_count_arenas_owned_by(after, from_sip)
                == spec_count_arenas_owned_by(before, from_sip)
        ),
        forall|other_sip: u16|
            other_sip != from_sip && other_sip != to_sip ==> (
                #[trigger] spec_count_arenas_owned_by(after, other_sip)
                    == spec_count_arenas_owned_by(before, other_sip)
            ),
{
    lemma_count_update_one(before, after, idx, from_sip);
    lemma_count_update_one(before, after, idx, to_sip);
    if from_sip != to_sip {
        assert(before[idx].owner_sip == from_sip);
        assert(after[idx].owner_sip != from_sip);
        assert(spec_count_arenas_owned_by(after, from_sip) + 1nat == spec_count_arenas_owned_by(before, from_sip));
        assert(before[idx].owner_sip != to_sip);
        assert(after[idx].owner_sip == to_sip);
        assert(spec_count_arenas_owned_by(after, to_sip) == spec_count_arenas_owned_by(before, to_sip) + 1nat);
    } else {
        assert(before[idx].owner_sip == from_sip);
        assert(after[idx].owner_sip == from_sip);
        assert(spec_count_arenas_owned_by(after, from_sip) == spec_count_arenas_owned_by(before, from_sip));
    }
    assert forall|other_sip: u16|
        other_sip != from_sip && other_sip != to_sip implies
        #[trigger] spec_count_arenas_owned_by(after, other_sip)
            == spec_count_arenas_owned_by(before, other_sip) by {
        lemma_count_update_one(before, after, idx, other_sip);
        assert(before[idx].owner_sip != other_sip);
        assert(after[idx].owner_sip != other_sip);
    };
}

} // verus!

/// Monotonically attenuates `parent_rights` by `mask`, rejecting any unknown
/// bit outside [`CAP_RIGHT_ALL`] with [`CapArenaError::InvalidRightsMask`].
///
/// Proves strict non-escalation: the resulting rights bitmask is a bitwise subset
/// of `parent_rights`, of `mask`, and of `CAP_RIGHT_ALL`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(child) => {
                    spec_valid_rights(parent_rights)
                        && spec_valid_rights(mask)
                        && child == (parent_rights & mask)
                        && (child & !parent_rights) == 0u32
                        && (child & !mask) == 0u32
                        && (child & !CAP_RIGHT_ALL) == 0u32
                },
                Err(CapArenaError::InvalidRightsMask) => {
                    !spec_valid_rights(parent_rights) || !spec_valid_rights(mask)
                },
                Err(_) => false,
            },
            res.is_ok() <==> (spec_valid_rights(parent_rights) && spec_valid_rights(mask)),
    )
)]
pub fn attenuate_rights(parent_rights: u32, mask: u32) -> Result<u32, CapArenaError> {
    if (parent_rights & !CAP_RIGHT_ALL) != 0 || (mask & !CAP_RIGHT_ALL) != 0 {
        return Err(CapArenaError::InvalidRightsMask);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_attenuate_rights_monotone(parent_rights, mask, CAP_RIGHT_ALL);
    }
    Ok(parent_rights & mask)
}

/// Validates an arena table for non-null/non-zero extents, 4 KiB page alignment,
/// overflow-free bounds, strict W^X (`!(W && X)`), and pairwise physical disjointness.
///
/// Proves full biconditional `Ok(()) <==> spec_valid_disjoint_arena_table(arenas@)`
/// and that every physical address belongs to at most one arena (hence at most one SIP).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_valid_disjoint_arena_table(arenas@),
            res.is_ok() ==> (
                forall|addr: int, i: int, j: int|
                    0 <= i < arenas.len()
                        && 0 <= j < arenas.len()
                        && #[trigger] spec_arena_contains(arenas[i], addr)
                        && #[trigger] spec_arena_contains(arenas[j], addr)
                        ==> (i == j && arenas[i].owner_sip == arenas[j].owner_sip)
            ),
            match res {
                Ok(()) => spec_valid_disjoint_arena_table(arenas@),
                Err(CapArenaError::NullOrZeroArena)
                | Err(CapArenaError::UnalignedArena)
                | Err(CapArenaError::ArenaOverflow)
                | Err(CapArenaError::ArenaWxViolation)
                | Err(CapArenaError::ArenaOverlap) => !spec_valid_disjoint_arena_table(arenas@),
                Err(_) => false,
            },
    )
)]
pub fn validate_arena_table_disjoint(arenas: &[ArenaDescriptor]) -> Result<(), CapArenaError> {
    let n = arenas.len();
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == arenas.len(),
            i <= n,
            forall|k: int| #![trigger arenas[k]] 0 <= k < i ==> spec_valid_arena(arenas[k]),
        decreases n - i,
    ))]
    while i < n {
        let a = arenas[i];
        if a.base == 0 || a.len == 0 {
            return Err(CapArenaError::NullOrZeroArena);
        }
        let base_rem = a.base % PAGE_SIZE_4K;
        let len_rem = a.len % PAGE_SIZE_4K;
        if base_rem != 0 || len_rem != 0 {
            return Err(CapArenaError::UnalignedArena);
        }
        if a.base.checked_add(a.len).is_none() {
            return Err(CapArenaError::ArenaOverflow);
        }
        if (a.flags & ARENA_FLAG_WRITE) != 0 && (a.flags & ARENA_FLAG_EXEC) != 0 {
            return Err(CapArenaError::ArenaWxViolation);
        }
        i = i.saturating_add(1);
    }

    let mut left: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == arenas.len(),
            left <= n,
            forall|k: int| #![trigger arenas[k]] 0 <= k < n ==> spec_valid_arena(arenas[k]),
            forall|p: int, q: int| #![trigger arenas[p], arenas[q]]
                0 <= p < left && p < q < n ==> spec_arenas_disjoint(arenas[p], arenas[q]),
        decreases n - left,
    ))]
    while left < n {
        let a = arenas[left];
        let a_end = a.base.saturating_add(a.len);
        let mut right: usize = left.saturating_add(1);

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == arenas.len(),
                0 <= left as int,
                left < n,
                left < right,
                right <= n,
                a == arenas[left as int],
                a_end as int == (a.base as int) + (a.len as int),
                forall|k: int| #![trigger arenas[k]] 0 <= k < n ==> spec_valid_arena(arenas[k]),
                forall|p: int, q: int| #![trigger arenas[p], arenas[q]]
                    0 <= p < left && p < q < n ==> spec_arenas_disjoint(arenas[p], arenas[q]),
                forall|q: int| #![trigger arenas[q]]
                    left < q < right ==> spec_arenas_disjoint(arenas[left as int], arenas[q]),
            decreases n - right,
        ))]
        while right < n {
            let b = arenas[right];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_valid_arena(arenas@[right as int]));
            }
            let b_end = b.base.saturating_add(b.len);
            if !(a_end <= b.base || b_end <= a.base) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!spec_arenas_disjoint(arenas@[left as int], arenas@[right as int]));
                    if spec_valid_disjoint_arena_table(arenas@) {
                        lemma_disjoint_table_at(arenas@, left as int, right as int);
                    }
                    assert(!spec_valid_disjoint_arena_table(arenas@));
                }
                return Err(CapArenaError::ArenaOverlap);
            }
            right = right.saturating_add(1);
        }
        left = left.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|addr: int, p: int, q: int|
            0 <= p < arenas.len()
                && 0 <= q < arenas.len()
                && #[trigger] spec_arena_contains(arenas[p], addr)
                && #[trigger] spec_arena_contains(arenas[q], addr)
            implies (p == q && arenas[p].owner_sip == arenas[q].owner_sip) by {
            lemma_valid_arena_table_unique_owner(arenas@, addr, p, q);
        };
    }

    Ok(())
}

/// Linearly transfers ownership of `arenas[idx]` from `from_sip` to `to_sip`.
///
/// Requires a valid disjoint arena table and proves that:
/// - `spec_valid_disjoint_arena_table(arenas@)` is preserved (geometry & W^X unchanged),
/// - all other arena descriptors `k != idx` are untouched,
/// - `arenas[idx].owner_sip == to_sip` on success,
/// - total arena ownership across SIPs is strictly conserved.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_valid_disjoint_arena_table(old(arenas)@),
        ensures
            final(arenas).len() == old(arenas).len(),
            spec_valid_disjoint_arena_table(final(arenas)@),
            res.is_ok() <==> (idx < old(arenas).len() && old(arenas)[idx as int].owner_sip == from_sip),
            match res {
                Ok(()) => {
                    idx < old(arenas).len()
                        && old(arenas)[idx as int].owner_sip == from_sip
                        && final(arenas)[idx as int].owner_sip == to_sip
                        && final(arenas)[idx as int].base == old(arenas)[idx as int].base
                        && final(arenas)[idx as int].len == old(arenas)[idx as int].len
                        && final(arenas)[idx as int].flags == old(arenas)[idx as int].flags
                        && (forall|k: int|
                            0 <= k < final(arenas).len() && k != idx as int
                                ==> final(arenas)[k] == old(arenas)[k])
                        && (from_sip != to_sip ==> (
                            spec_count_arenas_owned_by(final(arenas)@, from_sip)
                                + spec_count_arenas_owned_by(final(arenas)@, to_sip)
                                == spec_count_arenas_owned_by(old(arenas)@, from_sip)
                                    + spec_count_arenas_owned_by(old(arenas)@, to_sip)
                                && spec_count_arenas_owned_by(final(arenas)@, from_sip)
                                    == spec_count_arenas_owned_by(old(arenas)@, from_sip) - 1
                                && spec_count_arenas_owned_by(final(arenas)@, to_sip)
                                    == spec_count_arenas_owned_by(old(arenas)@, to_sip) + 1
                        ))
                        && (from_sip == to_sip ==> (
                            spec_count_arenas_owned_by(final(arenas)@, from_sip)
                                == spec_count_arenas_owned_by(old(arenas)@, from_sip)
                        ))
                        && (forall|other_sip: u16|
                            other_sip != from_sip && other_sip != to_sip ==> (
                                #[trigger] spec_count_arenas_owned_by(final(arenas)@, other_sip)
                                    == spec_count_arenas_owned_by(old(arenas)@, other_sip)
                            ))
                },
                Err(CapArenaError::InvalidArenaIndex) => {
                    idx >= old(arenas).len() && final(arenas)@ == old(arenas)@
                },
                Err(CapArenaError::NotArenaOwner) => {
                    idx < old(arenas).len()
                        && old(arenas)[idx as int].owner_sip != from_sip
                        && final(arenas)@ == old(arenas)@
                },
                Err(_) => false,
            },
    )
)]
pub fn transfer_arena_ownership(
    arenas: &mut [ArenaDescriptor],
    idx: usize,
    from_sip: u16,
    to_sip: u16,
) -> Result<(), CapArenaError> {
    if idx >= arenas.len() {
        return Err(CapArenaError::InvalidArenaIndex);
    }
    let cur = arenas[idx];
    if cur.owner_sip != from_sip {
        return Err(CapArenaError::NotArenaOwner);
    }
    arenas[idx] = ArenaDescriptor {
        base: cur.base,
        len: cur.len,
        owner_sip: to_sip,
        flags: cur.flags,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_valid_disjoint_arena_table(arenas@)) by {
            assert forall|k: int| 0 <= k < arenas.len() implies #[trigger] spec_valid_arena(arenas[k]) by {
                assert(spec_valid_arena(old(arenas)[k]));
                if k == idx as int {
                    assert(arenas[k].base == old(arenas)[idx as int].base);
                    assert(arenas[k].len == old(arenas)[idx as int].len);
                    assert(arenas[k].flags == old(arenas)[idx as int].flags);
                    assert(spec_valid_arena(arenas[k]));
                } else {
                    assert(arenas[k] == old(arenas)[k]);
                    assert(spec_valid_arena(arenas[k]));
                }
            };
            assert forall|p: int, q: int| #![trigger arenas[p], arenas[q]]
                0 <= p < q < arenas.len() implies spec_arenas_disjoint(arenas[p], arenas[q]) by {
                assert(spec_arenas_disjoint(old(arenas)[p], old(arenas)[q]));
                if p == idx as int {
                    assert(arenas[p].base == old(arenas)[p].base);
                    assert(arenas[p].len == old(arenas)[p].len);
                    assert(arenas[q] == old(arenas)[q]);
                } else if q == idx as int {
                    assert(arenas[p] == old(arenas)[p]);
                    assert(arenas[q].base == old(arenas)[q].base);
                    assert(arenas[q].len == old(arenas)[q].len);
                } else {
                    assert(arenas[p] == old(arenas)[p]);
                    assert(arenas[q] == old(arenas)[q]);
                }
            };
        };
        lemma_transfer_preserves_arena_count(old(arenas)@, arenas@, idx as int, from_sip, to_sip);
    }
    Ok(())
}

/// Validates a generational [`CapHandle`] against `table` for `caller_sip` and
/// `required_rights`, rejecting unknown rights bits, out-of-bounds slots,
/// inactive entries, stale generations (zero ABA / use-after-free), owner
/// mismatches, and insufficient rights on either the entry or the handle.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cap_lookup_valid(table@, handle, caller_sip, required_rights),
            match res {
                Ok(entry) => {
                    spec_cap_lookup_valid(table@, handle, caller_sip, required_rights)
                        && entry == table[handle.slot as int]
                },
                Err(CapArenaError::InvalidRightsMask) => !spec_valid_rights(required_rights),
                Err(CapArenaError::InvalidCapSlot) => {
                    spec_valid_rights(required_rights)
                        && (handle.slot as int) >= table.len()
                },
                Err(CapArenaError::InactiveCap) => {
                    spec_valid_rights(required_rights)
                        && (handle.slot as int) < table.len()
                        && !table[handle.slot as int].active
                },
                Err(CapArenaError::GenerationMismatch) => {
                    spec_valid_rights(required_rights)
                        && (handle.slot as int) < table.len()
                        && table[handle.slot as int].active
                        && table[handle.slot as int].gen != handle.gen
                },
                Err(CapArenaError::NotArenaOwner) => {
                    spec_valid_rights(required_rights)
                        && (handle.slot as int) < table.len()
                        && table[handle.slot as int].active
                        && table[handle.slot as int].gen == handle.gen
                        && table[handle.slot as int].owner_sip != caller_sip
                },
                Err(CapArenaError::InsufficientRights) => {
                    spec_valid_rights(required_rights)
                        && (handle.slot as int) < table.len()
                        && table[handle.slot as int].active
                        && table[handle.slot as int].gen == handle.gen
                        && table[handle.slot as int].owner_sip == caller_sip
                        && ((table[handle.slot as int].rights & required_rights) != required_rights
                            || (handle.rights & required_rights) != required_rights)
                },
                Err(_) => false,
            },
    )
)]
pub fn lookup_cap_handle(
    table: &[CapEntry],
    handle: CapHandle,
    caller_sip: u16,
    required_rights: u32,
) -> Result<CapEntry, CapArenaError> {
    if (required_rights & !CAP_RIGHT_ALL) != 0 {
        return Err(CapArenaError::InvalidRightsMask);
    }
    let slot = handle.slot as usize;
    if slot >= table.len() {
        return Err(CapArenaError::InvalidCapSlot);
    }
    let entry = table[slot];
    if !entry.active {
        return Err(CapArenaError::InactiveCap);
    }
    if entry.gen != handle.gen {
        return Err(CapArenaError::GenerationMismatch);
    }
    if entry.owner_sip != caller_sip {
        return Err(CapArenaError::NotArenaOwner);
    }
    if (entry.rights & required_rights) != required_rights
        || (handle.rights & required_rights) != required_rights
    {
        return Err(CapArenaError::InsufficientRights);
    }
    Ok(entry)
}

/// Delegates an attenuated copy of `src_handle` from `from_sip` into inactive slot
/// `dst_slot` for `to_sip`, advancing `table[dst_slot].gen` strictly by `+ 1` so
/// no previously issued handle for `dst_slot` can ever validate again.
///
/// Proves:
/// - `src_handle` is valid for `from_sip` with [`CAP_RIGHT_DELEGATE`],
/// - `dst_slot` was inactive and distinct from `src_handle.slot`,
/// - `new_handle.rights` is a bitwise subset of both the parent entry's rights,
///   the parent handle's rights, `rights_mask`, and [`CAP_RIGHT_ALL`],
/// - `table[dst_slot].gen` strictly increased (`old_gen + 1`),
/// - every other slot `k != dst_slot` is completely unchanged,
/// - on any error, `table` is unmodified.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(table).len() == old(table).len(),
            match res {
                Ok(new_handle) => {
                    spec_cap_lookup_valid(old(table)@, src_handle, from_sip, CAP_RIGHT_DELEGATE)
                        && dst_slot < old(table).len()
                        && dst_slot <= u16::MAX as usize
                        && !old(table)[dst_slot as int].active
                        && old(table)[dst_slot as int].gen < u32::MAX
                        && dst_slot as int != src_handle.slot as int
                        && new_handle.slot as usize == dst_slot
                        && new_handle.gen == old(table)[dst_slot as int].gen + 1
                        && new_handle.gen > old(table)[dst_slot as int].gen
                        && final(table)[dst_slot as int].active
                        && final(table)[dst_slot as int].gen == new_handle.gen
                        && final(table)[dst_slot as int].owner_sip == to_sip
                        && final(table)[dst_slot as int].arena_id == old(table)[src_handle.slot as int].arena_id
                        && final(table)[dst_slot as int].rights == new_handle.rights
                        && (new_handle.rights & !old(table)[src_handle.slot as int].rights) == 0u32
                        && (new_handle.rights & !src_handle.rights) == 0u32
                        && (new_handle.rights & !rights_mask) == 0u32
                        && (new_handle.rights & !CAP_RIGHT_ALL) == 0u32
                        && (forall|k: int|
                            0 <= k < final(table).len() && k != dst_slot as int
                                ==> final(table)[k] == old(table)[k])
                        && (forall|stale: CapHandle, sip: u16, req: u32|
                            stale.slot == new_handle.slot
                                && stale.gen <= old(table)[dst_slot as int].gen
                                ==> !#[trigger] spec_cap_lookup_valid(final(table)@, stale, sip, req))
                },
                Err(_) => final(table)@ == old(table)@,
            },
    )
)]
pub fn delegate_cap_handle(
    table: &mut [CapEntry],
    src_handle: CapHandle,
    from_sip: u16,
    dst_slot: usize,
    to_sip: u16,
    rights_mask: u32,
) -> Result<CapHandle, CapArenaError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cap_right_constants_exact();
    }
    let src_entry = match lookup_cap_handle(table, src_handle, from_sip, CAP_RIGHT_DELEGATE) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_cap_lookup_valid(old(table)@, src_handle, from_sip, CAP_RIGHT_DELEGATE));
        assert(src_entry == old(table)[src_handle.slot as int]);
    }
    if dst_slot >= table.len() || dst_slot > (u16::MAX as usize) {
        return Err(CapArenaError::InvalidCapSlot);
    }
    let dst_old = table[dst_slot];
    if dst_old.active {
        return Err(CapArenaError::InvalidCapSlot);
    }
    if dst_old.gen == u32::MAX {
        return Err(CapArenaError::GenerationMismatch);
    }
    let effective_parent_rights = src_entry.rights & src_handle.rights;
    let child_rights = match attenuate_rights(effective_parent_rights, rights_mask) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let new_gen = dst_old.gen.saturating_add(1);
    let new_handle = CapHandle {
        slot: if dst_slot <= u16::MAX as usize { dst_slot as u16 } else { return Err(CapArenaError::InvalidCapSlot); },
        gen: new_gen,
        rights: child_rights,
    };
    table[dst_slot] = CapEntry {
        active: true,
        gen: new_gen,
        owner_sip: to_sip,
        arena_id: src_entry.arena_id,
        rights: child_rights,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_delegate_rights_subset(
            src_entry.rights,
            src_handle.rights,
            rights_mask,
            CAP_RIGHT_ALL,
        );
        assert(dst_old == old(table)[dst_slot as int]);
        assert(dst_slot <= u16::MAX as usize);
        assert(new_handle.slot as usize == dst_slot);
        assert(new_handle.gen == old(table)[dst_slot as int].gen + 1);
        assert(new_handle.gen > old(table)[dst_slot as int].gen);
        assert(dst_slot as int != src_handle.slot as int);
        assert(table@[dst_slot as int].active);
        assert(table@[dst_slot as int].gen == new_handle.gen);
        assert(table@[dst_slot as int].owner_sip == to_sip);
        assert(table@[dst_slot as int].arena_id == old(table)[src_handle.slot as int].arena_id);
        assert(table@[dst_slot as int].rights == new_handle.rights);
        assert(forall|k: int|
            0 <= k < table.len() && k != dst_slot as int
                ==> table@[k] == old(table)[k]);
        assert forall|stale: CapHandle, sip: u16, req: u32|
            stale.slot == new_handle.slot
                && stale.gen <= old(table)[dst_slot as int].gen
            implies !#[trigger] spec_cap_lookup_valid(table@, stale, sip, req) by {
            assert((stale.slot as int) == (dst_slot as int));
            assert(table@[stale.slot as int].gen == new_gen);
            assert(stale.gen != table@[stale.slot as int].gen);
        };
    }
    Ok(new_handle)
}

/// Exact structural equality check for [`SchemeKind`] with a biconditional Verus spec.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (a == b),
    )
)]
pub fn scheme_kind_eq(a: SchemeKind, b: SchemeKind) -> bool {
    match a {
        SchemeKind::Tty => matches!(b, SchemeKind::Tty),
        SchemeKind::Sys => matches!(b, SchemeKind::Sys),
        SchemeKind::Net => matches!(b, SchemeKind::Net),
        SchemeKind::Kv => matches!(b, SchemeKind::Kv),
        SchemeKind::Proc => matches!(b, SchemeKind::Proc),
        SchemeKind::Blk => matches!(b, SchemeKind::Blk),
        SchemeKind::Fs => matches!(b, SchemeKind::Fs),
        SchemeKind::Exec => matches!(b, SchemeKind::Exec),
        SchemeKind::Mesh => matches!(b, SchemeKind::Mesh),
    }
}

/// Validates that no two active entries in `bindings` claim the same [`SchemeKind`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_scheme_registry_unique(bindings@),
            match res {
                Ok(()) => spec_scheme_registry_unique(bindings@),
                Err(CapArenaError::DuplicateSchemeBinding) => !spec_scheme_registry_unique(bindings@),
                Err(_) => false,
            },
    )
)]
pub fn validate_scheme_registry(bindings: &[SchemeBinding]) -> Result<(), CapArenaError> {
    let n = bindings.len();
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == bindings.len(),
            i <= n,
            forall|p: int, q: int| #![trigger bindings[p], bindings[q]]
                0 <= p < i && p < q < n && bindings[p].active && bindings[q].active
                    ==> bindings[p].scheme != bindings[q].scheme,
        decreases n - i,
    ))]
    while i < n {
        let a = bindings[i];
        if a.active {
            let mut j: usize = i.saturating_add(1);

            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == bindings.len(),
                    0 <= i as int,
                    i < n,
                    i < j,
                    j <= n,
                    a == bindings[i as int],
                    a.active,
                    forall|p: int, q: int| #![trigger bindings[p], bindings[q]]
                        0 <= p < i && p < q < n && bindings[p].active && bindings[q].active
                            ==> bindings[p].scheme != bindings[q].scheme,
                    forall|q: int| #![trigger bindings[q]]
                        i < q < j && bindings[q].active ==> bindings[i as int].scheme != bindings[q].scheme,
                decreases n - j,
            ))]
            while j < n {
                let b = bindings[j];
                if b.active {
                    if scheme_kind_eq(a.scheme, b.scheme) {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if spec_scheme_registry_unique(bindings@) {
                                lemma_scheme_registry_unique_at(bindings@, i as int, j as int);
                            }
                            assert(!spec_scheme_registry_unique(bindings@));
                        }
                        return Err(CapArenaError::DuplicateSchemeBinding);
                    }
                }
                j = j.saturating_add(1);
            }
        }
        i = i.saturating_add(1);
    }

    Ok(())
}

/// Looks up the active provider binding for `scheme` in `bindings`.
///
/// Proves that:
/// - `Ok(b)` implies `b` is active, `b.scheme == scheme`, and `b` is present in `bindings`,
/// - `Err(SchemeNotBound)` implies no active binding in `bindings` matches `scheme`,
/// - whenever `spec_scheme_registry_unique(bindings@)` holds, any active matching
///   binding in `bindings` equals the returned `b` (uniqueness).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                exists|i: int|
                    0 <= i < bindings.len()
                        && (#[trigger] bindings[i]).active
                        && bindings[i].scheme == scheme
            ),
            match res {
                Ok(b) => {
                    b.active
                        && b.scheme == scheme
                        && (exists|i: int| 0 <= i < bindings.len() && #[trigger] bindings[i] == b)
                        && (spec_scheme_registry_unique(bindings@) ==> (
                            forall|j: int|
                                0 <= j < bindings.len()
                                    && (#[trigger] bindings[j]).active
                                    && bindings[j].scheme == scheme
                                    ==> bindings[j] == b
                        ))
                },
                Err(CapArenaError::SchemeNotBound) => {
                    forall|i: int|
                        0 <= i < bindings.len()
                            ==> !((#[trigger] bindings[i]).active && bindings[i].scheme == scheme)
                },
                Err(_) => false,
            },
    )
)]
pub fn lookup_scheme_provider(
    bindings: &[SchemeBinding],
    scheme: SchemeKind,
) -> Result<SchemeBinding, CapArenaError> {
    let n = bindings.len();
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == bindings.len(),
            i <= n,
            forall|k: int|
                0 <= k < i ==> !((#[trigger] bindings[k]).active && bindings[k].scheme == scheme),
        decreases n - i,
    ))]
    while i < n {
        let entry = bindings[i];
        if entry.active {
            if scheme_kind_eq(entry.scheme, scheme) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bindings[i as int] == entry);
                    assert(exists|k: int| 0 <= k < bindings.len() && bindings[k] == entry);
                    if spec_scheme_registry_unique(bindings@) {
                        assert forall|j: int|
                            0 <= j < bindings.len()
                                && (#[trigger] bindings[j]).active
                                && bindings[j].scheme == scheme
                            implies bindings[j] == entry by {
                            if j < i as int {
                                assert(!(bindings[j].active && bindings[j].scheme == scheme));
                            } else if (i as int) < j {
                                assert(bindings[i as int].scheme != bindings[j].scheme);
                            }
                        };
                    }
                }
                return Ok(entry);
            }
        }
        let next_i = i.saturating_add(1);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(!(bindings@[i as int].active && bindings@[i as int].scheme == scheme));
            assert(next_i as int == (i as int) + 1);
            assert forall|k: int|
                0 <= k < next_i implies !((#[trigger] bindings[k]).active && bindings[k].scheme == scheme) by {
                if k < i as int {
                    assert(!(bindings[k].active && bindings[k].scheme == scheme));
                } else {
                    assert(k == i as int);
                }
            };
        }
        i = next_i;
    }

    Err(CapArenaError::SchemeNotBound)
}
