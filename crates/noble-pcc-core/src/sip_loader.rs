//! Verus-verified `#![no_std]` Dynamic SIP Admission, Hot-Swap Contract
//! Subsumption, and Linear Live-Migration State Machine (`OS-3` Part A).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cap_arena::{
    spec_arenas_disjoint, spec_valid_arena, spec_valid_disjoint_arena_table, spec_valid_rights,
};
use crate::cap_arena::{
    ArenaDescriptor, ARENA_FLAG_EXEC, ARENA_FLAG_READ, ARENA_FLAG_WRITE, CAP_RIGHT_ALL,
    PAGE_SIZE_4K,
};

/// Maximum SIP code image size: exactly one hardware `R|X` 4 KiB page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_MAX_CODE_BYTES: u64 = 4096;

/// Maximum number of 4 KiB pages in a SIP's private `R|W` world arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_MAX_WORLD_PAGES: u32 = 64;

/// Owner SIP id assigned to freshly admitted arenas: the loader/kernel itself.
/// Ownership is subsequently moved to the new SIP via linear
/// [`crate::cap_arena::transfer_arena_ownership`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_LOADER_OWNER: u16 = 0;

/// Arena flags for a SIP's code page: strictly `R|X`, never `W`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_CODE_FLAGS: u32 = ARENA_FLAG_READ | ARENA_FLAG_EXEC;

/// Arena flags for a SIP's world arena: strictly `R|W`, never `X`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_WORLD_FLAGS: u32 = ARENA_FLAG_READ | ARENA_FLAG_WRITE;

/// Exported, content-addressed resource contract of a loadable SIP image.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SipContract {
    pub code_len: u64,
    pub world_arena_pages: u32,
    pub max_stack_bytes: u32,
    pub required_caps: u32,
    pub step_budget: u64,
}

/// Linear live-migration state of a SIP instance.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SipRunState {
    Running,
    Frozen,
    Transferred,
    ActiveOnPeer,
}

/// Fail-closed error codes returned by SIP admission, hot-swap subsumption,
/// and migration transition validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SipLoaderError {
    InvalidCodeLen,
    InvalidWorldArena,
    InvalidCaps,
    CodePageUnalignedOrNull,
    WorldArenaUnalignedOrNull,
    CodeWorldOverlap,
    ArenaConflict,
    SubsumptionCapEscalation,
    SubsumptionStackExceeded,
    SubsumptionBudgetExceeded,
    SubsumptionArenaExceeded,
    InvalidMigrationTransition,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Code image fits strictly inside one non-empty 4 KiB `R|X` page.
pub open spec fn spec_sip_code_len_ok(c: SipContract) -> bool {
    0u64 < c.code_len && c.code_len <= SIP_MAX_CODE_BYTES
}

/// World arena is non-empty and at most [`SIP_MAX_WORLD_PAGES`] pages.
pub open spec fn spec_sip_world_pages_ok(c: SipContract) -> bool {
    0u32 < c.world_arena_pages && c.world_arena_pages <= SIP_MAX_WORLD_PAGES
}

/// Complete standalone contract well-formedness predicate.
pub open spec fn spec_sip_contract_wellformed(c: SipContract) -> bool {
    spec_sip_code_len_ok(c) && spec_sip_world_pages_ok(c) && spec_valid_rights(c.required_caps)
}

/// Exact byte length of a world arena with `pages` 4 KiB pages.
pub open spec fn spec_sip_world_len(pages: u32) -> int {
    (pages as int) * (PAGE_SIZE_4K as int)
}

/// Base is non-null, 4 KiB aligned, and `[base, base + len)` does not wrap `u64`.
pub open spec fn spec_page_base_ok(base: u64, len: int) -> bool {
    base > 0u64
        && (base as int) % (PAGE_SIZE_4K as int) == 0
        && (base as int) + len <= u64::MAX as int
}

/// Exact code (`R|X`) arena produced by admission.
pub open spec fn spec_sip_rx_arena(code_rx_base: u64) -> ArenaDescriptor {
    ArenaDescriptor {
        base: code_rx_base,
        len: PAGE_SIZE_4K,
        owner_sip: SIP_LOADER_OWNER,
        flags: SIP_CODE_FLAGS,
    }
}

/// Exact world (`R|W`) arena produced by admission.
pub open spec fn spec_sip_rw_arena(world_rw_base: u64, pages: u32) -> ArenaDescriptor {
    ArenaDescriptor {
        base: world_rw_base,
        len: spec_sip_world_len(pages) as u64,
        owner_sip: SIP_LOADER_OWNER,
        flags: SIP_WORLD_FLAGS,
    }
}

/// Complete SIP admission predicate: well-formed contract, non-null aligned
/// non-wrapping bases, mutually disjoint code/world arenas, and both arenas
/// disjoint from every existing arena.
pub open spec fn spec_sip_admission_ok(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: Seq<ArenaDescriptor>,
) -> bool {
    spec_sip_contract_wellformed(c)
        && spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
        && spec_page_base_ok(world_rw_base, spec_sip_world_len(c.world_arena_pages))
        && spec_arenas_disjoint(
            spec_sip_rx_arena(code_rx_base),
            spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
        )
        && (forall|i: int| #![trigger existing[i]]
            0 <= i < existing.len() ==> (
                spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[i])
                    && spec_arenas_disjoint(
                        spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
                        existing[i],
                    )
            ))
}

/// Hot-swap contract subsumption `new_c ⊑ old_c`: both contracts are well
/// formed, and `new_c` requires no capability bit, stack byte, step, or world
/// page beyond what `old_c` was granted.
pub open spec fn spec_sip_subsumes(new_c: SipContract, old_c: SipContract) -> bool {
    spec_sip_contract_wellformed(new_c)
        && spec_sip_contract_wellformed(old_c)
        && (new_c.required_caps & !old_c.required_caps) == 0u32
        && new_c.max_stack_bytes <= old_c.max_stack_bytes
        && new_c.step_budget <= old_c.step_budget
        && new_c.world_arena_pages <= old_c.world_arena_pages
}

/// Exactly the permitted linear migration steps:
/// `Running -> Frozen`, `Frozen -> Transferred`, `Transferred -> ActiveOnPeer`,
/// and the pre-transfer abort `Frozen -> Running`.
pub open spec fn spec_migration_step_allowed(cur: SipRunState, target: SipRunState) -> bool {
    (cur == SipRunState::Running && target == SipRunState::Frozen)
        || (cur == SipRunState::Frozen && target == SipRunState::Transferred)
        || (cur == SipRunState::Transferred && target == SipRunState::ActiveOnPeer)
        || (cur == SipRunState::Frozen && target == SipRunState::Running)
}

/// True iff the SIP's linear world has already left this node.
pub open spec fn spec_post_transfer(s: SipRunState) -> bool {
    s == SipRunState::Transferred || s == SipRunState::ActiveOnPeer
}

/// True iff every consecutive pair in `trace` is a permitted migration step.
pub open spec fn spec_valid_migration_trace(trace: Seq<SipRunState>) -> bool {
    forall|i: int| #![trigger trace[i]]
        0 <= i < trace.len() - 1 ==> spec_migration_step_allowed(trace[i], trace[i + 1])
}

/// Exact bit-level identities for arena flags and SIP W^X flag masks.
pub proof fn lemma_sip_arena_flags_exact()
    ensures
        ARENA_FLAG_READ == 1u32,
        ARENA_FLAG_WRITE == 2u32,
        ARENA_FLAG_EXEC == 4u32,
        SIP_CODE_FLAGS == 5u32,
        SIP_WORLD_FLAGS == 3u32,
        (SIP_CODE_FLAGS & ARENA_FLAG_WRITE) == 0u32,
        (SIP_CODE_FLAGS & ARENA_FLAG_EXEC) != 0u32,
        (SIP_CODE_FLAGS & ARENA_FLAG_READ) != 0u32,
        (SIP_WORLD_FLAGS & ARENA_FLAG_EXEC) == 0u32,
        (SIP_WORLD_FLAGS & ARENA_FLAG_WRITE) != 0u32,
        (SIP_WORLD_FLAGS & ARENA_FLAG_READ) != 0u32,
{
    assert((1u32 << 0u32) == 1u32) by (bit_vector);
    assert((1u32 << 1u32) == 2u32) by (bit_vector);
    assert((1u32 << 2u32) == 4u32) by (bit_vector);
    assert((1u32 | 4u32) == 5u32) by (bit_vector);
    assert((1u32 | 2u32) == 3u32) by (bit_vector);
    assert((5u32 & 2u32) == 0u32) by (bit_vector);
    assert((5u32 & 4u32) != 0u32) by (bit_vector);
    assert((5u32 & 1u32) != 0u32) by (bit_vector);
    assert((3u32 & 4u32) == 0u32) by (bit_vector);
    assert((3u32 & 2u32) != 0u32) by (bit_vector);
    assert((3u32 & 1u32) != 0u32) by (bit_vector);
}

/// Admitted code/world arenas extend any valid disjoint arena table into a
/// valid disjoint arena table (`existing ++ [rx, rw]`).
pub proof fn lemma_admitted_arenas_extend_valid_table(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: Seq<ArenaDescriptor>,
)
    requires
        spec_sip_admission_ok(c, code_rx_base, world_rw_base, existing),
        spec_valid_disjoint_arena_table(existing),
    ensures
        spec_valid_arena(spec_sip_rx_arena(code_rx_base)),
        spec_valid_arena(spec_sip_rw_arena(world_rw_base, c.world_arena_pages)),
        spec_valid_disjoint_arena_table(
            existing.push(spec_sip_rx_arena(code_rx_base)).push(
                spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
            ),
        ),
{
    lemma_sip_arena_flags_exact();
    let rx = spec_sip_rx_arena(code_rx_base);
    let rw = spec_sip_rw_arena(world_rw_base, c.world_arena_pages);
    assert(spec_sip_world_len(c.world_arena_pages) % 4096 == 0);
    assert(spec_valid_arena(rx));
    assert(spec_valid_arena(rw));
    let ext1 = existing.push(rx);
    let ext = ext1.push(rw);
    let n: int = existing.len() as int;
    assert(ext1.len() == n + 1);
    assert(ext.len() == n + 2);
    assert(ext1[n] == rx);
    assert(ext[n] == ext1[n]);
    assert(ext[n] == rx);
    assert(ext[n + 1] == rw);
    assert forall|i: int| 0 <= i < n implies #[trigger] ext[i] == existing[i] by {
        assert(ext1[i] == existing[i]);
        assert(ext[i] == ext1[i]);
    };
    assert forall|i: int| #![trigger ext[i]] 0 <= i < ext.len() implies spec_valid_arena(ext[i]) by {
        if i < n {
            assert(ext[i] == existing[i]);
            assert(spec_valid_arena(existing[i]));
        } else if i == n {
            assert(ext[i] == rx);
        } else {
            assert(i == n + 1);
            assert(ext[i] == rw);
        }
    };
    assert forall|i: int, j: int| #![trigger ext[i], ext[j]]
        0 <= i < j < ext.len() implies spec_arenas_disjoint(ext[i], ext[j]) by {
        if j < n {
            assert(ext[i] == existing[i]);
            assert(ext[j] == existing[j]);
            assert(spec_arenas_disjoint(existing[i], existing[j]));
        } else if i < n {
            assert(ext[i] == existing[i]);
            if j == n {
                assert(ext[j] == rx);
                assert(spec_arenas_disjoint(rx, existing[i]));
            } else {
                assert(j == n + 1);
                assert(ext[j] == rw);
                assert(spec_arenas_disjoint(rw, existing[i]));
            }
        } else {
            assert(i == n);
            assert(j == n + 1);
            assert(ext[i] == rx);
            assert(ext[j] == rw);
            assert(spec_arenas_disjoint(rx, rw));
        }
    };
}

/// Hot-swap subsumption is reflexive on well-formed contracts.
pub proof fn lemma_hotswap_subsumption_reflexive(c: SipContract)
    requires
        spec_sip_contract_wellformed(c),
    ensures
        spec_sip_subsumes(c, c),
{
    let x = c.required_caps;
    assert((x & !x) == 0u32) by (bit_vector);
}

/// Hot-swap subsumption is transitive: `c3 ⊑ c2 && c2 ⊑ c1 ==> c3 ⊑ c1`.
pub proof fn lemma_hotswap_subsumption_transitive(c1: SipContract, c2: SipContract, c3: SipContract)
    requires
        spec_sip_subsumes(c3, c2),
        spec_sip_subsumes(c2, c1),
    ensures
        spec_sip_subsumes(c3, c1),
{
    let a = c3.required_caps;
    let b = c2.required_caps;
    let d = c1.required_caps;
    assert(((a & !b) == 0u32 && (b & !d) == 0u32) ==> (a & !d) == 0u32) by (bit_vector);
}

/// Freeze cannot be skipped: the only step out of `Running` is `Frozen`.
pub proof fn lemma_no_skip_freeze(target: SipRunState)
    requires
        spec_migration_step_allowed(SipRunState::Running, target),
    ensures
        target == SipRunState::Frozen,
        !spec_migration_step_allowed(SipRunState::Running, SipRunState::ActiveOnPeer),
        !spec_migration_step_allowed(SipRunState::Running, SipRunState::Transferred),
{
}

/// One-step closure: every permitted step out of a post-transfer state stays
/// post-transfer and never re-enters local `Running`.
pub proof fn lemma_post_transfer_step_closed(cur: SipRunState, target: SipRunState)
    requires
        spec_post_transfer(cur),
        spec_migration_step_allowed(cur, target),
    ensures
        spec_post_transfer(target),
        target != SipRunState::Running,
        target != SipRunState::Frozen,
{
}

/// Inductive prefix closure for [`lemma_no_split_brain_after_transfer`].
proof fn lemma_post_transfer_trace_prefix(trace: Seq<SipRunState>, k: int)
    requires
        spec_valid_migration_trace(trace),
        0 <= k < trace.len(),
        spec_post_transfer(trace[0]),
    ensures
        spec_post_transfer(trace[k]),
    decreases k,
{
    if k > 0 {
        lemma_post_transfer_trace_prefix(trace, k - 1);
        assert(spec_migration_step_allowed(trace[k - 1], trace[k]));
        lemma_post_transfer_step_closed(trace[k - 1], trace[k]);
    }
}

/// No split-brain theorem: along ANY sequence of permitted migration steps,
/// once a SIP is `Transferred` or `ActiveOnPeer`, local execution (`Running`)
/// and local re-freeze (`Frozen`) are unreachable forever.
pub proof fn lemma_no_split_brain_after_transfer(trace: Seq<SipRunState>)
    requires
        spec_valid_migration_trace(trace),
        trace.len() > 0,
        spec_post_transfer(trace[0]),
    ensures
        forall|k: int| #![trigger trace[k]]
            0 <= k < trace.len() ==> (
                spec_post_transfer(trace[k])
                    && trace[k] != SipRunState::Running
                    && trace[k] != SipRunState::Frozen
            ),
{
    assert forall|k: int| #![trigger trace[k]] 0 <= k < trace.len() implies (
        spec_post_transfer(trace[k])
            && trace[k] != SipRunState::Running
            && trace[k] != SipRunState::Frozen
    ) by {
        lemma_post_transfer_trace_prefix(trace, k);
    };
}

} // verus!

/// Validates dynamic admission of a SIP image described by `contract`, placing
/// its code page at `code_rx_base` (`R|X`) and its world arena at
/// `world_rw_base` (`R|W`) against the already-admitted `existing` arenas.
///
/// Proves the full biconditional `Ok <==> spec_sip_admission_ok(..)` and that
/// the returned `(rx_arena, rw_arena)` are individually valid (non-null, 4 KiB
/// aligned, non-wrapping), strict W^X (`rx` never writable, `rw` never
/// executable), mutually disjoint, disjoint from every existing arena, and
/// extend any valid disjoint arena table into a valid disjoint arena table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sip_admission_ok(*contract, code_rx_base, world_rw_base, existing@),
            match res {
                Ok((rx, rw)) => {
                    spec_sip_admission_ok(*contract, code_rx_base, world_rw_base, existing@)
                        && rx == spec_sip_rx_arena(code_rx_base)
                        && rw == spec_sip_rw_arena(world_rw_base, contract.world_arena_pages)
                        && spec_valid_arena(rx)
                        && spec_valid_arena(rw)
                        && (rx.flags & ARENA_FLAG_WRITE) == 0u32
                        && (rx.flags & ARENA_FLAG_EXEC) != 0u32
                        && (rx.flags & ARENA_FLAG_READ) != 0u32
                        && (rw.flags & ARENA_FLAG_EXEC) == 0u32
                        && (rw.flags & ARENA_FLAG_WRITE) != 0u32
                        && (rw.flags & ARENA_FLAG_READ) != 0u32
                        && (contract.code_len as int) <= (rx.len as int)
                        && (rw.len as int) == spec_sip_world_len(contract.world_arena_pages)
                        && spec_arenas_disjoint(rx, rw)
                        && (forall|i: int| #![trigger existing[i]]
                            0 <= i < existing.len() ==> (
                                spec_arenas_disjoint(rx, existing[i])
                                    && spec_arenas_disjoint(rw, existing[i])
                            ))
                        && (spec_valid_disjoint_arena_table(existing@)
                            ==> spec_valid_disjoint_arena_table(existing@.push(rx).push(rw)))
                },
                Err(SipLoaderError::InvalidCodeLen) => !spec_sip_code_len_ok(*contract),
                Err(SipLoaderError::InvalidWorldArena) => {
                    spec_sip_code_len_ok(*contract) && !spec_sip_world_pages_ok(*contract)
                },
                Err(SipLoaderError::InvalidCaps) => {
                    spec_sip_code_len_ok(*contract)
                        && spec_sip_world_pages_ok(*contract)
                        && !spec_valid_rights(contract.required_caps)
                },
                Err(SipLoaderError::CodePageUnalignedOrNull) => {
                    spec_sip_contract_wellformed(*contract)
                        && !spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                },
                Err(SipLoaderError::WorldArenaUnalignedOrNull) => {
                    spec_sip_contract_wellformed(*contract)
                        && spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                        && !spec_page_base_ok(world_rw_base, spec_sip_world_len(contract.world_arena_pages))
                },
                Err(SipLoaderError::CodeWorldOverlap) => {
                    spec_sip_contract_wellformed(*contract)
                        && spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                        && spec_page_base_ok(world_rw_base, spec_sip_world_len(contract.world_arena_pages))
                        && !spec_arenas_disjoint(
                            spec_sip_rx_arena(code_rx_base),
                            spec_sip_rw_arena(world_rw_base, contract.world_arena_pages),
                        )
                },
                Err(SipLoaderError::ArenaConflict) => {
                    spec_sip_contract_wellformed(*contract)
                        && spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                        && spec_page_base_ok(world_rw_base, spec_sip_world_len(contract.world_arena_pages))
                        && spec_arenas_disjoint(
                            spec_sip_rx_arena(code_rx_base),
                            spec_sip_rw_arena(world_rw_base, contract.world_arena_pages),
                        )
                        && (exists|i: int| #![trigger existing[i]]
                            0 <= i < existing.len() && !(
                                spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[i])
                                    && spec_arenas_disjoint(
                                        spec_sip_rw_arena(world_rw_base, contract.world_arena_pages),
                                        existing[i],
                                    )
                            ))
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_sip_admission(
    contract: &SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: &[ArenaDescriptor],
) -> Result<(ArenaDescriptor, ArenaDescriptor), SipLoaderError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_sip_arena_flags_exact();
    }
    if contract.code_len == 0 || contract.code_len > SIP_MAX_CODE_BYTES {
        return Err(SipLoaderError::InvalidCodeLen);
    }
    if contract.world_arena_pages == 0 || contract.world_arena_pages > SIP_MAX_WORLD_PAGES {
        return Err(SipLoaderError::InvalidWorldArena);
    }
    if (contract.required_caps & !CAP_RIGHT_ALL) != 0 {
        return Err(SipLoaderError::InvalidCaps);
    }

    let code_rem = code_rx_base % PAGE_SIZE_4K;
    if code_rx_base == 0 || code_rem != 0 {
        return Err(SipLoaderError::CodePageUnalignedOrNull);
    }
    let rx_end = match code_rx_base.checked_add(PAGE_SIZE_4K) {
        Some(v) => v,
        None => return Err(SipLoaderError::CodePageUnalignedOrNull),
    };

    let world_len: u64 = match (contract.world_arena_pages as u64).checked_mul(PAGE_SIZE_4K) { Some(v) => v, None => return Err(SipLoaderError::WorldArenaUnalignedOrNull) };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((contract.world_arena_pages as int) * (PAGE_SIZE_4K as int) <= u64::MAX as int);
        assert(world_len as int == spec_sip_world_len(contract.world_arena_pages));
    }
    let world_rem = world_rw_base % PAGE_SIZE_4K;
    if world_rw_base == 0 || world_rem != 0 {
        return Err(SipLoaderError::WorldArenaUnalignedOrNull);
    }
    let rw_end = match world_rw_base.checked_add(world_len) {
        Some(v) => v,
        None => return Err(SipLoaderError::WorldArenaUnalignedOrNull),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rw_end as int == (world_rw_base as int) + (world_len as int));
        assert(rw_end as int == (world_rw_base as int) + spec_sip_world_len(contract.world_arena_pages));
    }

    let rx = ArenaDescriptor {
        base: code_rx_base,
        len: PAGE_SIZE_4K,
        owner_sip: SIP_LOADER_OWNER,
        flags: SIP_CODE_FLAGS,
    };
    let rw = ArenaDescriptor {
        base: world_rw_base,
        len: world_len,
        owner_sip: SIP_LOADER_OWNER,
        flags: SIP_WORLD_FLAGS,
    };

    if !(rx_end <= world_rw_base || rw_end <= code_rx_base) {
        return Err(SipLoaderError::CodeWorldOverlap);
    }

    let n = existing.len();
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == existing.len(),
            i <= n,
            rx == spec_sip_rx_arena(code_rx_base),
            rw == spec_sip_rw_arena(world_rw_base, contract.world_arena_pages),
            rx_end as int == (code_rx_base as int) + (PAGE_SIZE_4K as int),
            rw_end as int == (world_rw_base as int) + spec_sip_world_len(contract.world_arena_pages),
            spec_sip_contract_wellformed(*contract),
            spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int),
            spec_page_base_ok(world_rw_base, spec_sip_world_len(contract.world_arena_pages)),
            spec_arenas_disjoint(rx, rw),
            forall|k: int| #![trigger existing[k]]
                0 <= k < i ==> (
                    spec_arenas_disjoint(rx, existing[k])
                        && spec_arenas_disjoint(rw, existing[k])
                ),
        decreases n - i,
    ))]
    while i < n {
        let e = existing[i];
        let rx_disjoint: bool;
        let rw_disjoint: bool;
        match e.base.checked_add(e.len) {
            Some(e_end) => {
                rx_disjoint = rx_end <= e.base || e_end <= code_rx_base;
                rw_disjoint = rw_end <= e.base || e_end <= world_rw_base;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(e_end as int == (e.base as int) + (e.len as int));
                    assert(rx_disjoint <==> spec_arenas_disjoint(rx, e));
                    assert(rw_disjoint <==> spec_arenas_disjoint(rw, e));
                }
            }
            None => {
                rx_disjoint = rx_end <= e.base;
                rw_disjoint = rw_end <= e.base;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((e.base as int) + (e.len as int) > u64::MAX as int);
                    assert(rx_disjoint <==> spec_arenas_disjoint(rx, e));
                    assert(rw_disjoint <==> spec_arenas_disjoint(rw, e));
                }
            }
        }
        if !(rx_disjoint && rw_disjoint) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(existing[i as int] == e);
                assert(!(spec_arenas_disjoint(rx, existing[i as int])
                    && spec_arenas_disjoint(rw, existing[i as int])));
                if spec_sip_admission_ok(*contract, code_rx_base, world_rw_base, existing@) {
                    assert(spec_arenas_disjoint(rx, existing[i as int])
                        && spec_arenas_disjoint(rw, existing[i as int]));
                }
            }
            return Err(SipLoaderError::ArenaConflict);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_arenas_disjoint(rx, existing[i as int])
                && spec_arenas_disjoint(rw, existing[i as int]));
        }
        i = i.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_sip_arena_flags_exact();
        assert(spec_sip_admission_ok(*contract, code_rx_base, world_rw_base, existing@));
        if spec_valid_disjoint_arena_table(existing@) {
            lemma_admitted_arenas_extend_valid_table(*contract, code_rx_base, world_rw_base, existing@);
        }
        assert(rx.flags == SIP_CODE_FLAGS);
        assert(rw.flags == SIP_WORLD_FLAGS);
        assert((rx.base as int) + (rx.len as int) <= u64::MAX as int);
        assert(spec_valid_arena(rx));
        let pages_int: int = contract.world_arena_pages as int;
        assert(spec_sip_world_len(contract.world_arena_pages) == pages_int * 4096);
        assert((pages_int * 4096) % 4096 == 0);
        assert(spec_sip_world_len(contract.world_arena_pages) % 4096 == 0);
        assert((rw.len as int) == spec_sip_world_len(contract.world_arena_pages));
        assert(spec_valid_arena(rw));
    }

    Ok((rx, rw))
}

/// Validates the shape of a single contract (code length, world pages, caps).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sip_contract_wellformed(*c),
            match res {
                Ok(()) => spec_sip_contract_wellformed(*c),
                Err(SipLoaderError::InvalidCodeLen) => !spec_sip_code_len_ok(*c),
                Err(SipLoaderError::InvalidWorldArena) => {
                    spec_sip_code_len_ok(*c) && !spec_sip_world_pages_ok(*c)
                },
                Err(SipLoaderError::InvalidCaps) => {
                    spec_sip_code_len_ok(*c)
                        && spec_sip_world_pages_ok(*c)
                        && !spec_valid_rights(c.required_caps)
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_sip_contract(c: &SipContract) -> Result<(), SipLoaderError> {
    if c.code_len == 0 || c.code_len > SIP_MAX_CODE_BYTES {
        return Err(SipLoaderError::InvalidCodeLen);
    }
    if c.world_arena_pages == 0 || c.world_arena_pages > SIP_MAX_WORLD_PAGES {
        return Err(SipLoaderError::InvalidWorldArena);
    }
    if (c.required_caps & !CAP_RIGHT_ALL) != 0 {
        return Err(SipLoaderError::InvalidCaps);
    }
    Ok(())
}

/// Enforces zero-trust hot-swap contract subsumption `new_c ⊑ old_c`: both
/// contracts are well formed, `new_c.required_caps` is a bitmask subset of
/// `old_c.required_caps`, and `new_c` needs no more stack, step budget, or
/// world pages than `old_c`.
///
/// Proves the full biconditional `Ok <==> spec_sip_subsumes(*new_c, *old_c)`;
/// subsumption is reflexive and transitive (see
/// [`lemma_hotswap_subsumption_transitive`]), so chained hot-swaps can never
/// escalate beyond the originally admitted contract.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sip_subsumes(*new_c, *old_c),
            match res {
                Ok(()) => spec_sip_subsumes(*new_c, *old_c),
                Err(SipLoaderError::InvalidCodeLen)
                | Err(SipLoaderError::InvalidWorldArena)
                | Err(SipLoaderError::InvalidCaps) => {
                    !spec_sip_contract_wellformed(*new_c) || !spec_sip_contract_wellformed(*old_c)
                },
                Err(SipLoaderError::SubsumptionCapEscalation) => {
                    spec_sip_contract_wellformed(*new_c)
                        && spec_sip_contract_wellformed(*old_c)
                        && (new_c.required_caps & !old_c.required_caps) != 0u32
                },
                Err(SipLoaderError::SubsumptionStackExceeded) => {
                    spec_sip_contract_wellformed(*new_c)
                        && spec_sip_contract_wellformed(*old_c)
                        && new_c.max_stack_bytes > old_c.max_stack_bytes
                },
                Err(SipLoaderError::SubsumptionBudgetExceeded) => {
                    spec_sip_contract_wellformed(*new_c)
                        && spec_sip_contract_wellformed(*old_c)
                        && new_c.step_budget > old_c.step_budget
                },
                Err(SipLoaderError::SubsumptionArenaExceeded) => {
                    spec_sip_contract_wellformed(*new_c)
                        && spec_sip_contract_wellformed(*old_c)
                        && new_c.world_arena_pages > old_c.world_arena_pages
                },
                Err(_) => false,
            },
    )
)]
pub fn check_hotswap_subsumption(
    old_c: &SipContract,
    new_c: &SipContract,
) -> Result<(), SipLoaderError> {
    validate_sip_contract(new_c)?;
    validate_sip_contract(old_c)?;
    if (new_c.required_caps & !old_c.required_caps) != 0 {
        return Err(SipLoaderError::SubsumptionCapEscalation);
    }
    if new_c.max_stack_bytes > old_c.max_stack_bytes {
        return Err(SipLoaderError::SubsumptionStackExceeded);
    }
    if new_c.step_budget > old_c.step_budget {
        return Err(SipLoaderError::SubsumptionBudgetExceeded);
    }
    if new_c.world_arena_pages > old_c.world_arena_pages {
        return Err(SipLoaderError::SubsumptionArenaExceeded);
    }
    Ok(())
}

/// Advances the linear live-migration state machine from `cur` to `target`.
///
/// Permits ONLY `Running -> Frozen`, `Frozen -> Transferred`,
/// `Transferred -> ActiveOnPeer`, and the pre-transfer abort
/// `Frozen -> Running`; rejects skipping the freeze (`Running -> ActiveOnPeer`)
/// and split-brain resume after transfer (`Transferred -> Running`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_migration_step_allowed(cur, target),
            match res {
                Ok(next) => {
                    next == target
                        && spec_migration_step_allowed(cur, next)
                        && (spec_post_transfer(cur) ==> (
                            spec_post_transfer(next) && next != SipRunState::Running
                        ))
                },
                Err(SipLoaderError::InvalidMigrationTransition) => {
                    !spec_migration_step_allowed(cur, target)
                },
                Err(_) => false,
            },
    )
)]
pub fn transition_migration_state(
    cur: SipRunState,
    target: SipRunState,
) -> Result<SipRunState, SipLoaderError> {
    let allowed = match cur {
        SipRunState::Running => matches!(target, SipRunState::Frozen),
        SipRunState::Frozen => matches!(target, SipRunState::Transferred | SipRunState::Running),
        SipRunState::Transferred => matches!(target, SipRunState::ActiveOnPeer),
        SipRunState::ActiveOnPeer => false,
    };
    if !allowed {
        return Err(SipLoaderError::InvalidMigrationTransition);
    }
    Ok(target)
}
