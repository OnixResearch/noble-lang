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
    spec_wx_safe_rights, ARENA_FLAG_ALL,
};
use crate::cap_arena::{
    ArenaDescriptor, ARENA_FLAG_EXEC, ARENA_FLAG_READ, ARENA_FLAG_WRITE,
    CAP_RIGHT_ALL, CAP_RIGHT_EXEC, CAP_RIGHT_WRITE, PAGE_SIZE_4K,
};

/// Maximum SIP code image size: exactly one hardware `R|X` 4 KiB page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_MAX_CODE_BYTES: u64 = 4096;

/// Maximum number of 4 KiB pages in a SIP's private `R|W` world arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_MAX_WORLD_PAGES: u32 = 64;

/// Maximum Ring-0 stack bytes permitted for a SIP contract (`64 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SIP_MAX_STACK_BYTES: u32 = 65_536;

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
    InvalidStackBound,
    InvalidStepBudget,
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

/// Stack bound is non-zero and bounded by [`SIP_MAX_STACK_BYTES`].
pub open spec fn spec_sip_stack_bytes_ok(c: SipContract) -> bool {
    0u32 < c.max_stack_bytes && c.max_stack_bytes <= SIP_MAX_STACK_BYTES
}

/// Step budget is non-zero and strictly below the `u64::MAX` placeholder sentinel.
pub open spec fn spec_sip_step_budget_ok(c: SipContract) -> bool {
    0u64 < c.step_budget && c.step_budget < u64::MAX
}

/// Complete standalone contract well-formedness predicate.
pub open spec fn spec_sip_contract_wellformed(c: SipContract) -> bool {
    spec_sip_code_len_ok(c)
        && spec_sip_world_pages_ok(c)
        && spec_valid_rights(c.required_caps)
        && spec_wx_safe_rights(c.required_caps)
        && spec_sip_stack_bytes_ok(c)
        && spec_sip_step_budget_ok(c)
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
        ARENA_FLAG_ALL == 7u32,
        SIP_CODE_FLAGS == 5u32,
        SIP_WORLD_FLAGS == 3u32,
        (SIP_CODE_FLAGS & !ARENA_FLAG_ALL) == 0u32,
        (SIP_WORLD_FLAGS & !ARENA_FLAG_ALL) == 0u32,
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
    assert((1u32 | 2u32 | 4u32) == 7u32) by (bit_vector);
    assert((1u32 | 4u32) == 5u32) by (bit_vector);
    assert((1u32 | 2u32) == 3u32) by (bit_vector);
    assert((5u32 & !7u32) == 0u32) by (bit_vector);
    assert((3u32 & !7u32) == 0u32) by (bit_vector);
    assert((5u32 & 2u32) == 0u32) by (bit_vector);
    assert((5u32 & 4u32) != 0u32) by (bit_vector);
    assert((5u32 & 1u32) != 0u32) by (bit_vector);
    assert((3u32 & 4u32) == 0u32) by (bit_vector);
    assert((3u32 & 2u32) != 0u32) by (bit_vector);
    assert((3u32 & 1u32) != 0u32) by (bit_vector);
}

/// Sequence-push prefix indexing helper with minimal Lean context.
proof fn lemma_seq_push_index_old(s: Seq<ArenaDescriptor>, x: ArenaDescriptor, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s.push(x)[i] == s[i],
{
}

/// Symmetry of `spec_arenas_disjoint` with minimal Lean context.
proof fn lemma_arenas_disjoint_sym(a: ArenaDescriptor, b: ArenaDescriptor)
    requires
        spec_arenas_disjoint(a, b),
    ensures
        spec_arenas_disjoint(b, a),
{
}

/// Instantiates disjointness of admitted `rx`/`rw` arenas against `existing[i]`.
proof fn lemma_sip_admission_disjoint_at(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: Seq<ArenaDescriptor>,
    i: int,
)
    requires
        spec_sip_admission_ok(c, code_rx_base, world_rw_base, existing),
        0 <= i < existing.len(),
    ensures
        spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[i]),
        spec_arenas_disjoint(
            spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
            existing[i],
        ),
{
}

/// Multiple of 4096 has zero remainder mod 4096 (minimal context).
proof fn lemma_mul_4096_mod(p: int)
    ensures
        (p * (PAGE_SIZE_4K as int)) % (PAGE_SIZE_4K as int) == 0,
{
}

/// Assembles `spec_sip_admission_ok` from its 5 validated conjuncts (minimal context).
proof fn lemma_build_sip_admission_ok(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: Seq<ArenaDescriptor>,
)
    requires
        spec_sip_contract_wellformed(c),
        spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int),
        spec_page_base_ok(world_rw_base, spec_sip_world_len(c.world_arena_pages)),
        spec_arenas_disjoint(
            spec_sip_rx_arena(code_rx_base),
            spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
        ),
        forall|i: int| #![trigger existing[i]]
            0 <= i < existing.len() ==> (
                spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[i])
                    && spec_arenas_disjoint(
                        spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
                        existing[i],
                    )
            ),
    ensures
        spec_sip_admission_ok(c, code_rx_base, world_rw_base, existing),
{
}

/// Proves `spec_valid_arena` for both admitted `rx` and `rw` arenas (minimal context).
proof fn lemma_sip_rx_rw_valid(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
)
    requires
        spec_sip_contract_wellformed(c),
        spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int),
        spec_page_base_ok(world_rw_base, spec_sip_world_len(c.world_arena_pages)),
    ensures
        spec_valid_arena(spec_sip_rx_arena(code_rx_base)),
        spec_valid_arena(spec_sip_rw_arena(world_rw_base, c.world_arena_pages)),
{
    lemma_sip_arena_flags_exact();
    lemma_mul_4096_mod(c.world_arena_pages as int);
    assert(1 <= c.world_arena_pages as int && c.world_arena_pages as int <= 64);
    assert(PAGE_SIZE_4K as int == 4096);
    assert(spec_sip_world_len(c.world_arena_pages) == (c.world_arena_pages as int) * 4096);
    assert(4096 <= spec_sip_world_len(c.world_arena_pages) && spec_sip_world_len(c.world_arena_pages) <= 64 * 4096);
    assert(spec_sip_world_len(c.world_arena_pages) % (PAGE_SIZE_4K as int) == 0);
}

/// Pairwise disjointness at indices `(i, j)` in `existing ++ [rx, rw]`.
proof fn lemma_extended_table_pair_disjoint(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: Seq<ArenaDescriptor>,
    i: int,
    j: int,
)
    requires
        spec_sip_admission_ok(c, code_rx_base, world_rw_base, existing),
        spec_valid_disjoint_arena_table(existing),
        0 <= i < j < existing.len() + 2,
    ensures
        spec_arenas_disjoint(
            existing
                .push(spec_sip_rx_arena(code_rx_base))
                .push(spec_sip_rw_arena(world_rw_base, c.world_arena_pages))[i],
            existing
                .push(spec_sip_rx_arena(code_rx_base))
                .push(spec_sip_rw_arena(world_rw_base, c.world_arena_pages))[j],
        ),
{
    let rx = spec_sip_rx_arena(code_rx_base);
    let rw = spec_sip_rw_arena(world_rw_base, c.world_arena_pages);
    let ext1 = existing.push(rx);
    let ext = ext1.push(rw);
    let n: int = existing.len() as int;
    assert(ext1.len() == n + 1);
    assert(ext.len() == n + 2);
    if j < n {
        lemma_seq_push_index_old(existing, rx, i);
        lemma_seq_push_index_old(ext1, rw, i);
        lemma_seq_push_index_old(existing, rx, j);
        lemma_seq_push_index_old(ext1, rw, j);
        assert(ext[i] == existing[i]);
        assert(ext[j] == existing[j]);
        assert(spec_arenas_disjoint(existing[i], existing[j]));
        assert(spec_arenas_disjoint(ext[i], ext[j]));
    } else if i < n {
        lemma_seq_push_index_old(existing, rx, i);
        lemma_seq_push_index_old(ext1, rw, i);
        assert(ext[i] == existing[i]);
        lemma_sip_admission_disjoint_at(c, code_rx_base, world_rw_base, existing, i);
        if j == n {
            lemma_seq_push_index_old(ext1, rw, n);
            assert(ext[j] == rx);
            lemma_arenas_disjoint_sym(rx, existing[i]);
            assert(spec_arenas_disjoint(ext[i], ext[j]));
        } else {
            assert(j == n + 1);
            assert(ext[j] == rw);
            lemma_arenas_disjoint_sym(rw, existing[i]);
            assert(spec_arenas_disjoint(ext[i], ext[j]));
        }
        assert(spec_arenas_disjoint(ext[i], ext[j]));
    } else {
        assert(i == n && j == n + 1);
        lemma_seq_push_index_old(ext1, rw, n);
        assert(ext[i] == rx);
        assert(ext[j] == rw);
        assert(spec_arenas_disjoint(rx, rw));
        assert(spec_arenas_disjoint(ext[i], ext[j]));
    }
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
    lemma_mul_4096_mod(c.world_arena_pages as int);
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
        lemma_seq_push_index_old(existing, rx, i);
        lemma_seq_push_index_old(ext1, rw, i);
        assert(ext1[i] == existing[i]);
        assert(ext[i] == ext1[i]);
    };
    assert forall|i: int| #![trigger ext[i]] 0 <= i < ext.len() implies spec_valid_arena(ext[i]) by {
        if i < n {
            assert(ext[i] == existing[i]);
            assert(spec_valid_arena(existing[i]));
            assert(spec_valid_arena(ext[i]));
        } else if i == n {
            assert(ext[i] == rx);
            assert(spec_valid_arena(ext[i]));
        } else {
            assert(i == n + 1);
            assert(ext[i] == rw);
            assert(spec_valid_arena(ext[i]));
        }
    };
    assert forall|i: int, j: int| #![trigger ext[i], ext[j]]
        0 <= i < j < ext.len() implies spec_arenas_disjoint(ext[i], ext[j]) by {
        lemma_extended_table_pair_disjoint(c, code_rx_base, world_rw_base, existing, i, j);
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

/// Overflow-checked `base + len` helper keeping Lean VC terms compact.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(end) => {
                    (base as int) + (len as int) <= u64::MAX as int
                        && end as int == (base as int) + (len as int)
                },
                None => (base as int) + (len as int) > u64::MAX as int,
            },
    )
)]
fn checked_add_u64_end(base: u64, len: u64) -> Option<u64> {
    base.checked_add(len)
}

/// Computes `pages * 4096` as a `u64` with clean modular & range postconditions.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            0u32 < pages && pages <= SIP_MAX_WORLD_PAGES,
        ensures
            match res {
                Some(len) => {
                    len as int == spec_sip_world_len(pages)
                        && (len as int) % (PAGE_SIZE_4K as int) == 0
                        && len > 0u64
                },
                None => false,
            },
    )
)]
fn compute_sip_world_len(pages: u32) -> Option<u64> {
    let len = (pages as u64).checked_mul(PAGE_SIZE_4K)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((pages as int) * (PAGE_SIZE_4K as int) <= u64::MAX as int);
        lemma_mul_4096_mod(pages as int);
    }
    Some(len)
}

/// Checks pairwise physical disjointness between `a` (with precomputed `a_end`) and `b`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            a_end as int == (a.base as int) + (a.len as int),
        ensures
            res <==> spec_arenas_disjoint(a, b),
    )
)]
fn check_arena_disjoint_with_end(a: ArenaDescriptor, a_end: u64, b: ArenaDescriptor) -> bool {
    match checked_add_u64_end(b.base, b.len) {
        Some(b_end) => a_end <= b.base || b_end <= a.base,
        None => a_end <= b.base,
    }
}

/// Scans `existing` for the first arena overlapping either `rx` or `rw`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            rx_end as int == (rx.base as int) + (rx.len as int),
            rw_end as int == (rw.base as int) + (rw.len as int),
        ensures
            match res {
                Some(idx) => {
                    (idx as int) < existing.len()
                        && !(
                            spec_arenas_disjoint(rx, existing[idx as int])
                                && spec_arenas_disjoint(rw, existing[idx as int])
                        )
                },
                None => forall|k: int| #![trigger existing[k]]
                    0 <= k < existing.len() ==> (
                        spec_arenas_disjoint(rx, existing[k])
                            && spec_arenas_disjoint(rw, existing[k])
                    ),
            },
    )
)]
fn find_conflicting_arena(
    rx: ArenaDescriptor,
    rx_end: u64,
    rw: ArenaDescriptor,
    rw_end: u64,
    existing: &[ArenaDescriptor],
) -> Option<usize> {
    let n = existing.len();
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == existing.len(),
            i <= n,
            rx_end as int == (rx.base as int) + (rx.len as int),
            rw_end as int == (rw.base as int) + (rw.len as int),
            forall|k: int| #![trigger existing[k]]
                0 <= k < i ==> (
                    spec_arenas_disjoint(rx, existing[k])
                        && spec_arenas_disjoint(rw, existing[k])
                ),
        decreases n - i,
    ))]
    while i < n {
        let e = existing[i];
        let rx_disjoint = check_arena_disjoint_with_end(rx, rx_end, e);
        let rw_disjoint = check_arena_disjoint_with_end(rw, rw_end, e);
        if !(rx_disjoint && rw_disjoint) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(existing[i as int] == e);
                assert(!(spec_arenas_disjoint(rx, existing[i as int])
                    && spec_arenas_disjoint(rw, existing[i as int])));
            }
            return Some(i);
        }
        let next_i = i.saturating_add(1);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next_i as int == (i as int) + 1);
            assert(spec_arenas_disjoint(rx, existing[i as int])
                && spec_arenas_disjoint(rw, existing[i as int]));
            assert forall|k: int| #![trigger existing[k]]
                0 <= k < next_i implies (
                    spec_arenas_disjoint(rx, existing[k])
                        && spec_arenas_disjoint(rw, existing[k])
                ) by {
                if k < i as int {
                    assert(spec_arenas_disjoint(rx, existing[k])
                        && spec_arenas_disjoint(rw, existing[k]));
                } else {
                    assert(k == i as int);
                }
            };
        }
        i = next_i;
    }

    None
}

/// Validated arena plus its exact non-wrapping end address `base + len`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CheckedArena {
    arena: ArenaDescriptor,
    end: u64,
}

/// Validates and constructs the 4 KiB `R|X` code arena plus its non-wrapping end address.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(c) => {
                    spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                        && c.arena == spec_sip_rx_arena(code_rx_base)
                        && c.arena.base == code_rx_base
                        && c.arena.len == PAGE_SIZE_4K
                        && c.arena.flags == SIP_CODE_FLAGS
                        && c.end as int == (code_rx_base as int) + (PAGE_SIZE_4K as int)
                        && c.end as int == (c.arena.base as int) + (c.arena.len as int)
                },
                None => !spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int),
            },
    )
)]
fn validate_sip_rx_arena(code_rx_base: u64) -> Option<CheckedArena> {
    let code_rem = code_rx_base % PAGE_SIZE_4K;
    if code_rx_base == 0 || code_rem != 0 {
        return None;
    }
    let rx_end = match checked_add_u64_end(code_rx_base, PAGE_SIZE_4K) {
        Some(v) => v,
        None => return None,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int));
    }
    let rx = ArenaDescriptor {
        base: code_rx_base,
        len: PAGE_SIZE_4K,
        owner_sip: SIP_LOADER_OWNER,
        flags: SIP_CODE_FLAGS,
    };
    Some(CheckedArena { arena: rx, end: rx_end })
}

/// Validates and constructs the `R|W` world arena plus its non-wrapping end address.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            0u32 < world_arena_pages && world_arena_pages <= SIP_MAX_WORLD_PAGES,
        ensures
            match res {
                Some(c) => {
                    spec_page_base_ok(world_rw_base, spec_sip_world_len(world_arena_pages))
                        && c.arena == spec_sip_rw_arena(world_rw_base, world_arena_pages)
                        && c.arena.base == world_rw_base
                        && (c.arena.len as int) == spec_sip_world_len(world_arena_pages)
                        && c.arena.flags == SIP_WORLD_FLAGS
                        && c.end as int
                            == (world_rw_base as int) + spec_sip_world_len(world_arena_pages)
                        && c.end as int == (c.arena.base as int) + (c.arena.len as int)
                },
                None => !spec_page_base_ok(world_rw_base, spec_sip_world_len(world_arena_pages)),
            },
    )
)]
fn validate_sip_rw_arena(world_arena_pages: u32, world_rw_base: u64) -> Option<CheckedArena> {
    let world_len: u64 = match compute_sip_world_len(world_arena_pages) {
        Some(v) => v,
        None => return None,
    };
    let world_rem = world_rw_base % PAGE_SIZE_4K;
    if world_rw_base == 0 || world_rem != 0 {
        return None;
    }
    let rw_end = match checked_add_u64_end(world_rw_base, world_len) {
        Some(v) => v,
        None => return None,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rw_end as int == (world_rw_base as int) + (world_len as int));
        assert(rw_end as int == (world_rw_base as int) + spec_sip_world_len(world_arena_pages));
        assert(spec_page_base_ok(world_rw_base, spec_sip_world_len(world_arena_pages)));
    }
    let rw = ArenaDescriptor {
        base: world_rw_base,
        len: world_len,
        owner_sip: SIP_LOADER_OWNER,
        flags: SIP_WORLD_FLAGS,
    };
    Some(CheckedArena { arena: rw, end: rw_end })
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn lemma_sip_admission_conflict_rejects(
    c: SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: Seq<ArenaDescriptor>,
    idx: int,
)
    requires
        0 <= idx < existing.len(),
        !(
            spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[idx])
                && spec_arenas_disjoint(
                    spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
                    existing[idx],
                )
        ),
    ensures
        !spec_sip_admission_ok(c, code_rx_base, world_rw_base, existing),
        exists|i: int| #![trigger existing[i]]
            0 <= i < existing.len() && !(
                spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[i])
                    && spec_arenas_disjoint(
                        spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
                        existing[i],
                    )
            ),
{
    if spec_sip_admission_ok(c, code_rx_base, world_rw_base, existing) {
        lemma_sip_admission_disjoint_at(c, code_rx_base, world_rw_base, existing, idx);
    }
    assert(0 <= idx < existing.len() && !(
        spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing[idx])
            && spec_arenas_disjoint(
                spec_sip_rw_arena(world_rw_base, c.world_arena_pages),
                existing[idx],
            )
    ));
}
}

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
                },
                Err(_) => true,
            },
            match res {
                Ok((rx, rw)) => {
                    (rx.flags & ARENA_FLAG_WRITE) == 0u32
                        && (rx.flags & ARENA_FLAG_EXEC) != 0u32
                        && (rx.flags & ARENA_FLAG_READ) != 0u32
                        && (rw.flags & ARENA_FLAG_EXEC) == 0u32
                        && (rw.flags & ARENA_FLAG_WRITE) != 0u32
                        && (rw.flags & ARENA_FLAG_READ) != 0u32
                },
                Err(_) => true,
            },
            match res {
                Ok((rx, rw)) => {
                    (contract.code_len as int) <= (rx.len as int)
                        && (rw.len as int) == spec_sip_world_len(contract.world_arena_pages)
                        && spec_arenas_disjoint(rx, rw)
                },
                Err(_) => true,
            },
            match res {
                Ok((rx, rw)) => {
                    forall|i: int| #![trigger existing[i]]
                        0 <= i < existing.len() ==> (
                            spec_arenas_disjoint(rx, existing[i])
                                && spec_arenas_disjoint(rw, existing[i])
                        )
                },
                Err(_) => true,
            },
            match res {
                Ok((rx, rw)) => {
                    spec_valid_disjoint_arena_table(existing@)
                        ==> spec_valid_disjoint_arena_table(existing@.push(rx).push(rw))
                },
                Err(_) => true,
            },
            res == Err(SipLoaderError::InvalidCodeLen) ==> !spec_sip_code_len_ok(*contract),
            res == Err(SipLoaderError::InvalidWorldArena) ==> {
                spec_sip_code_len_ok(*contract) && !spec_sip_world_pages_ok(*contract)
            },
            res == Err(SipLoaderError::InvalidCaps) ==> {
                spec_sip_code_len_ok(*contract)
                    && spec_sip_world_pages_ok(*contract)
                    && (!spec_valid_rights(contract.required_caps)
                        || !spec_wx_safe_rights(contract.required_caps))
            },
            res == Err(SipLoaderError::InvalidStackBound) ==> {
                spec_sip_code_len_ok(*contract)
                    && spec_sip_world_pages_ok(*contract)
                    && spec_valid_rights(contract.required_caps)
                    && spec_wx_safe_rights(contract.required_caps)
                    && !spec_sip_stack_bytes_ok(*contract)
            },
            res == Err(SipLoaderError::InvalidStepBudget) ==> {
                spec_sip_code_len_ok(*contract)
                    && spec_sip_world_pages_ok(*contract)
                    && spec_valid_rights(contract.required_caps)
                    && spec_wx_safe_rights(contract.required_caps)
                    && spec_sip_stack_bytes_ok(*contract)
                    && !spec_sip_step_budget_ok(*contract)
            },
            res == Err(SipLoaderError::CodePageUnalignedOrNull) ==> {
                spec_sip_contract_wellformed(*contract)
                    && !spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
            },
            res == Err(SipLoaderError::WorldArenaUnalignedOrNull) ==> {
                spec_sip_contract_wellformed(*contract)
                    && spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                    && !spec_page_base_ok(world_rw_base, spec_sip_world_len(contract.world_arena_pages))
            },
            res == Err(SipLoaderError::CodeWorldOverlap) ==> {
                spec_sip_contract_wellformed(*contract)
                    && spec_page_base_ok(code_rx_base, PAGE_SIZE_4K as int)
                    && spec_page_base_ok(world_rw_base, spec_sip_world_len(contract.world_arena_pages))
                    && !spec_arenas_disjoint(
                        spec_sip_rx_arena(code_rx_base),
                        spec_sip_rw_arena(world_rw_base, contract.world_arena_pages),
                    )
            },
            res == Err(SipLoaderError::ArenaConflict) ==> {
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
            res.is_err() ==> (
                res == Err(SipLoaderError::InvalidCodeLen)
                    || res == Err(SipLoaderError::InvalidWorldArena)
                    || res == Err(SipLoaderError::InvalidCaps)
                    || res == Err(SipLoaderError::InvalidStackBound)
                    || res == Err(SipLoaderError::InvalidStepBudget)
                    || res == Err(SipLoaderError::CodePageUnalignedOrNull)
                    || res == Err(SipLoaderError::WorldArenaUnalignedOrNull)
                    || res == Err(SipLoaderError::CodeWorldOverlap)
                    || res == Err(SipLoaderError::ArenaConflict)
            ),
    )
)]
pub fn validate_sip_admission(
    contract: &SipContract,
    code_rx_base: u64,
    world_rw_base: u64,
    existing: &[ArenaDescriptor],
) -> Result<(ArenaDescriptor, ArenaDescriptor), SipLoaderError> {
    validate_sip_contract(contract)?;

    let rx_checked = match validate_sip_rx_arena(code_rx_base) {
        Some(v) => v,
        None => return Err(SipLoaderError::CodePageUnalignedOrNull),
    };
    let rw_checked = match validate_sip_rw_arena(contract.world_arena_pages, world_rw_base) {
        Some(v) => v,
        None => return Err(SipLoaderError::WorldArenaUnalignedOrNull),
    };
    let rx = rx_checked.arena;
    let rx_end = rx_checked.end;
    let rw = rw_checked.arena;
    let rw_end = rw_checked.end;
    if !(rx_end <= world_rw_base || rw_end <= code_rx_base) {
        return Err(SipLoaderError::CodeWorldOverlap);
    }

    if let Some(_conflict_idx) = find_conflicting_arena(rx, rx_end, rw, rw_end, existing) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_sip_admission_conflict_rejects(
                *contract,
                code_rx_base,
                world_rw_base,
                existing@,
                _conflict_idx as int,
            );
        }
        return Err(SipLoaderError::ArenaConflict);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| #![trigger existing@[i]] 0 <= i < existing@.len() implies (
            spec_arenas_disjoint(spec_sip_rx_arena(code_rx_base), existing@[i])
                && spec_arenas_disjoint(
                    spec_sip_rw_arena(world_rw_base, contract.world_arena_pages),
                    existing@[i],
                )
        ) by {
            assert(0 <= i < existing.len());
            assert(spec_arenas_disjoint(rx, existing[i]) && spec_arenas_disjoint(rw, existing[i]));
        };
        lemma_build_sip_admission_ok(*contract, code_rx_base, world_rw_base, existing@);
        lemma_sip_rx_rw_valid(*contract, code_rx_base, world_rw_base);
        lemma_sip_arena_flags_exact();
        if spec_valid_disjoint_arena_table(existing@) {
            lemma_admitted_arenas_extend_valid_table(*contract, code_rx_base, world_rw_base, existing@);
        }
        assert((contract.code_len as int) <= (rx.len as int));
        assert(spec_valid_arena(rx));
        assert(spec_valid_arena(rw));
    }

    Ok((rx, rw))
}

/// Validates the shape of a single contract (code length, world pages, W^X caps, stack, step budget).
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
                        && (!spec_valid_rights(c.required_caps)
                            || !spec_wx_safe_rights(c.required_caps))
                },
                Err(SipLoaderError::InvalidStackBound) => {
                    spec_sip_code_len_ok(*c)
                        && spec_sip_world_pages_ok(*c)
                        && spec_valid_rights(c.required_caps)
                        && spec_wx_safe_rights(c.required_caps)
                        && !spec_sip_stack_bytes_ok(*c)
                },
                Err(SipLoaderError::InvalidStepBudget) => {
                    spec_sip_code_len_ok(*c)
                        && spec_sip_world_pages_ok(*c)
                        && spec_valid_rights(c.required_caps)
                        && spec_wx_safe_rights(c.required_caps)
                        && spec_sip_stack_bytes_ok(*c)
                        && !spec_sip_step_budget_ok(*c)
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
    if (c.required_caps & !CAP_RIGHT_ALL) != 0
        || ((c.required_caps & CAP_RIGHT_WRITE) != 0 && (c.required_caps & CAP_RIGHT_EXEC) != 0)
    {
        return Err(SipLoaderError::InvalidCaps);
    }
    if c.max_stack_bytes == 0 || c.max_stack_bytes > SIP_MAX_STACK_BYTES {
        return Err(SipLoaderError::InvalidStackBound);
    }
    if c.step_budget == 0 || c.step_budget == u64::MAX {
        return Err(SipLoaderError::InvalidStepBudget);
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
                | Err(SipLoaderError::InvalidCaps)
                | Err(SipLoaderError::InvalidStackBound)
                | Err(SipLoaderError::InvalidStepBudget) => {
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
